"""Synchronous benchmark handoff. Only the controller launches a review."""
from contextlib import contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
from functools import partial
from http.server import HTTPServer
import webbrowser
import sys
from tempfile import TemporaryDirectory
from uuid import uuid4

from scripts.aggregate_benchmark import generate_benchmark, generate_markdown


def checksum(path):
    return sha256(path.read_bytes()).hexdigest() if path.exists() else None


def destinations(workspace, paths):
    """Never create layout directories or write through an alias to an answer."""
    paths = [p for p in paths if p is not None]
    targets = {p.resolve() for p in paths}
    parents = {p.parent for p in targets}
    if any(not parent.is_dir() for parent in parents):
        raise ValueError("Use an existing destination directory")
    if len(targets) != len(paths):
        raise ValueError("Overlapping destinations")
    for p in paths:
        if (not p.name or p.name.casefold() in {"grading.json", "timing.json", "eval_metadata.json",
                                             "feedback.json", "transcript.md", "user_notes.md", "metrics.json"}
                or p.is_symlink() or (p.exists() and (not p.is_file() or p.stat().st_nlink > 1))):
            raise ValueError(f"Reserved or linked destination: {p}")
    for parent in parents:
        if any(part.casefold() == "outputs" for part in parent.parts) and (
                parent.is_relative_to(workspace) or any(part.startswith("eval-") for part in parent.parts)):
            raise ValueError("Choose a destination outside outputs/")

    # Also check ancestors reached through directory links, once per command.
    stack, seen = [workspace], set()
    while stack:
        directory = stack.pop()
        if directory in seen:
            continue
        seen.add(directory)
        with os.scandir(directory) as entries:
            for entry in entries:
                if not entry.is_dir():
                    continue
                target = Path(entry.path)
                if entry.is_symlink() or (os.name == "nt" and (
                        not hasattr(entry, "is_junction") or entry.is_junction())):
                    target = target.resolve()
                if entry.name.casefold() == "outputs":
                    if any(parent.is_relative_to(target) for parent in parents):
                        raise ValueError(f"Destination overlaps {entry.path}")
                    with os.scandir(target) as files:
                        if any(f.is_symlink() and Path(f.path).resolve() in targets for f in files):
                            raise ValueError("An output links to a destination")
                elif entry.name not in {".git", "node_modules", "__pycache__"}:
                    stack.append(target)


@contextmanager
def writer(path):
    with path.open("a+b") as lock:
        lock.seek(0)
        if os.name == "nt":
            import msvcrt
            msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def replace(path, content):
    with TemporaryDirectory(dir=path.parent) as tmp:
        staged = Path(tmp) / "new"
        staged.write_bytes(content)
        staged.replace(path)


def markdown(data):
    return generate_markdown(data).replace("\r\n", "\n").replace("\r", "\n")


def existing_pair(report, md):
    """A matching generated pair can be refreshed. A lone user note cannot."""
    if report.exists() or md.exists():
        try:
            old = json.loads(report.read_bytes())
            if not isinstance(old["runs"], list) or md.read_text(encoding="utf-8") != markdown(old):
                raise ValueError
        except (OSError, TypeError, ValueError, KeyError, AttributeError) as exc:
            raise ValueError(f"Existing files do not form a benchmark pair. Use another -o: {report}") from exc
    return [checksum(md), checksum(report)]


def check_source(workspace, data):
    current = generate_benchmark(workspace, strict=True)
    if current["runs"] != data["runs"] or current["run_summary"] != data["run_summary"]:
        raise ValueError("Grading changed. Prepare a new analysis.")


def recover(journal, request, report, paths):
    """Resolve an interrupted publication before reading grades or accepting new work."""
    if not journal.exists():
        return
    record = json.loads(journal.read_bytes())
    if record["target"] != str(report) or record["version"] != 2:
        raise ValueError("Unknown recovery file")
    if record["cancel"] and not request.exists():
        # The verified replacement retired its request. Only cleanup was interrupted.
        journal.unlink()
        return
    if record["request"] != checksum(request):
        raise ValueError("Request changed during recovery")
    for path in paths:
        # Leave unrelated snapshots and subsequent manual changes alone.
        if path and str(path) in record["writes"]:
            old, written = record["writes"][str(path)]
            if checksum(path) == written:
                if old is None:
                    path.unlink()
                else:
                    replace(path, old.encode())
    journal.unlink()


def publish(journal, request, report, files, before, verify, *, cancel):
    """Persist the undo information before changing any member of the report."""
    writes = {}
    expected = {}
    for (path, content), original in zip(files.items(), before, strict=True):
        digest = expected[path] = sha256(content).hexdigest()
        current = checksum(path)
        if current not in (original, digest):
            raise ValueError(f"Conflicting edits: {path}")
        if current != digest:
            old = path.read_bytes().decode() if original else None
            writes[str(path)] = (old, digest)
    record = dict(version=2, target=str(report), request=checksum(request),
                  cancel=cancel, writes=writes)
    replace(journal, json.dumps(record).encode())
    try:
        for (path, content), original in zip(files.items(), before, strict=True):
            if str(path) in writes:
                if checksum(path) != original:
                    raise ValueError(f"Conflicting edits: {path}")
                replace(path, content)
        verify()
        if checksum(request) != record["request"] or any(
            checksum(path) != digest for path, digest in expected.items()
        ):
            raise ValueError("Incomplete publication")
        if cancel:
            request.unlink()
        journal.unlink()
    except Exception:
        recover(journal, request, report, files)
        raise


def notes_path(report, token):
    return report.with_name(f"{report.name}.{token}.notes.json")


def prepare(request, workspace, report, before, data):
    data["_request"] = dict(workspace=str(workspace), report=str(report), before=before,
                            nonce=uuid4().hex, version=1)
    content = json.dumps(data, indent=2).encode()
    token = sha256(content).hexdigest()
    output = notes_path(report, token)
    if output.exists() or output.is_symlink():
        raise ValueError("Occupied analysis destination")
    replace(request, content)
    print(json.dumps(dict(id=token, benchmark_data_path=str(request),
                          skill_path=data["metadata"]["skill_path"], output_path=str(output))))


def finish(token, request, report, data):
    if not data or checksum(request) != token:
        raise ValueError("Missing or superseded request")
    state = data.pop("_request")
    output = notes_path(report, token)
    if output.is_symlink() or not output.is_file() or output.stat().st_nlink > 1:
        raise ValueError(f"Expected a finished analysis at {output}")
    notes = json.loads(output.read_text(encoding="utf-8-sig"))
    if not isinstance(notes, list) or not all(isinstance(n, str) for n in notes):
        raise ValueError("Expected a JSON array of strings")
    data["notes"] = notes
    data["metadata"]["analysis_id"] = token
    return data, state["before"]


def serve(viewer, workspace, name, previous, report):
    # The foreground process owns the socket, not the publication lock.
    handler = partial(viewer.ReviewHandler, workspace, name, workspace / "feedback.json", previous, report)
    with HTTPServer(("127.0.0.1", 0), handler) as server:
        url = f"http://127.0.0.1:{server.server_port}"
        print(f"Review: {url} (Ctrl+C to stop)", flush=True)
        webbrowser.open(url)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


def run(args):
    workspace = args.benchmark_dir.resolve()
    report = (args.output or workspace / "benchmark.json").absolute()
    md = report.with_suffix(".md")
    request = report.with_name(report.name + ".request.json")
    lock = report.with_name(report.name + ".lock")
    page = args.static.absolute() if args.static else None
    journal = report.with_name(report.name + ".rollback.json")
    paths = [report, md, request, lock, journal, page]
    destinations(workspace, paths)
    if args.previous_workspace:
        destinations(args.previous_workspace.resolve(), paths)
    feedback = workspace / "feedback.json"
    if args.live and (feedback.is_symlink() or (feedback.exists() and (
            not feedback.is_file() or feedback.stat().st_nlink > 1))):
        raise ValueError("Linked feedback destination")

    with writer(lock):
        recover(journal, request, report, (md, report, page))
        pending = None
        if request.exists():
            pending = json.loads(request.read_bytes())
            state = pending["_request"]
            if (state["version"] != 1 or state["report"] != str(report)
                    or state["workspace"] != str(workspace) or len(state["before"]) != 2):
                raise ValueError("Unrecognized request. Choose another -o.")
        if args.analysis:
            data, before = finish(args.analysis, request, report, pending)
            check_source(workspace, data)
        else:
            if pending and not (args.stats_only or args.prepare):
                if not report.exists() or json.loads(report.read_bytes())["metadata"].get("analysis_id") != checksum(request):
                    raise ValueError("Pending request: complete it or explicitly select --stats-only")
            data = generate_benchmark(workspace, args.skill_name, args.skill_path, strict=True)
            before = existing_pair(report, md)
            if args.prepare:
                return prepare(request, workspace, report, before, data)

            if page and page.exists() and report.exists():
                # A retry after successful publication must reproduce the original
                # page byte for byte, even if the clock has advanced.
                saved = json.loads(report.read_bytes())
                candidate = dict(data, metadata=dict(data["metadata"], timestamp=saved["metadata"]["timestamp"]))
                if candidate == saved:
                    data = saved

        name = data["metadata"]["skill_name"]
        files = {md: markdown(data).encode(), report: json.dumps(data, indent=2).encode()}
        if page or args.live:
            sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "eval-viewer"))
            import generate_review as viewer
            runs = viewer.find_runs(workspace)
            if not runs:
                raise ValueError("No outputs to display. Omit the viewer option to publish only.")
            previous = viewer.load_previous_iteration(args.previous_workspace.resolve()) if args.previous_workspace else {}
            if page:
                files[page] = viewer.generate_html(runs, name, previous, data).encode()
                before.append(None)  # Never replace unrelated HTML.

        def verify():
            check_source(workspace, data)

        publish(journal, request, report, files, before, verify,
                cancel=pending is not None and not args.analysis)
        print("Analysis complete" if args.analysis else "Statistics only", flush=True)
    if args.live:
        serve(viewer, workspace, name, previous, report)
    return data
