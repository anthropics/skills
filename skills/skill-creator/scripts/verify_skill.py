#!/usr/bin/env python3
"""Verify a .skill package archive before installing, sharing, or unpacking it.

``package_skill.py`` builds a .skill file: a ZIP archive with one top-level
``<skill-name>/`` directory containing ``SKILL.md`` and any bundled resources.
This script checks an archive *before* anything trusts its contents:

  - The file is a readable ZIP and every member passes its CRC check.
  - Member names are safe: relative, forward-slash paths without ``..``,
    drive letters, backslashes, NUL bytes, or duplicate entries.
  - No member is a symlink and size limits / compression-ratio guards pass.
  - The archive has exactly one top-level folder (``<name>/``) with files
    inside it, and ``<name>/SKILL.md`` passes ``quick_validate.validate_skill``.
  - The frontmatter ``name`` matches the top-level folder.
  - Packaging artifacts (``__pycache__``, ``node_modules``, ``*.pyc``,
    ``.DS_Store``, root ``evals/``) are not shipped in the archive.

``--extract DIR`` unpacks the archive into ``DIR/<name>/`` only after every
check passes, safely re-validating each path while writing.

Usage:
    python -m scripts.verify_skill my-skill.skill
    python -m scripts.verify_skill my-skill.skill --json
    python -m scripts.verify_skill my-skill.skill --extract ./installed
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import stat
import sys
import tempfile
import zipfile
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath

# Allow both ``python -m scripts.verify_skill`` and direct execution.
try:
    from scripts.package_skill import should_exclude
    from scripts.quick_validate import validate_skill
    from scripts.utils import parse_skill_md
except ImportError:  # pragma: no cover - exercised by direct script execution
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
    from scripts.package_skill import should_exclude
    from scripts.quick_validate import validate_skill
    from scripts.utils import parse_skill_md

MAX_ARCHIVE_BYTES = 100 * 1024 * 1024
MAX_UNCOMPRESSED_BYTES = 250 * 1024 * 1024
MAX_MEMBER_BYTES = 50 * 1024 * 1024
MAX_COMPRESSION_RATIO = 200
RATIO_CHECK_MIN_BYTES = 1024 * 1024  # only ratio-check members above 1 MiB


@dataclass
class Issue:
    """One verification error or warning."""

    level: str  # "error" or "warning"
    code: str
    message: str
    member: str | None = None

    def to_dict(self) -> dict:
        data = {"level": self.level, "code": self.code, "message": self.message}
        if self.member is not None:
            data["member"] = self.member
        return data


@dataclass
class PackageReport:
    """Verification result for one .skill archive."""

    archive: str
    sha256: str | None = None
    archive_bytes: int = 0
    name: str | None = None
    total_uncompressed: int = 0
    files: list[dict] = field(default_factory=list)
    errors: list[Issue] = field(default_factory=list)
    warnings: list[Issue] = field(default_factory=list)

    def add(self, level: str, code: str, message: str, member: str | None = None) -> None:
        issue = Issue(level=level, code=code, message=message, member=member)
        if level == "error":
            self.errors.append(issue)
        else:
            self.warnings.append(issue)

    @property
    def valid(self) -> bool:
        return not self.errors

    def to_dict(self) -> dict:
        return {
            "valid": self.valid,
            "archive": self.archive,
            "sha256": self.sha256,
            "archive_bytes": self.archive_bytes,
            "name": self.name,
            "total_uncompressed": self.total_uncompressed,
            "files": self.files,
            "errors": [e.to_dict() for e in self.errors],
            "warnings": [w.to_dict() for w in self.warnings],
        }


def _unsafe_member_reason(name: str) -> str | None:
    """Return why a ZIP member name is unsafe, or None when it is acceptable."""
    if not name:
        return "has an empty name"
    if "\x00" in name:
        return "contains a NUL byte"
    if "\\" in name:
        return "contains a backslash"
    if name.startswith("/"):
        return "is an absolute path"
    if len(name) >= 2 and name[1] == ":":
        return "contains a drive letter"
    parts = name.rstrip("/").split("/")
    if any(part == ".." for part in parts):
        return "contains a '..' path segment"
    if any(part in ("", ".") for part in parts):
        return "contains an empty or '.' path segment"
    return None


def _is_symlink(info: zipfile.ZipInfo) -> bool:
    mode = info.external_attr >> 16
    return stat.S_ISLNK(mode)


def _human_size(value: int) -> str:
    size = float(value)
    for unit in ("B", "KB", "MB", "GB"):
        if size < 1024 or unit == "GB":
            return f"{size:.1f} {unit}" if unit != "B" else f"{int(size)} B"
        size /= 1024
    return f"{value} B"


def _sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def verify_skill_archive(
    archive_path: Path | str,
    *,
    max_archive_bytes: int = MAX_ARCHIVE_BYTES,
    max_uncompressed_bytes: int = MAX_UNCOMPRESSED_BYTES,
    max_member_bytes: int = MAX_MEMBER_BYTES,
    max_compression_ratio: int = MAX_COMPRESSION_RATIO,
) -> PackageReport:
    """Verify a .skill archive and return a structured report."""
    archive_path = Path(archive_path)
    report = PackageReport(archive=str(archive_path))

    if not archive_path.is_file():
        report.add("error", "archive-missing", f"Archive not found: {archive_path}")
        return report

    try:
        report.archive_bytes = archive_path.stat().st_size
        report.sha256 = _sha256(archive_path)
    except OSError as exc:
        report.add("error", "archive-unreadable", f"Cannot read archive: {exc}")
        return report

    if report.archive_bytes > max_archive_bytes:
        report.add(
            "error",
            "archive-too-large",
            f"Archive is {_human_size(report.archive_bytes)}; the limit is {_human_size(max_archive_bytes)}",
        )

    if not zipfile.is_zipfile(archive_path):
        report.add("error", "not-a-zip", "File is not a ZIP archive")
        return report

    try:
        with zipfile.ZipFile(archive_path) as zf:
            bad_member = zf.testzip()
            if bad_member is not None:
                report.add("error", "corrupt-member", "Member failed its CRC check", member=bad_member)

            infos = zf.infolist()
            if not infos:
                report.add("error", "empty-archive", "Archive contains no files")
                return report

            seen_names: set[str] = set()
            file_members: list[zipfile.ZipInfo] = []
            total_uncompressed = 0
            over_total_reported = False

            for info in infos:
                name = info.filename
                if name in seen_names:
                    report.add("error", "duplicate-member", "Archive contains a duplicate member name", member=name)
                seen_names.add(name)

                reason = _unsafe_member_reason(name)
                if reason:
                    report.add("error", "unsafe-path", f"Member path {reason}", member=name)
                    continue

                if _is_symlink(info):
                    report.add("error", "symlink-member", "Archive member is a symlink", member=name)
                    continue

                if info.is_dir():
                    continue

                file_members.append(info)
                total_uncompressed += info.file_size

                if info.file_size > max_member_bytes:
                    report.add(
                        "error",
                        "member-too-large",
                        f"Member is {_human_size(info.file_size)}; the limit is {_human_size(max_member_bytes)}",
                        member=name,
                    )

                if info.file_size >= RATIO_CHECK_MIN_BYTES:
                    if info.compress_size == 0 or info.file_size / info.compress_size > max_compression_ratio:
                        ratio = "infinite" if info.compress_size == 0 else f"{info.file_size / info.compress_size:.0f}x"
                        report.add(
                            "error",
                            "suspicious-compression-ratio",
                            f"Member compresses {ratio} (limit {max_compression_ratio}x); refusing possible zip bomb",
                            member=name,
                        )

                if total_uncompressed > max_uncompressed_bytes and not over_total_reported:
                    over_total_reported = True
                    report.add(
                        "error",
                        "archive-too-large-uncompressed",
                        f"Uncompressed contents exceed {_human_size(max_uncompressed_bytes)}",
                    )

                report.files.append(
                    {
                        "path": name,
                        "size": info.file_size,
                        "compressed_size": info.compress_size,
                    }
                )

            report.total_uncompressed = total_uncompressed

            if not file_members:
                report.add("error", "empty-archive", "Archive contains no file entries")
                return report

            # Validate archive layout: one top-level folder, no root-level files.
            root_files = [i.filename for i in file_members if "/" not in i.filename.rstrip("/")]
            if root_files:
                report.add(
                    "error",
                    "missing-top-level-directory",
                    "Every archive member must live inside a single '<skill-name>/' folder; "
                    f"found file(s) at the archive root: {', '.join(sorted(root_files)[:5])}",
                )

            nested = [i.filename for i in file_members if "/" in i.filename.rstrip("/")]
            top_levels = sorted({name.split("/", 1)[0] for name in nested})
            if len(top_levels) > 1:
                report.add(
                    "error",
                    "multiple-top-level-folders",
                    f"Archive must contain exactly one top-level folder; found: {', '.join(top_levels)}",
                )
            top = top_levels[0] if len(top_levels) == 1 else None
            report.name = top
            if top is None:
                return report

            stem = archive_path.stem
            if stem and stem != top:
                report.add(
                    "warning",
                    "name-stem-mismatch",
                    f"Archive filename '{archive_path.name}' does not match top-level folder '{top}'",
                )

            # Packaging artifacts that should never be shipped.
            for info in file_members:
                parts = info.filename.split("/")
                if len(parts) < 2:
                    continue
                rel = PurePosixPath(*parts[1:])
                if should_exclude(PurePosixPath(top) / rel):
                    report.add(
                        "error",
                        "excluded-artifact",
                        f"Archive contains packaging-excluded artifact '{rel}'",
                        member=info.filename,
                    )

            # SKILL.md must exist at <top>/SKILL.md and be valid.
            skill_md_name = f"{top}/SKILL.md"
            skill_md_info = next(
                (i for i in file_members if i.filename.rstrip("/") == skill_md_name), None
            )
            if skill_md_info is None:
                report.add(
                    "error",
                    "skill-md-missing",
                    f"Archive is missing {skill_md_name}",
                )
                return report

            try:
                skill_md_bytes = zf.read(skill_md_info)
            except (zipfile.BadZipFile, OSError, RuntimeError) as exc:
                report.add("error", "skill-md-unreadable", f"Cannot read {skill_md_name}: {exc}")
                return report

            with tempfile.TemporaryDirectory() as tmp_dir:
                tmp_skill = Path(tmp_dir) / top
                tmp_skill.mkdir(parents=True, exist_ok=True)
                (tmp_skill / "SKILL.md").write_bytes(skill_md_bytes)
                try:
                    valid, message = validate_skill(tmp_skill)
                except Exception as exc:  # quick_validate should not raise, but stay safe
                    valid, message = False, f"Validation raised {type(exc).__name__}: {exc}"
                if not valid:
                    report.add("error", "skill-md-invalid", f"SKILL.md failed validation: {message}")
                else:
                    try:
                        frontmatter_name, _description, _content = parse_skill_md(tmp_skill)
                    except ValueError as exc:
                        frontmatter_name = None
                        report.add("error", "skill-md-invalid", f"Cannot parse SKILL.md frontmatter: {exc}")
                    if frontmatter_name is not None and frontmatter_name.strip() != top:
                        report.add(
                            "error",
                            "name-folder-mismatch",
                            f"SKILL.md name '{frontmatter_name.strip()}' does not match top-level folder '{top}'",
                            member=skill_md_name,
                        )

    except zipfile.BadZipFile as exc:
        report.add("error", "not-a-zip", f"Cannot open ZIP archive: {exc}")
    except (OSError, RuntimeError) as exc:
        report.add("error", "archive-unreadable", f"Cannot read archive: {exc}")

    return report


def extract_skill_archive(
    archive_path: Path | str,
    dest_dir: Path | str,
    *,
    overwrite: bool = False,
    **verify_kwargs,
) -> tuple[PackageReport, Path | None]:
    """Verify an archive, then safely extract it to ``dest_dir/<name>/``.

    Extraction only happens when verification reports no errors. Returns the
    report and the extracted skill directory (or None when nothing was written).
    """
    report = verify_skill_archive(archive_path, **verify_kwargs)
    if not report.valid or report.name is None:
        return report, None

    dest_root = Path(dest_dir).resolve()
    target = (dest_root / report.name).resolve()
    try:
        target.relative_to(dest_root)
    except ValueError:
        report.add("error", "extract-unsafe-target", f"Extraction target escapes destination: {target}")
        return report, None

    if target.exists():
        non_empty = (not target.is_dir()) or any(target.iterdir())
        if non_empty and not overwrite:
            report.add(
                "error",
                "extract-target-exists",
                f"Destination already exists and is not empty: {target} (pass --overwrite to replace)",
            )
            return report, None
        if target.is_dir() and overwrite:
            shutil.rmtree(target)
        elif target.exists() and overwrite:
            target.unlink()

    dest_root.mkdir(parents=True, exist_ok=True)
    try:
        with zipfile.ZipFile(archive_path) as zf:
            for info in zf.infolist():
                if info.is_dir():
                    continue
                name = info.filename
                reason = _unsafe_member_reason(name)
                if reason or _is_symlink(info):
                    report.add("error", "unsafe-path", f"Member path {reason or 'is a symlink'}", member=name)
                    return report, None
                dest_path = (dest_root / name).resolve()
                if dest_root not in dest_path.parents:
                    report.add("error", "unsafe-path", "Member would extract outside destination", member=name)
                    return report, None
                dest_path.parent.mkdir(parents=True, exist_ok=True)
                with zf.open(info) as src, open(dest_path, "wb") as dst:
                    shutil.copyfileobj(src, dst)
    except (OSError, zipfile.BadZipFile) as exc:
        report.add("error", "extract-failed", f"Extraction failed: {exc}")
        return report, None

    return report, target


def format_human(report: PackageReport, extracted_to: Path | None = None) -> str:
    lines: list[str] = []
    label = Path(report.archive).name
    if report.sha256:
        lines.append(
            f"Verifying {label} ({_human_size(report.archive_bytes)}, sha256 {report.sha256[:16]}...)"
        )
    else:
        lines.append(f"Verifying {label}")

    for error in report.errors:
        member = f" [{error.member}]" if error.member else ""
        lines.append(f"  ERROR   {error.code}{member}: {error.message}")
    for warning in report.warnings:
        member = f" [{warning.member}]" if warning.member else ""
        lines.append(f"  WARNING {warning.code}{member}: {warning.message}")

    if report.valid:
        lines.append(
            f"  OK      {report.name}: {len(report.files)} file(s), "
            f"{_human_size(report.total_uncompressed)} uncompressed"
        )
    if extracted_to is not None:
        lines.append(f"  Extracted to {extracted_to}")
    lines.append("Result: " + ("VALID" if report.valid else "INVALID"))
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Verify a .skill ZIP package before installing, sharing, or extracting it."
    )
    parser.add_argument("archive", type=Path, help="Path to the .skill archive")
    parser.add_argument(
        "--extract",
        type=Path,
        default=None,
        metavar="DIR",
        help="Extract into DIR/<skill-name>/ only after verification passes",
    )
    parser.add_argument(
        "--overwrite",
        action="store_true",
        help="Replace an existing extracted skill folder (only with --extract)",
    )
    parser.add_argument("--json", action="store_true", help="Print a machine-readable JSON report")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.overwrite and args.extract is None:
        parser.error("--overwrite requires --extract DIR")

    extracted_to: Path | None = None
    if args.extract is not None:
        report, extracted_to = extract_skill_archive(
            args.archive, args.extract, overwrite=args.overwrite
        )
    else:
        report = verify_skill_archive(args.archive)

    if args.json:
        payload = report.to_dict()
        payload["extracted_to"] = str(extracted_to) if extracted_to is not None else None
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(format_human(report, extracted_to))

    return 0 if report.valid else 1


if __name__ == "__main__":
    sys.exit(main())
