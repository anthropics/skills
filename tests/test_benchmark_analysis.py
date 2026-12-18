"""From the repository root: python -m unittest discover -s tests."""

import json
from pathlib import Path
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

SKILL = Path(__file__).resolve().parents[1] / "skills" / "skill-creator"
sys.path.insert(0, str(SKILL))
from scripts.aggregate_benchmark import generate_markdown
from scripts.analysis import publish


class BenchmarkReview(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name) / "iteration 1"
        self.report = self.work / "benchmark.json"
        self.page = self.work / "review.html"
        self.case = self.work / "sort-invoices"
        self.config = self.case / "with_skill"
        self.grade = self.config / "grading.json"
        (self.config / "outputs").mkdir(parents=True)
        (self.config / "outputs" / "answer.txt").write_text("answer")
        (self.case / "eval_metadata.json").write_text('{"eval_id":1,"prompt":"Sort"}')
        self.grade.write_text('{"summary":{"pass_rate":1},"user_notes_summary":{"needs_review":["keep"]}}')

    def cli(self, *args, ok=True):
        result = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", "-m", "scripts.aggregate_benchmark", self.work, *args],
            cwd=SKILL, capture_output=True, encoding="utf-8", timeout=15,
        )
        self.assertEqual(result.returncode == 0, ok, result.stderr or result.stdout)
        return result.stdout

    def prepare(self):
        return json.loads(self.cli("--prepare", "--skill-path", SKILL))

    def test_documented_handoff(self):
        req = self.prepare()
        self.assertEqual(Path(req["skill_path"]), SKILL)
        draft = json.loads(Path(req["benchmark_data_path"]).read_bytes())
        self.assertEqual(len(draft["runs"]), 1)
        Path(req["output_path"]).write_text('["分析"]', encoding="utf-8")
        self.cli("--analysis", req["id"], "--static", self.page)
        report = json.loads(self.report.read_bytes())
        self.assertEqual(report["notes"], ["分析"])
        self.assertEqual(report["runs"], draft["runs"])
        self.assertEqual(report["runs"][0]["notes"], ["keep"])
        self.assertEqual(report["run_summary"], draft["run_summary"])
        self.assertEqual(self.report.with_suffix(".md").read_text(encoding="utf-8"), generate_markdown(report))
        self.assertIn(json.dumps("分析"), self.page.read_text(encoding="utf-8"))
        self.cli("--analysis", req["id"])
        self.cli()  # Existing aggregation command still works after completion.

    def test_html_examples_survive_embedding(self):
        request = self.prepare()
        note = "Three outputs lack a </script> closing tag."
        Path(request["output_path"]).write_text(json.dumps([note]))
        self.cli("--analysis", request["id"], "--static", self.page)
        self.assertEqual(json.loads(self.report.read_bytes())["notes"], [note])
        self.assertIn(note, self.report.with_suffix(".md").read_text(encoding="utf-8"))

        html = self.page.read_text(encoding="utf-8")
        script = html.split("const EMBEDDED_DATA = ", 1)[1].split("</script>", 1)[0]
        embedded, _ = json.JSONDecoder().raw_decode(script)
        self.assertEqual(embedded["benchmark"]["notes"], [note])

    def test_missing_invalid_and_empty_are_distinct(self):
        req = self.prepare()
        self.cli("--static", self.page, ok=False)
        self.cli("--analysis", req["id"], "--static", self.page, ok=False)
        path = Path(req["output_path"])
        for invalid in ["{", "null", "[1]"]:
            path.write_text(invalid)
            self.cli("--analysis", req["id"], "--static", self.page, ok=False)
        self.assertFalse(self.page.exists())
        self.assertFalse(self.report.exists())
        path.write_text("[]")
        self.cli("--analysis", req["id"])
        self.assertEqual(json.loads(self.report.read_bytes())["metadata"]["analysis_id"], req["id"])
        self.cli("--stats-only")
        self.assertNotIn("analysis_id", json.loads(self.report.read_bytes())["metadata"])

    def test_superseded_or_changed_source_cannot_launch(self):
        old, current = self.prepare(), self.prepare()
        for req in (old, current):
            Path(req["output_path"]).write_text('["note"]')
        self.cli("--analysis", old["id"], "--static", self.page, ok=False)
        self.grade.write_text('{"summary":{"pass_rate":0}}')
        self.cli("--analysis", current["id"], "--static", self.page, ok=False)
        self.assertFalse(self.page.exists())

    def test_missing_partial_and_unrecognized_grades(self):
        self.grade.write_text("{}")
        self.cli("--prepare", ok=False)
        self.grade.write_text('{"summary":{"pass_rate":1}}')
        other = self.case / "without_skill"
        (other / "outputs").mkdir(parents=True)
        self.cli("--prepare", ok=False)
        (other / "grading.json").write_text("{")
        self.cli("--prepare", ok=False)
        (other / "grading.json").write_text('{"summary":{"pass_rate":0}}')
        self.assertEqual(len(json.loads(Path(self.prepare()["benchmark_data_path"]).read_bytes())["runs"]), 2)
        (self.work / "unknown" / "config" / "outputs").mkdir(parents=True)
        self.cli("--prepare", ok=False)

    def test_unfinished_runs_are_not_silently_omitted(self):
        other = self.case / "without_skill"
        other.mkdir()
        timing = other / "timing.json"
        timing.write_text("{}")
        self.cli("--prepare", ok=False)
        timing.unlink()
        run = other / "run-1"
        run.mkdir()
        self.cli("--prepare", ok=False)
        (run / "timing.json").write_text("{}")
        self.cli("--prepare", ok=False)
        (run / "grading.json").write_text('{"summary":{"pass_rate":1}}')
        request = self.prepare()
        (other / "run-2").mkdir()
        Path(request["output_path"]).write_text("[]")
        self.cli("--analysis", request["id"], ok=False)

    def interrupt(self, target, *args):
        script = """
import os, runpy, sys
from pathlib import Path
target = sys.argv.pop(1)
replace, unlink = Path.replace, Path.unlink
def stop_after_write(path, dest):
    result = replace(path, dest)
    if dest.name == target:
        os._exit(73)
    return result
def stop_after_delete(path, *args, **kwargs):
    result = unlink(path, *args, **kwargs)
    if path.name == target:
        os._exit(73)
    return result
Path.replace, Path.unlink = stop_after_write, stop_after_delete
runpy.run_module("scripts.aggregate_benchmark", run_name="__main__")
"""
        stopped = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", "-c", script, target, self.work, *args],
            cwd=SKILL, timeout=15,
        )
        self.assertEqual(stopped.returncode, 73)

    def test_interrupted_stats_refresh_can_resume_analysis(self):
        request = self.prepare()
        Path(request["output_path"]).write_text('["original"]')
        self.interrupt("benchmark.md", "--stats-only")
        self.assertTrue(self.report.with_suffix(".md").exists())
        self.assertFalse(self.report.exists())
        self.cli("--analysis", request["id"])
        self.assertEqual(json.loads(self.report.read_bytes())["notes"], ["original"])

    def test_interrupted_analysis_can_regrade(self):
        old = self.prepare()
        Path(old["output_path"]).write_text('["obsolete"]')
        self.interrupt("benchmark.md", "--analysis", old["id"])
        self.grade.write_text('{"summary":{"pass_rate":0}}')
        new = self.prepare()
        self.cli("--analysis", old["id"], ok=False)
        Path(new["output_path"]).write_text('["corrected"]')
        self.cli("--analysis", new["id"])
        report = json.loads(self.report.read_bytes())
        self.assertEqual(report["notes"], ["corrected"])
        self.assertEqual(report["runs"][0]["result"]["pass_rate"], 0)

    def test_committed_stats_can_retry_after_lost_acknowledgement(self):
        request = self.prepare()
        args = ("--stats-only", "--static", self.page)
        self.interrupt("benchmark.json.request.json", *args)
        files = (self.report, self.report.with_suffix(".md"), self.page)
        before = [path.read_bytes() for path in files]
        time.sleep(1.1)  # Advance past the timestamp precision of the report.
        self.cli(*args)
        self.assertEqual(before, [path.read_bytes() for path in files])
        self.cli("--analysis", request["id"], ok=False)
        self.cli(*args, "--skill-name", "different", ok=False)
        self.assertEqual(before, [path.read_bytes() for path in files])

    def test_unrelated_files_survive(self):
        note = self.work / "notes.md"
        note.write_text("my notes")
        self.cli("-o", self.work / "notes.json", "--stats-only", ok=False)
        self.assertEqual(note.read_text(), "my notes")
        self.page.write_text("my page")
        self.cli("--stats-only", "--static", self.page, ok=False)
        self.assertEqual(self.page.read_text(), "my page")
        self.assertFalse(self.report.exists())

    def test_failed_replacement_keeps_pending_request(self):
        self.cli("--stats-only")
        before = self.report.read_bytes()
        req = self.prepare()
        Path(req["output_path"]).write_text('["ok"]')
        self.page.write_text("do not replace")
        self.cli("--stats-only", "--static", self.page, ok=False)
        self.assertEqual(self.report.read_bytes(), before)
        self.cli("--analysis", req["id"])
        self.assertEqual(json.loads(self.report.read_bytes())["notes"], ["ok"])

    def test_failed_cancellation_rolls_back_replacement(self):
        pending = self.work / "pending"
        pending.write_text("keep")
        unlink = Path.unlink

        def deny_cancellation(path):
            if path == pending:
                raise PermissionError
            unlink(path)

        with patch.object(Path, "unlink", deny_cancellation):
            with self.assertRaises(PermissionError):
                publish(self.work / "journal", pending, self.report,
                        {self.report: b"new"}, [None], lambda: None, cancel=True)
        self.assertEqual(pending.read_text(), "keep")
        self.assertFalse(self.report.exists())

    def test_output_directories_stay_clean(self):
        outputs = self.config / "outputs"
        self.cli("-o", outputs / "summary.json", ok=False)
        self.cli("--stats-only", "--static", outputs / "review.html", ok=False)
        self.cli("--stats-only", "--static", self.work / "runs" / "page.html", ok=False)
        self.assertEqual(list(outputs.iterdir()), [outputs / "answer.txt"])
        self.assertFalse((self.work / "runs").exists())

    def test_empty_workspace_cannot_complete(self):
        self.work = self.work / "empty"
        self.work.mkdir()
        self.cli("--prepare", ok=False)
