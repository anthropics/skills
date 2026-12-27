"""Exercise eval command ownership without invoking the Claude CLI."""

import json
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import run_eval


@patch.object(run_eval, "ProcessPoolExecutor", ThreadPoolExecutor)
class EvalCommandTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.commands = self.root / ".claude" / "commands"
        self.commands.mkdir(parents=True)

    def evaluate(self):
        return run_eval.run_eval(
            [{"query": "try demo", "should_trigger": True}],
            "demo", "first line\nsecond line", 2, 5, self.root, runs_per_query=2,
        )

    def test_overlapping_runs_clean_up_only_their_own_commands(self):
        with run_eval._eval_command(self.root, "demo", "first") as first:
            with run_eval._eval_command(self.root, "demo", "second") as second:
                self.assertNotEqual(first, second)
                self.assertTrue((self.commands / f"{second}.md").is_file())
            self.assertEqual(list(self.commands.iterdir()), [self.commands / f"{first}.md"])
        self.assertEqual(list(self.commands.iterdir()), [])

    def test_creation_collision_leaves_existing_file_intact(self):
        existing = self.commands / "demo-skill-12345678.md"
        existing.write_text("keep")
        with patch.object(run_eval.uuid, "uuid4") as uuid4:
            uuid4.return_value.hex = "12345678"
            with self.assertRaises(FileExistsError):
                self.evaluate()
        self.assertEqual(existing.read_text(), "keep")

    def test_workers_score_the_same_command(self):
        seen = []

        def read_event(*_):
            command, = self.commands.iterdir()
            seen.append((command.name, command.read_text()))
            tool = {"type": "tool_use", "name": "Skill", "input": {"skill": command.stem}}
            event = {"type": "assistant", "message": {"content": [tool]}}
            return (json.dumps(event) + "\n").encode()

        with (
            patch.object(run_eval.subprocess, "Popen") as popen,
            patch.object(run_eval.select, "select", return_value=([1], [], [])),
            patch.object(run_eval.os, "read", side_effect=read_event),
        ):
            popen.return_value.poll.return_value = None
            result = self.evaluate()

        self.assertEqual(result["results"][0]["triggers"], 2)
        self.assertEqual(len(seen), 2)
        self.assertEqual(seen[0], seen[1])
        self.assertIn("  first line\n  second line", seen[0][1])
        self.assertEqual(list(self.commands.iterdir()), [])

    def test_worker_failure_preserves_existing_commands(self):
        for name in ("demo-skill-notes.md", "demo-skill-12345678.md"):
            (self.commands / name).write_text("keep")
        with (
            patch.object(run_eval.subprocess, "Popen", side_effect=OSError("unavailable")) as popen,
            patch("sys.stderr"),
        ):
            result = self.evaluate()
        self.assertEqual(popen.call_count, 2)

        self.assertEqual(result["results"][0]["triggers"], 0)
        self.assertEqual(
            {p.name: p.read_text() for p in self.commands.iterdir()},
            {"demo-skill-notes.md": "keep", "demo-skill-12345678.md": "keep"},
        )
