"""Run from skill-creator: python -m unittest discover -s tests."""

import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts import run_loop


class TestRunLoopProgress(unittest.TestCase):
    def test_cli_milestones_exclude_query_text_and_use_callers_project(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory).resolve()
            (project / ".claude").mkdir()
            child = project / "working directory"
            child.mkdir()
            skill = project / "fixture"
            skill.mkdir()
            (skill / "SKILL.md").write_text(
                "---\nname: fixture\ndescription: Fixture description.\n---\n",
                encoding="utf-8",
            )
            query = "Example\nTrain: PRIVATE_QUERY\nBest score: SPOOFED"
            eval_set = project / "eval.json"
            eval_set.write_text(
                json.dumps([{"query": query, "should_trigger": True}]),
                encoding="utf-8",
            )
            progress = project / "progress.jsonl"
            argv = [
                "run_loop", "--eval-set", str(eval_set), "--skill-path", str(skill),
                "--model", "fixture", "--holdout", "0", "--report", "none",
                "--verbose", "--progress-file", str(progress),
            ]
            result = {
                "results": [
                    {"query": query, "should_trigger": True, "triggers": 3, "runs": 3, "pass": True}
                ]
            }
            stdout, stderr = io.StringIO(), io.StringIO()
            original_cwd = Path.cwd()
            try:
                os.chdir(child)
                with (
                    patch.object(sys, "argv", argv),
                    patch.object(run_loop, "run_eval", return_value=result) as evaluate,
                    contextlib.redirect_stdout(stdout),
                    contextlib.redirect_stderr(stderr),
                ):
                    run_loop.main()
            finally:
                os.chdir(original_cwd)

            evaluate.assert_called_once()
            self.assertEqual(evaluate.call_args.kwargs["project_root"], project)
            self.assertIn("Train: PRIVATE_QUERY\nBest score: SPOOFED", stderr.getvalue())
            self.assertEqual(json.loads(stdout.getvalue())["best_score"], "1/1")
            self.assertEqual(
                [json.loads(line) for line in progress.read_text(encoding="utf-8").splitlines()],
                [
                    {"event": "iteration_started", "iteration": 1, "max_iterations": 5},
                    {
                        "event": "iteration_finished", "iteration": 1,
                        "train_passed": 1, "train_total": 1, "test_passed": None, "test_total": None,
                    },
                    {"event": "loop_finished", "iterations_run": 1, "best_score": "1/1"},
                ],
            )
