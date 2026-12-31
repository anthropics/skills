import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from scripts.run_loop import run_loop


class LiveReportTest(unittest.TestCase):
    @patch("scripts.run_loop.improve_description", return_value="second")
    @patch("scripts.run_loop.run_eval")
    def test_live_report_keeps_best_held_out_description(self, run_eval, improve):
        queries = [{"query": q, "should_trigger": True} for q in ("one", "two")]

        def evaluate(*, eval_set, description, **kwargs):
            # run_loop submits training queries first, followed by held-out queries.
            return {
                "results": [
                    {**item, "pass": passed, "runs": 1, "triggers": int(passed)}
                    for item, passed in zip(eval_set, [False, description == "first"])
                ]
            }

        run_eval.side_effect = evaluate
        with TemporaryDirectory() as tmp:
            skill = Path(tmp)
            (skill / "SKILL.md").write_text("---\nname: demo\ndescription: first\n---\n")
            report = skill / "report.html"
            result = run_loop(
                eval_set=queries,
                skill_path=skill,
                description_override=None,
                num_workers=1,
                timeout=1,
                max_iterations=2,
                runs_per_query=1,
                trigger_threshold=0.5,
                holdout=0.5,
                model="unused",
                verbose=False,
                live_report_path=report,
            )
            html = report.read_text()

        self.assertEqual(result["final_description"], "second")
        self.assertEqual(result["best_description"], "first")
        self.assertIn("<strong>Best:</strong> first</p>", html)
        self.assertIn("<strong>Best Score:</strong> 1/1 (test)</p>", html)
