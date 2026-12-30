"""Exercise the benchmark CLI with offline grading fixtures."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "skills/skill-creator/scripts/aggregate_benchmark.py"


class BenchmarkComparisonTests(unittest.TestCase):
    def benchmark(self, with_skill, without_skill, *, fix_hard_case=False):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for config, counts in (("with_skill", with_skill), ("without_skill", without_skill)):
                for eval_id, count in enumerate(counts):
                    for run in range(1, count + 1):
                        directory = root / f"eval-{eval_id}" / config / f"run-{run}"
                        directory.mkdir(parents=True)
                        passed = eval_id == 0 or (config == "with_skill" and fix_hard_case)
                        grade = {"summary": {"pass_rate": float(passed)}}
                        (directory / "grading.json").write_text(json.dumps(grade), encoding="utf-8")
            process = subprocess.run(
                [sys.executable, "-X", "utf8", str(SCRIPT), tmp],
                check=True, capture_output=True, encoding="utf-8",
            )
            data = json.loads((root / "benchmark.json").read_text(encoding="utf-8"))
            markdown = (root / "benchmark.md").read_text(encoding="utf-8")
            return data, markdown, process.stdout

    def test_equal_run_totals_can_hide_different_eval_weights(self):
        data, markdown, output = self.benchmark((3, 1), (1, 3))
        summary = data["run_summary"]
        self.assertEqual(summary["with_skill"]["pass_rate"]["mean"], 0.75)
        self.assertEqual(summary["without_skill"]["pass_rate"]["mean"], 0.25)
        self.assertEqual(len(data["runs"]), 8)
        self.assertEqual(summary["delta"], {})
        self.assertIsNone(data["metadata"]["runs_per_configuration"])
        self.assertIn(data["notes"][0], markdown)
        self.assertIn(data["notes"][0], output)
        self.assertNotIn("+0.50", output)
        self.assertNotIn("—s", markdown)

    def test_missing_eval_suppresses_comparison(self):
        data, _, _ = self.benchmark((1, 1), (1, 0))
        self.assertEqual(data["run_summary"]["delta"], {})

    def test_proportional_repetitions_keep_delta(self):
        data, _, _ = self.benchmark((2, 2), (1, 1))
        self.assertEqual(data["run_summary"]["delta"]["pass_rate"], "+0.00")
        self.assertEqual(data["notes"], [])

    def test_balanced_runs_keep_real_improvement(self):
        data, markdown, output = self.benchmark((3, 3), (3, 3), fix_hard_case=True)
        self.assertEqual(data["run_summary"]["delta"]["pass_rate"], "+0.50")
        self.assertIn("+0.50", markdown)
        self.assertIn("+0.50", output)


if __name__ == "__main__":
    unittest.main()
