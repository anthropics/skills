"""Regression tests for nested output files in the eval viewer.

Run from the repository root with:
    python -m unittest discover -s skills/skill-creator/eval-viewer -p test_generate_review.py
or directly:
    python skills/skill-creator/eval-viewer/test_generate_review.py
"""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

from generate_review import find_runs  # noqa: E402


def outputs_of(files: dict[str, str]) -> list[dict]:
    with tempfile.TemporaryDirectory() as tmp:
        outputs = Path(tmp) / "eval-1" / "with_skill" / "outputs"
        for rel, content in files.items():
            path = outputs / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        runs = find_runs(Path(tmp))
        assert len(runs) == 1
        return runs[0]["outputs"]


class NestedOutputsTest(unittest.TestCase):
    def test_nested_files_are_included_with_relative_names(self):
        outputs = outputs_of({
            "top.txt": "top",
            "site/index.html": "<p>hi</p>",
            "site/css/main.css": "body {}",
        })
        self.assertEqual(
            [o["name"] for o in outputs],
            ["site/css/main.css", "site/index.html", "top.txt"],
        )
        by_name = {o["name"]: o["content"] for o in outputs}
        self.assertEqual(by_name["site/index.html"], "<p>hi</p>")

    def test_same_basename_in_different_folders_stays_distinct(self):
        outputs = outputs_of({
            "a/result.txt": "first",
            "b/result.txt": "second",
        })
        self.assertEqual(
            [(o["name"], o["content"]) for o in outputs],
            [("a/result.txt", "first"), ("b/result.txt", "second")],
        )

    def test_metadata_files_are_excluded_at_any_depth(self):
        outputs = outputs_of({
            "answer.txt": "answer",
            "transcript.md": "top metadata",
            "site/metrics.json": "{}",
            "site/user_notes.md": "nested metadata",
        })
        self.assertEqual([o["name"] for o in outputs], ["answer.txt"])

    def test_top_level_only_outputs_keep_plain_names(self):
        outputs = outputs_of({"one.txt": "1", "two.txt": "2"})
        self.assertEqual([o["name"] for o in outputs], ["one.txt", "two.txt"])


if __name__ == "__main__":
    unittest.main()
