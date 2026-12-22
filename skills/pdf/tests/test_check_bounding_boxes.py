import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).parents[1] / "scripts" / "check_bounding_boxes.py"


class CheckBoundingBoxesCliTests(unittest.TestCase):
    def _run(self, fields: dict) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as directory:
            fields_path = Path(directory) / "fields.json"
            fields_path.write_text(json.dumps(fields), encoding="utf-8")
            return subprocess.run(
                [sys.executable, str(SCRIPT), str(fields_path)],
                capture_output=True,
                text=True,
                check=False,
            )

    def test_overlapping_boxes_fail_the_cli(self):
        result = self._run(
            {
                "form_fields": [
                    {
                        "description": "name",
                        "label_bounding_box": [0, 0, 10, 10],
                        "entry_bounding_box": [5, 5, 15, 15],
                        "page_number": 1,
                    }
                ]
            }
        )

        self.assertEqual(result.returncode, 1)
        self.assertIn("FAILURE:", result.stdout)

    def test_valid_boxes_pass_the_cli(self):
        result = self._run(
            {
                "form_fields": [
                    {
                        "description": "name",
                        "label_bounding_box": [0, 0, 10, 10],
                        "entry_bounding_box": [20, 0, 30, 20],
                        "page_number": 1,
                    }
                ]
            }
        )

        self.assertEqual(result.returncode, 0)
        self.assertIn("SUCCESS:", result.stdout)
