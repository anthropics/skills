"""Run from skill-creator with python -m unittest discover -s tests."""

import unittest
from unittest.mock import patch

from scripts.improve_description import improve_description


class ImproveDescriptionTest(unittest.TestCase):
    def improve(self, *responses, current="Keep this description."):
        with patch("scripts.improve_description._call_claude", side_effect=responses) as call:
            result = improve_description(
                "demo",
                "Sample skill",
                current,
                {"results": [], "summary": {"passed": 0, "total": 0}},
                [],
                model="stub",
            )
        self.assertEqual(call.call_count, len(responses))
        return result

    def test_exact_limit_needs_no_retry(self):
        self.assertEqual(self.improve("x" * 1024), "x" * 1024)

    def test_retries_each_invalid_description(self):
        for invalid in ("Convert <csv files", "Convert csv> files", "x" * 1025):
            with self.subTest(invalid=invalid[:20]):
                result = self.improve(
                    invalid, "<new_description>Convert CSV files.</new_description>"
                )
                self.assertEqual(result, "Convert CSV files.")

    def test_invalid_retry_keeps_current_description(self):
        for first, second in (("x" * 1100, "y" * 1025), ("<csv>", "a > b"), ("x" * 1100, "<csv>")):
            with self.subTest(second=second[:20]):
                self.assertEqual(self.improve(first, second), "Keep this description.")

    def test_invalid_retry_without_valid_fallback_fails(self):
        with self.assertRaisesRegex(ValueError, "angle brackets"):
            self.improve("<csv>", "<xml>", current="<old>")
