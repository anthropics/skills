"""Regression tests for comment.py comment id validation.

Run from the repository root with:
    python -m unittest skills.docx.scripts.test_comment
or directly:
    python skills/docx/scripts/test_comment.py
"""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

from comment import add_comment  # noqa: E402


class CommentIdValidationTest(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.unpacked = Path(self._tmp.name)
        (self.unpacked / "word").mkdir()

    @property
    def comments_xml(self):
        return self.unpacked / "word" / "comments.xml"

    def test_explicit_new_id_is_accepted(self):
        comment_id, _, _ = add_comment(self.unpacked, "first", comment_id=5)
        self.assertEqual(comment_id, 5)
        self.assertEqual(self.comments_xml.read_text().count('w:id="5"'), 1)

    def test_duplicate_id_is_rejected_without_writing(self):
        add_comment(self.unpacked, "first", comment_id=5)
        before = self.comments_xml.read_text()
        with self.assertRaises(ValueError):
            add_comment(self.unpacked, "second", comment_id=5)
        self.assertEqual(self.comments_xml.read_text(), before)
        self.assertEqual(self.comments_xml.read_text().count('w:id="5"'), 1)

    def test_negative_id_is_rejected_without_writing(self):
        with self.assertRaises(ValueError):
            add_comment(self.unpacked, "negative", comment_id=-1)
        self.assertFalse(self.comments_xml.exists())

    def test_zero_id_is_accepted(self):
        comment_id, _, _ = add_comment(self.unpacked, "zero", comment_id=0)
        self.assertEqual(comment_id, 0)

    def test_auto_assigned_id_is_still_max_plus_one(self):
        add_comment(self.unpacked, "first", comment_id=5)
        comment_id, _, _ = add_comment(self.unpacked, "second")
        self.assertEqual(comment_id, 6)


if __name__ == "__main__":
    unittest.main()
