"""Regression tests for parse_skill_md multiline descriptions.

Run from the repository root with:
    python -m unittest discover -s skills/skill-creator/scripts -p test_utils.py
or directly:
    python skills/skill-creator/scripts/test_utils.py
"""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))

from utils import parse_skill_md  # noqa: E402


def parse(frontmatter: str) -> tuple[str, str]:
    with tempfile.TemporaryDirectory() as tmp:
        skill = Path(tmp)
        (skill / "SKILL.md").write_text(f"---\n{frontmatter}---\nbody\n")
        name, description, _ = parse_skill_md(skill)
        return name, description


class ParseSkillMdTest(unittest.TestCase):
    def test_plain_one_line(self):
        self.assertEqual(
            parse("name: demo\ndescription: plain one line\n"),
            ("demo", "plain one line"),
        )

    def test_plain_multiline_is_folded_not_truncated(self):
        _, description = parse(
            "name: demo\n"
            "description: first line\n"
            "  second line\n"
            "  third line\n"
        )
        self.assertEqual(description, "first line second line third line")

    def test_plain_multiline_blank_line_starts_new_paragraph(self):
        _, description = parse(
            "name: demo\ndescription: first\n\n  second paragraph\n"
        )
        self.assertEqual(description, "first\nsecond paragraph")

    def test_folded_block_keeps_paragraph_after_blank_line(self):
        _, description = parse(
            "name: demo\n"
            "description: >\n"
            "  first paragraph\n"
            "  still first\n"
            "\n"
            "  second paragraph\n"
        )
        self.assertEqual(
            description, "first paragraph still first\nsecond paragraph"
        )

    def test_literal_block_keeps_newlines_and_blank_line(self):
        _, description = parse(
            "name: demo\n"
            "description: |\n"
            "  line one\n"
            "  line two\n"
            "\n"
            "  line four\n"
        )
        self.assertEqual(description, "line one\nline two\n\nline four")

    def test_block_scalar_stops_at_next_key(self):
        name, description = parse(
            "description: >-\n  only line\nname: demo\nlicense: MIT\n"
        )
        self.assertEqual((name, description), ("demo", "only line"))

    def test_double_quoted_multiline(self):
        _, description = parse(
            'name: demo\ndescription: "first line\n  second line"\n'
        )
        self.assertEqual(description, "first line second line")

    def test_single_quoted_multiline(self):
        _, description = parse(
            "name: demo\ndescription: 'first line\n  second line'\n"
        )
        self.assertEqual(description, "first line second line")

    def test_indented_plain_value_on_next_line(self):
        _, description = parse(
            "name: demo\ndescription:\n  indented plain\n  continues\n"
        )
        self.assertEqual(description, "indented plain continues")

    def test_key_after_plain_description_is_not_swallowed(self):
        name, description = parse(
            "name: demo\ndescription: plain\nlicense: MIT\n"
        )
        self.assertEqual((name, description), ("demo", "plain"))


if __name__ == "__main__":
    unittest.main()
