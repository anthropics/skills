import tempfile
import unittest
from pathlib import Path

from scripts.quick_validate import validate_skill


class ValidateSkillTest(unittest.TestCase):
    def test_non_string_frontmatter_keys(self):
        cases = [('123: value', '123'), ('on: true\ncustom: value', 'True, custom')]
        for extra, expected in cases:
            with self.subTest(extra=extra), tempfile.TemporaryDirectory() as directory:
                (Path(directory) / 'SKILL.md').write_text(
                    f'---\nname: demo\ndescription: Example\n{extra}\n---\n'
                )
                valid, message = validate_skill(directory)
                self.assertFalse(valid)
                self.assertIn(f'Unexpected key(s) in SKILL.md frontmatter: {expected}.', message)
