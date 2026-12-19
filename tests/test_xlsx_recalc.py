import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/xlsx/scripts"))
try:
    from recalc import _splice
finally:
    sys.path.pop(0)


class RecalcTests(unittest.TestCase):
    def test_updates_formula_cache_when_only_the_type_changes(self):
        sheet = (
            b'<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
            b'<sheetData><row r="1">'
            b'<c r="A1"%s><f>1&gt;2</f><v>0</v></c>'
            b'<c r="B1"%s><f>2&gt;1</f><v>1</v></c>'
            b'<c r="C1"%s><f>1+0</f><v>1</v></c>'
            b'<c r="D1"><f>0.1+0.2</f><v>0.3</v></c>'
            b'<c r="E1"%s><f>1-1</f><v>0</v></c>'
            b'<c r="F1" t="b"><f>1=1</f><v>1</v></c>'
            b"</row></sheetData></worksheet>"
        )
        boolean = b' t="b"'
        original = sheet % (b"", b"", boolean, boolean)
        computed = {
            (1, 1): (b"b", b"0"),
            (1, 2): (b"b", b"1"),
            (1, 3): (b"n", b"1"),
            (1, 4): (b"n", b"0.30000000000000004"),
            (1, 5): (b"n", b"0"),
            (1, 6): (b"b", b"1"),
        }

        result = _splice(original, computed, set(), {}, "Sheet1", set(), {})

        self.assertEqual(result, sheet % (boolean, boolean, b"", b""))


if __name__ == "__main__":
    unittest.main()
