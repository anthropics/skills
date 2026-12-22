import shutil
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from openpyxl import load_workbook

from grade_workbook import CASES, fixture, generate, grade, specs


class WorkbookEvalTests(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)
        self.output = self.work / "output.xlsx"

    def test_generate_creates_all_declared_inputs(self):
        generate(self.work)
        for spec in specs():
            with self.subTest(case=spec["id"]):
                case = CASES[spec["id"]]
                book = load_workbook(self.work / spec["files"][0])
                self.addCleanup(book.close)
                self.assertEqual(tuple(book[case.sheet][c].value for c in case.inputs), case.values)

    def test_grader_distinguishes_good_outputs_from_negative_controls(self):
        for case_id in CASES:
            case = CASES[case_id]
            first, second = case.inputs
            for variant, expected in {
                "correct": [True, True, True, True, True],
                "hardcoded": [True, False, True, False, False],
                "wrong_range": [True, True, True, False, False],
                "stale_total": [True, True, True, True, False],
                "changed_header": [False, True, True, True, True],
                "missing_sheet": [True, True, False, True, True],
                "changed_existing_formula": [True, True, False, True, True],
                "recalc_error": [True, True, True, False, False],
            }.items():
                with self.subTest(case=case_id, variant=variant):
                    book = fixture(case)
                    ws = book[case.sheet]
                    ws[f"{case.output}1"] = "Wrong" if variant == "changed_header" else case.header
                    ws[f"{case.output}2"] = {
                        "hardcoded": sum(case.values), "wrong_range": f"={first}",
                    }.get(variant, f"={first}+{second}")
                    if variant == "missing_sheet":
                        del book["Notes"]
                    if variant == "changed_existing_formula":
                        ws["A4"] = "=2"
                    book.save(self.output)
                    before = self.output.read_bytes()

                    def fake_recalculation(path, _):
                        if variant == "recalc_error":
                            raise ValueError("no recalculated value")
                        if variant == "stale_total":
                            return sum(case.values)
                        scratch = load_workbook(path)
                        try:
                            inputs = scratch[case.sheet]
                            return inputs[first].value + (
                                0 if variant == "wrong_range" else inputs[second].value
                            )
                        finally:
                            scratch.close()

                    with patch("grade_workbook.recalculated_total", side_effect=fake_recalculation):
                        checks = grade(case_id, self.output)["expectations"]
                    self.assertEqual([check["passed"] for check in checks], expected)
                    self.assertEqual(self.output.read_bytes(), before)

    def test_unreadable_output_fails_all_expectations(self):
        self.output.write_text("not an XLSX", encoding="utf-8")
        checks = grade(1, self.output)["expectations"]
        self.assertEqual(len(checks), 5)
        self.assertTrue(all(not check["passed"] for check in checks))

    @unittest.skipUnless(shutil.which("soffice"), "requires LibreOffice")
    def test_recalculates_with_headless_libreoffice(self):
        for formula, expected in (("=SUM(A2:B2)", True), ("=SUM(A2:A2)", False)):
            with self.subTest(formula=formula):
                book = fixture(CASES[1])
                sheet = book["Orders"]
                sheet["C1"] = "Total"
                sheet["C2"] = formula
                book.save(self.output)
                before = self.output.read_bytes()
                checks = grade(1, self.output)["expectations"]
                self.assertEqual([check["passed"] for check in checks],
                                 [True, True, True, expected, expected])
                self.assertTrue(all("Could not verify" not in c["evidence"] for c in checks))
                self.assertEqual(self.output.read_bytes(), before)
