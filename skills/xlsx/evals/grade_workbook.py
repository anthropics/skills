"""Generate synthetic inputs and grade XLSX outputs for issue #2277."""

import argparse
import json
import subprocess
import sys
from contextlib import closing
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from xml.etree.ElementTree import ParseError
from zipfile import BadZipFile

from openpyxl import Workbook, load_workbook
from openpyxl.utils.exceptions import InvalidFileException

EVALS = Path(__file__).with_name("evals.json")


@dataclass(frozen=True)
class Case:
    sheet: str
    inputs: tuple[str, str]
    values: tuple[int, int]
    output: str
    header: str


CASES = {
    1: Case("Orders", ("A2", "B2"), (2, 3), "C", "Total"),
    2: Case("Budget Detail", ("D2", "E2"), (12, 8), "F", "Combined Cost"),
    3: Case("Ledger", ("C2", "D2"), (-9, 4), "E", "Net Adjustments"),
}


def specs():
    return json.loads(EVALS.read_text(encoding="utf-8"))["evals"]


def fixture(case):
    book = Workbook()
    sheet = book.active
    sheet.title = case.sheet
    for cell, value in zip(case.inputs, case.values):
        sheet[cell].offset(row=-1).value = f"Input {cell[0]}"
        sheet[cell] = value
    sheet["A4"] = "=1+1"
    book.create_sheet("Notes")["A1"] = "Keep this sheet."
    return book


def generate(workspace):
    for spec in specs():
        path = workspace / spec["files"][0]
        path.parent.mkdir(parents=True, exist_ok=True)
        fixture(CASES[spec["id"]]).save(path)


def unchanged(original, result, case):
    if result.sheetnames != original.sheetnames:
        return False
    allowed = {f"{case.output}1", f"{case.output}2"}
    for name in original.sheetnames:
        def cells(book):
            return {
                cell.coordinate: (cell.data_type, cell.value)
                for row in book[name].iter_rows()
                for cell in row
                if cell.value is not None and not (name == case.sheet and cell.coordinate in allowed)
            }
        if cells(original) != cells(result):
            return False
    return True


def recalculated_total(path, case):
    with TemporaryDirectory() as directory:
        out = Path(directory)
        profile = (out / "profile").as_uri()
        result = subprocess.run(
            ["soffice", f"-env:UserInstallation={profile}", "--headless",
             "--convert-to", "xlsx", "--outdir", str(out), str(path)],
            capture_output=True, text=True, timeout=75,
        )
        converted = out / path.name
        if result.returncode or not converted.is_file():
            detail = (result.stderr or result.stdout).strip()
            raise ValueError(f"LibreOffice did not produce a recalculated workbook: {detail}")
        with closing(load_workbook(converted, data_only=True)) as book:
            for sheet in book:
                for row in sheet.iter_rows():
                    for cell in row:
                        if cell.data_type == "e":
                            raise ValueError(f"{sheet.title}!{cell.coordinate}: {cell.value}")
            return book[case.sheet][f"{case.output}2"].value


def grade(case_id, output):
    case = CASES[case_id]
    labels = next(spec["expectations"] for spec in specs() if spec["id"] == case_id)
    checks = []

    def check(passed, evidence):
        checks.append({"text": labels[len(checks)], "passed": passed, "evidence": evidence})

    try:
        with closing(load_workbook(output)) as submitted:
            sheet = submitted[case.sheet] if case.sheet in submitted.sheetnames else None
            header = sheet[f"{case.output}1"].value if sheet is not None else None
            formula = sheet is not None and sheet[f"{case.output}2"].data_type == "f"
            check(header == case.header, f"Expected {case.header!r}; got {header!r}.")
            check(formula, "Formula cell found." if formula else "No formula in requested cell.")
            preserved = unchanged(fixture(case), submitted, case)
            check(preserved, "Other sheet names, order, values and formulas match the input."
                  if preserved else "Other sheets or cells differ from the input.")
    except (OSError, BadZipFile, InvalidFileException, ParseError, ValueError) as exc:
        while len(checks) < len(labels):
            check(False, f"Cannot read workbook: {exc}")
        return {"expectations": checks}

    # Never recalculate or modify the submitted artifact itself.
    with TemporaryDirectory() as directory:
        scratch = Path(directory) / "result.xlsx"
        for new_input in (None, case.values[0] + 7):
            if not formula:
                check(False, "Requested cell has no formula to evaluate.")
                continue
            try:
                # Re-saving the synthetic workbook clears old formula caches.
                with closing(load_workbook(output)) as changed:
                    if new_input is not None:
                        changed[case.sheet][case.inputs[0]] = new_input
                    changed.save(scratch)
                actual = recalculated_total(scratch, case)
                expected = (case.values[0] if new_input is None else new_input) + case.values[1]
                check(type(actual) in (int, float) and actual == expected,
                      f"Expected {expected}; got {actual!r}.")
            except (OSError, BadZipFile, InvalidFileException, ParseError, KeyError,
                    ValueError, subprocess.TimeoutExpired) as exc:
                check(False, f"Could not verify total: {exc}")
    return {"expectations": checks}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("generate").add_argument("workspace", type=Path)
    grading = commands.add_parser("grade")
    grading.add_argument("case_id", type=int, choices=CASES)
    grading.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.command == "generate":
        generate(args.workspace)
        return 0
    report = grade(args.case_id, args.output)
    print(json.dumps(report, indent=2))
    return 0 if all(check["passed"] for check in report["expectations"]) else 1


if __name__ == "__main__":
    sys.exit(main())
