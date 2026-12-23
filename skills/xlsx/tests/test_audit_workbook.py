"""Tests for skills/xlsx/scripts/audit_workbook.py."""

from __future__ import annotations

import json
import re
import sys
import zipfile
from pathlib import Path
from types import SimpleNamespace

import pytest
from openpyxl import Workbook
from openpyxl.workbook.defined_name import DefinedName
from openpyxl.worksheet.formula import ArrayFormula

XLSX_SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
if str(XLSX_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(XLSX_SCRIPTS))

import audit_workbook as aw  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def save_wb(path: Path, build) -> Path:
    wb = Workbook()
    build(wb)
    path.parent.mkdir(parents=True, exist_ok=True)
    wb.save(path)
    return path


def codes(findings, severity: str | None = None):
    return {
        f.code
        for f in findings
        if severity is None or f.severity == severity
    }


def cell_findings(report, sheet: str, cell: str):
    return [f for f in report.findings if f.sheet == sheet and f.cell == cell]


def patch_cached_error(source: Path, target: Path, coord: str, formula_xml: str, cached: str) -> Path:
    """Rewrite a sheet XML so a formula cell carries a cached error value (t='e')."""
    replacement = f'<c r="{coord}" t="e"><f>{formula_xml}</f><v>{cached}</v></c>'
    with zipfile.ZipFile(source) as zin, zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED) as zout:
        patched = False
        for item in zin.infolist():
            data = zin.read(item.filename)
            if item.filename == "xl/worksheets/sheet1.xml":
                text = data.decode("utf-8")
                text, count = re.subn(rf'<c r="{coord}"[^>]*>.*?</c>', replacement, text)
                assert count == 1
                patched = True
                data = text.encode("utf-8")
            zout.writestr(item, data)
    assert patched
    return target


# ---------------------------------------------------------------------------
# Formula canonicalization
# ---------------------------------------------------------------------------


def test_canonicalize_formula_horizontal_and_vertical_drags():
    # Dragged across columns: relative column shifts, absolute $B$1 stays fixed.
    assert aw.canonicalize_formula("=B2*$B$1", 2, 3) == aw.canonicalize_formula("=C2*$B$1", 2, 4)
    # Dragged down rows.
    assert aw.canonicalize_formula("=B2*$B$1", 3, 2) == aw.canonicalize_formula("=B3*$B$1", 4, 2)
    # A relative range shifts both ends.
    assert aw.canonicalize_formula("=SUM(B2:D2)", 3, 5) == aw.canonicalize_formula("=SUM(C2:E2)", 3, 6)


def test_canonicalize_formula_absolute_vs_relative_differ():
    relative = aw.canonicalize_formula("=B2*$B$1", 3, 2)
    changed_anchor = aw.canonicalize_formula("=B2*$B$2", 3, 2)
    assert relative != changed_anchor
    assert aw.canonicalize_formula("=$B2", 3, 2) != aw.canonicalize_formula("=B2", 3, 2)


def test_canonicalize_formula_whitespace_case_and_strings():
    a = aw.canonicalize_formula("=sum( b2 : d2 )", 3, 5)
    b = aw.canonicalize_formula("=SUM(B2:D2)", 3, 5)
    assert a == b

    with_string = aw.canonicalize_formula('=IF(A1="Q1",A1,"B2")', 3, 3)
    assert '"Q1"' in with_string and '"B2"' in with_string
    # String literal case is significant, cell refs outside strings shift normally.
    other_string = aw.canonicalize_formula('=IF(B1="Q1",B1,"B2")', 3, 4)
    assert with_string == other_string
    different_literal = aw.canonicalize_formula('=IF(B1="q1",B1,"B2")', 3, 4)
    assert with_string != different_literal


def test_canonicalize_formula_sheet_names_and_functions():
    assert aw.canonicalize_formula("=Sheet2!A1", 2, 2) == aw.canonicalize_formula("=Sheet2!B1", 2, 3)
    assert aw.canonicalize_formula("='My Sheet'!A1", 2, 2) == aw.canonicalize_formula("='My Sheet'!B1", 2, 3)
    # LOG10 is a function name, not cell LOG10.
    canonical = aw.canonicalize_formula("=LOG10(A1)", 2, 2)
    assert "LOG10(" in canonical


def test_canonicalize_formula_skips_defined_names():
    without_skip = aw.canonicalize_formula("=FY2024*A1", 2, 2)
    with_skip = aw.canonicalize_formula("=FY2024*A1", 2, 2, skip_names={"fy2024"})
    assert with_skip != without_skip
    assert "FY2024" in with_skip
    assert with_skip == aw.canonicalize_formula("=FY2024*B2", 3, 3, skip_names={"fy2024"})


def test_contiguous_runs_and_strip_string_literals():
    runs = aw._contiguous_runs({1: "a", 2: "b", 3: "c", 5: "e", 6: "f"})
    assert runs == [[(1, "a"), (2, "b"), (3, "c")], [(5, "e"), (6, "f")]]
    assert aw._strip_string_literals('=IF(A1="#REF!", "x", "#N/A")') == '=IF(A1="", "", "")'


# ---------------------------------------------------------------------------
# Clean models
# ---------------------------------------------------------------------------


def test_clean_model_has_no_errors_or_warnings(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws.append(["Item", "Y1", "Y2", "Y3", "Y4"])
        ws.append(["Revenue", 100, 110, 121, 133])
        ws.append(["Cost", 60, 66, 72.6, 79.86])
        for col in "BCDE":
            ws[f"{col}4"] = f"={col}2-{col}3"
            ws[f"{col}5"] = f"={col}4/{col}2"
        # Vertical column, consistent formulas.
        for row in range(2, 6):
            ws[f"H{row}"] = f"=B{row}*2"
        # Absolute anchors dragged across.
        ws["B7"] = "=B2*$B$2"
        ws["C7"] = "=C2*$B$2"
        ws["D7"] = "=D2*$B$2"

    path = save_wb(tmp_path / "clean.xlsx", build)
    report = aw.audit_workbook(path)
    assert report.ok
    assert report.errors == []
    assert report.warnings == []
    assert codes(report.findings) == {"missing_cached_values"}
    assert report.stats["formulas"] == 15
    assert report.stats["formulas_without_cached_value"] == 15
    assert report.sheets[0]["name"] == "Model"
    assert report.sheets[0]["formulas"] == 15
    assert report.sheets[0]["errors"] == 0


# ---------------------------------------------------------------------------
# Error values, broken references, cached errors, literals
# ---------------------------------------------------------------------------


def test_error_value_and_broken_reference(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Sheet1"
        ws["A1"] = "#DIV/0!"
        ws["A2"] = "=SUM(#REF!A1:A3)"
        ws["A3"] = "=IFERROR(A4,#N/A)"
        ws["A4"] = '=IF(A5="#N/A","ok","bad")'
        ws["B1"] = "=1/0"

    path = save_wb(tmp_path / "errors.xlsx", build)
    report = aw.audit_workbook(path)
    assert not report.ok

    assert [(f.code, f.cell) for f in report.errors] == [
        ("error_value", "A1"),
        ("broken_reference", "A2"),
    ]
    assert [f.cell for f in report.warnings if f.code == "error_literal_in_formula"] == ["A3"]
    assert not cell_findings(report, "Sheet1", "A4")  # "#N/A" inside a string literal is fine
    assert not cell_findings(report, "Sheet1", "B1")  # =1/0 is only flagged with a cached error


def test_cached_error_detection(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Sheet1"
        ws["A1"] = "=1/0"

    source = save_wb(tmp_path / "no_cache.xlsx", build)
    patched = patch_cached_error(source, tmp_path / "cached_error.xlsx", "A1", "1/0", "#DIV/0!")

    report = aw.audit_workbook(patched)
    assert [(f.code, f.sheet, f.cell) for f in report.errors] == [("cached_error", "Sheet1", "A1")]
    assert "#DIV/0!" in report.errors[0].message
    assert report.stats["formulas_without_cached_value"] == 0
    assert "missing_cached_values" not in codes(report.findings)


def test_array_formula_cells_are_read(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Sheet1"
        ws["A1"] = "=1+1"
        ws["B1"] = ArrayFormula("B1", "=SUM(#REF!A1:A2)")

    path = save_wb(tmp_path / "array.xlsx", build)
    report = aw.audit_workbook(path)
    assert [(f.code, f.cell) for f in report.errors] == [("broken_reference", "B1")]
    assert report.stats["formulas"] == 2


# ---------------------------------------------------------------------------
# External links and defined names
# ---------------------------------------------------------------------------


def test_external_link_formula_and_defined_names(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["A1"] = "='[1]Returns Analysis'!$B$2"
        ws["A2"] = "=SUM('Sheet 1'!A1:A2)"
        wb.defined_names.add(DefinedName("BrokenName", attr_text="=#REF!$A$1"))
        wb.defined_names.add(DefinedName("ExtName", attr_text="='[1]Sheet'!$A$1"))
        wb.defined_names.add(DefinedName("GoodName", attr_text="=Model!$A$1"))

    path = save_wb(tmp_path / "links.xlsx", build)
    report = aw.audit_workbook(path)
    ext = [f for f in report.warnings if f.code == "external_link_formula"]
    assert [(f.sheet, f.cell) for f in ext] == [("Model", "A1")]
    assert not cell_findings(report, "Model", "A2")

    errors = [f for f in report.errors if f.code == "defined_name_broken"]
    assert len(errors) == 1 and "BrokenName" in errors[0].message

    name_warnings = [f for f in report.warnings if f.code == "defined_name_external_link"]
    assert len(name_warnings) == 1 and "ExtName" in name_warnings[0].message
    assert not any("GoodName" in f.message for f in report.findings)


def test_external_link_parts_helper():
    wb = SimpleNamespace(
        _external_links=[
            SimpleNamespace(Target="file:///C:/other/workbook.xlsx"),
            SimpleNamespace(target="book.xlsx"),
        ]
    )
    findings = aw._external_link_findings(wb)
    assert codes(findings) == {"external_link_part"}
    assert len(findings) == 2
    assert "workbook.xlsx" in findings[0].message
    assert "book.xlsx" in findings[1].message


# ---------------------------------------------------------------------------
# Inconsistent formulas
# ---------------------------------------------------------------------------


def test_inconsistent_formula_outlier_mid_row(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        for col in "BCDE":
            ws[f"{col}1"] = 10
        ws["C2"] = "=B2*2"
        ws["D2"] = "=C2*2"
        ws["E2"] = "=D2*3"  # lone edited cell

    path = save_wb(tmp_path / "row_outlier.xlsx", build)
    report = aw.audit_workbook(path)
    assert [(f.code, f.cell) for f in report.errors] == [("inconsistent_formula", "E2")]
    message = report.errors[0].message
    assert "row 2 range C2:E2" in message
    assert "D2" in message
    assert "=D2*3" in message


def test_inconsistent_formula_first_cell_outlier(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["B2"] = "=A2*5"  # wrong multiplier at the start of the run
        ws["C2"] = "=B2*2"
        ws["D2"] = "=C2*2"

    path = save_wb(tmp_path / "first_outlier.xlsx", build)
    report = aw.audit_workbook(path)
    assert [(f.code, f.cell) for f in report.errors] == [("inconsistent_formula", "B2")]
    assert "row 2 range B2:D2" in report.errors[0].message


def test_inconsistent_formula_vertical_outlier(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        for row in range(2, 6):
            ws[f"A{row}"] = row
        ws["B2"] = "=A2*2"
        ws["B3"] = "=A3*2"
        ws["B4"] = "=A4*2"
        ws["B5"] = "=A5*7"

    path = save_wb(tmp_path / "col_outlier.xlsx", build)
    report = aw.audit_workbook(path)
    assert [(f.code, f.cell) for f in report.errors] == [("inconsistent_formula", "B5")]
    assert "column B range B2:B5" in report.errors[0].message


def test_inconsistent_formula_all_distinct_or_short_runs_not_flagged(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["B2"] = "=1+1"
        ws["C2"] = "=2+2"
        ws["D2"] = "=3+3"  # all different -> ambiguous, not flagged
        ws["B5"] = "=A1*2"
        ws["C5"] = "=B1*9"  # only two formula cells -> not flagged

    path = save_wb(tmp_path / "ambiguous.xlsx", build)
    report = aw.audit_workbook(path)
    assert report.errors == []


def test_inconsistent_formula_tie_is_not_flagged(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["B2"] = "=A2*2"
        ws["C2"] = "=B2*2"
        ws["D2"] = "=C2*3"
        ws["E2"] = "=D2*3"  # 2 vs 2 tie -> no majority

    path = save_wb(tmp_path / "tie.xlsx", build)
    report = aw.audit_workbook(path)
    assert report.errors == []


def test_inconsistent_formula_mixed_run_of_four_flags_minority(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["B2"] = "=A2*2"
        ws["C2"] = "=B2*2"
        ws["D2"] = "=C2*2"
        ws["E2"] = "=D2*9"

    path = save_wb(tmp_path / "four.xlsx", build)
    report = aw.audit_workbook(path)
    assert [(f.code, f.cell) for f in report.errors] == [("inconsistent_formula", "E2")]


def test_inconsistent_formula_ignores_whitespace_case_and_sheet_names(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["B2"] = "= a2 * 2 "
        ws["C2"] = "=B2*2"
        ws["D2"] = "=C2*2"
        # Same pattern with spaces/case differences should not be flagged.
        ws["B4"] = "=sum( b3 : b3 )"
        ws["C4"] = "=SUM(C3:C3)"
        ws["D4"] = "=SUM(D3:D3)"
        # Sheet-qualified references dragged across.
        ws["B6"] = "=Data!A1*2"
        ws["C6"] = "=Data!B1*2"
        ws["D6"] = "=Data!C1*2"

    # Fix B2/C2 to a consistent run (replace makes C2 '=B2*2' -> same signature as B2).
    path = save_wb(tmp_path / "normalized.xlsx", build)
    report = aw.audit_workbook(path)
    assert report.errors == []


def test_inconsistent_formula_sheet_ref_outlier(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["B2"] = "=Data!A1*2"
        ws["C2"] = "=Data!B1*2"
        ws["D2"] = "=Data!C1*2"
        ws["E2"] = "=Data!D2*2"  # row drift: should be Data!D1

    path = save_wb(tmp_path / "sheet_ref.xlsx", build)
    report = aw.audit_workbook(path)
    assert [(f.code, f.cell) for f in report.errors] == [("inconsistent_formula", "E2")]


def test_inconsistent_formula_string_literals_do_not_shift(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["B2"] = '=IF(A2>0,"A1","B2")'
        ws["C2"] = '=IF(B2>0,"A1","B2")'
        ws["D2"] = '=IF(C2>0,"A1","B2")'

    path = save_wb(tmp_path / "strings.xlsx", build)
    report = aw.audit_workbook(path)
    assert report.errors == []


def test_inconsistent_formula_skips_defined_names(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        wb.defined_names.add(DefinedName("FY2024", attr_text="=Model!$A$1"))
        ws["B2"] = "=FY2024*A2"
        ws["C2"] = "=FY2024*B2"
        ws["D2"] = "=FY2024*C2"

    path = save_wb(tmp_path / "named.xlsx", build)
    report = aw.audit_workbook(path)
    assert report.errors == []


def test_inconsistent_formula_outlier_in_row_and_column_reported_once(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        for row in range(2, 6):
            ws[f"A{row}"] = row
            ws[f"B{row}"] = row * 10
        # Column C consistent, giving column D a majority pattern.
        for row in range(2, 6):
            ws[f"C{row}"] = f"=B{row}*2"
        # Column D: rows 2,3,5 consistent; D4 is the outlier.
        ws["D2"] = "=C2*2"
        ws["D3"] = "=C3*2"
        ws["D4"] = "=C4*9"
        ws["D5"] = "=C5*2"
        # Row 4: B4, C4, D4(outlier), E4 -> 3 vs 1 majority.
        ws["B4"] = "=A4*2"
        ws["E4"] = "=D4*2"

    path = save_wb(tmp_path / "both_axes.xlsx", build)
    report = aw.audit_workbook(path)
    flagged = [(f.code, f.cell) for f in report.errors]
    assert flagged == [("inconsistent_formula", "D4")]


# ---------------------------------------------------------------------------
# Info findings, ignored codes, JSON/CLI
# ---------------------------------------------------------------------------


def test_hidden_sheet_and_missing_cached_info(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Visible"
        ws["A1"] = "=1+1"
        hidden = wb.create_sheet("Hidden")
        hidden["A1"] = "=2+2"
        hidden.sheet_state = "hidden"

    path = save_wb(tmp_path / "hidden.xlsx", build)
    report = aw.audit_workbook(path)
    assert report.ok
    assert report.errors == [] and report.warnings == []
    hidden_findings = [f for f in report.infos if f.code == "hidden_sheet"]
    assert len(hidden_findings) == 1 and hidden_findings[0].sheet == "Hidden"
    missing = [f for f in report.infos if f.code == "missing_cached_values"]
    assert len(missing) == 1 and "2 formula cell(s)" in missing[0].message
    assert report.stats["hidden_sheets"] == 1
    assert report.stats["formulas"] == 2
    assert report.stats["formulas_without_cached_value"] == 2


def test_ignore_codes_filters_findings(tmp_path: Path):
    def build(wb):
        ws = wb.active
        ws.title = "Sheet1"
        ws["A1"] = "=SUM(#REF!A1:A2)"
        ws["A2"] = "='[1]Sheet'!A1"

    path = save_wb(tmp_path / "ignore.xlsx", build)
    report = aw.audit_workbook(path)
    assert codes(report.errors) == {"broken_reference"}
    assert codes(report.warnings) == {"external_link_formula"}
    assert "missing_cached_values" in codes(report.findings)

    filtered = aw.audit_workbook(
        path, ignore=["broken_reference", "external_link_formula", "missing_cached_values"]
    )
    assert filtered.ok
    assert filtered.findings == []
    assert filtered.ignored_codes == [
        "broken_reference",
        "external_link_formula",
        "missing_cached_values",
    ]


def test_cli_json_and_human_output(tmp_path: Path, capsys):
    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["A1"] = "#DIV/0!"
        ws["B1"] = "=A1+1"

    path = save_wb(tmp_path / "cli.xlsx", build)

    rc = aw.main([str(path), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 1
    assert data["ok"] is False
    assert data["summary"]["errors"] == 1
    assert data["summary"]["sheets"] == 1
    assert data["sheets"][0]["name"] == "Model"
    finding = data["findings"][0]
    assert finding == {
        "severity": "error",
        "code": "error_value",
        "sheet": "Model",
        "cell": "A1",
        "message": "Cell contains Excel error value '#DIV/0!'",
    }

    rc = aw.main([str(path)])
    text = capsys.readouterr().out
    assert rc == 1
    assert "Workbook audit:" in text
    assert "ERROR   [error_value] Model!A1" in text
    assert "Summary: 1 error(s)" in text and "FAIL" in text


def test_cli_strict_exit_codes(tmp_path: Path, capsys):
    def warning_only(wb):
        ws = wb.active
        ws.title = "Sheet1"
        ws["A1"] = "='[1]Sheet'!A1"

    warning_path = save_wb(tmp_path / "warning.xlsx", warning_only)
    assert aw.main([str(warning_path)]) == 0
    assert aw.main([str(warning_path), "--strict"]) == 1

    def clean(wb):
        ws = wb.active
        ws.title = "Sheet1"
        ws["A1"] = 123

    clean_path = save_wb(tmp_path / "clean.xlsx", clean)
    assert aw.main([str(clean_path), "--strict"]) == 0

    # Ignoring the only warning code lets --strict pass.
    assert aw.main([str(warning_path), "--strict", "--ignore", "external_link_formula"]) == 0
    capsys.readouterr()


def test_cli_errors_missing_unsupported_invalid(tmp_path: Path, capsys):
    rc = aw.main([str(tmp_path / "missing.xlsx"), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 1 and "File not found" in data["error"]

    csv_file = tmp_path / "data.csv"
    csv_file.write_text("a,b\n1,2\n", encoding="utf-8")
    rc = aw.main([str(csv_file)])
    assert rc == 1
    assert "Unsupported file type" in capsys.readouterr().err

    bogus = tmp_path / "bogus.xlsx"
    bogus.write_text("this is not a workbook", encoding="utf-8")
    rc = aw.main([str(bogus)])
    assert rc == 1
    assert "Cannot open workbook" in capsys.readouterr().err

    with pytest.raises(aw.AuditError):
        aw.audit_workbook(csv_file)


def test_direct_script_execution(tmp_path: Path):
    import subprocess

    def build(wb):
        ws = wb.active
        ws.title = "Model"
        ws["C2"] = "=B2*2"
        ws["D2"] = "=C2*2"
        ws["E2"] = "=D2*3"

    path = save_wb(tmp_path / "direct.xlsx", build)
    script = XLSX_SCRIPTS / "audit_workbook.py"
    result = subprocess.run(
        [sys.executable, str(script), str(path), "--json"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert result.returncode == 1
    data = json.loads(result.stdout)
    assert data["ok"] is False
    assert [f["code"] for f in data["findings"] if f["severity"] == "error"] == [
        "inconsistent_formula"
    ]
