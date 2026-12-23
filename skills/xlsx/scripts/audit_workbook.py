#!/usr/bin/env python3
"""Static QA audit for an .xlsx / .xlsm workbook (no LibreOffice required).

``recalc.py`` proves formulas evaluate; it cannot catch a wrong range or a
lone edited cell in a row of copied formulas, because those produce clean,
error-free numbers. This script complements it with a structural audit that
reads the workbook twice with openpyxl (formulas and cached values):

  - Error values: literal Excel errors (#DIV/0!, #N/A, ...) and formula cells
    whose cached result is an error.
  - Broken references: formulas containing ``#REF!`` (errors) and other error
    literals embedded in formula text (warnings).
  - External workbook links in formulas, defined names, and link parts.
  - Defined names whose definition contains ``#REF!`` or an external link.
  - Inconsistent formulas: within a contiguous row or column run of three or
    more formula cells, cells whose canonical formula pattern (relative/absolute
    references normalized relative to the cell) differs from the run's majority
    pattern — the classic "one cell mid-row was edited by hand" mistake.
  - Hidden sheets and formula cells with no cached result (informational).

Usage:
    python audit_workbook.py model.xlsx
    python audit_workbook.py model.xlsx --json
    python audit_workbook.py model.xlsx --strict --ignore missing_cached_values
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

try:
    from openpyxl import load_workbook
    from openpyxl.utils import column_index_from_string
    from openpyxl.utils.exceptions import InvalidFileException
except ImportError as exc:  # pragma: no cover - dependency check
    sys.stderr.write(
        "Error: openpyxl is required (pip install openpyxl). "
        f"Import failed: {exc}\n"
    )
    raise SystemExit(1)

SUPPORTED_SUFFIXES = {".xlsx", ".xlsm", ".xltx", ".xltm"}
EXCEL_ERRORS = {
    "#NULL!",
    "#DIV/0!",
    "#VALUE!",
    "#REF!",
    "#NAME?",
    "#NUM!",
    "#N/A",
    "#SPILL!",
    "#CALC!",
    "#FIELD!",
    "#BLOCKED!",
    "#CONNECT!",
    "#UNKNOWN!",
    "#GETTING_DATA",
}
MAX_COLUMN = 16384  # XFD
MAX_ROW = 1048576

_STRING_LITERAL = re.compile(r'"(?:[^"]|"")*"')
_QUOTED_SHEET = re.compile(r"'(?:[^']|'')+'!")
_SHEET_PREFIX = re.compile(r"[A-Z_][A-Z0-9_.]*!")
_CELL_REF = re.compile(r"(?<![A-Z0-9_$.'])(\$?)([A-Z]{1,3})(\$?)(\d+)(?![A-Z0-9_(])")
_EXTERNAL_LINK = re.compile(r"(?:'\[[^\]]+\][^']*'|\[[^\]]+\][^!\s]*)!")
_OTHER_ERROR_LITERAL = re.compile(r"#(?:DIV/0!|N/A|VALUE!|NAME\?|NUM!|NULL!|SPILL!|CALC!)", re.IGNORECASE)
_SEVERITY_ORDER = {"error": 0, "warning": 1, "info": 2}


class AuditError(Exception):
    """User-facing error for unreadable or unsupported workbooks."""


@dataclass
class Finding:
    severity: str  # "error" | "warning" | "info"
    code: str
    message: str
    sheet: str | None = None
    cell: str | None = None

    def to_dict(self) -> dict:
        return {
            "severity": self.severity,
            "code": self.code,
            "sheet": self.sheet,
            "cell": self.cell,
            "message": self.message,
        }


@dataclass
class WorkbookReport:
    file: str
    findings: list[Finding] = field(default_factory=list)
    sheets: list[dict] = field(default_factory=list)
    stats: dict = field(default_factory=dict)
    ignored_codes: list[str] = field(default_factory=list)

    @property
    def errors(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == "error"]

    @property
    def warnings(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == "warning"]

    @property
    def infos(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == "info"]

    @property
    def ok(self) -> bool:
        return not self.errors

    def to_dict(self) -> dict:
        return {
            "file": self.file,
            "ok": self.ok,
            "summary": {
                **self.stats,
                "errors": len(self.errors),
                "warnings": len(self.warnings),
                "infos": len(self.infos),
                "ignored_codes": self.ignored_codes,
            },
            "sheets": self.sheets,
            "findings": [f.to_dict() for f in self.findings],
        }


# ---------------------------------------------------------------------------
# Formula canonicalization (for inconsistent-formula detection)
# ---------------------------------------------------------------------------


def _strip_string_literals(formula: str) -> str:
    """Replace double-quoted string literals with empty quotes."""
    return _STRING_LITERAL.sub('""', formula)


def _normalize_ref(match: re.Match, row: int, column: int, skip_names: set[str]) -> str:
    col_abs, letters, row_abs, digits = match.groups()
    token = f"{letters}{digits}".lower()
    if token in skip_names:
        return match.group(0)
    col_number = column_index_from_string(letters)
    row_number = int(digits)
    if col_number > MAX_COLUMN or row_number < 1 or row_number > MAX_ROW:
        return match.group(0)
    row_part = f"R{row_number}" if row_abs else f"R[{row_number - row:+d}]"
    col_part = f"C{col_number}" if col_abs else f"C[{col_number - column:+d}]"
    return row_part + col_part


def _canonicalize_code(code: str, row: int, column: int, skip_names: set[str]) -> str:
    code = code.upper()
    code = re.sub(r"\s+", "", code)
    code = _QUOTED_SHEET.sub("SHEET!", code)
    code = _SHEET_PREFIX.sub("SHEET!", code)
    return _CELL_REF.sub(lambda m: _normalize_ref(m, row, column, skip_names), code)


def canonicalize_formula(formula: str, row: int, column: int, skip_names: set[str] | None = None) -> str:
    """Return a position-independent signature for an A1-style formula.

    Relative references become R[+dr]C[+dc] offsets from the cell, absolute
    references stay R1C1-style, string literals keep their case, sheet names
    become ``SHEET!``, and whitespace outside strings is removed. Two copied
    formulas (dragged across or down) canonicalize to the same string.
    """
    skip_names = skip_names or set()
    pieces: list[str] = []
    last = 0
    for match in _STRING_LITERAL.finditer(formula):
        pieces.append(_canonicalize_code(formula[last:match.start()], row, column, skip_names))
        pieces.append(match.group(0))
        last = match.end()
    pieces.append(_canonicalize_code(formula[last:], row, column, skip_names))
    return "".join(pieces)


# ---------------------------------------------------------------------------
# Workbook helpers
# ---------------------------------------------------------------------------


def _formula_text(cell) -> str | None:
    """Return the formula string for a formula cell, including ArrayFormula cells."""
    value = cell.value
    if isinstance(value, str) and value.startswith("="):
        return value
    text = getattr(value, "text", None)
    if isinstance(text, str) and text.startswith("="):
        return text
    return None


def _iter_cells(ws):
    """Yield (row, column, cell) for populated cells only."""
    cells = getattr(ws, "_cells", None)
    if cells is not None:
        for (row, column), cell in sorted(cells.items()):
            yield row, column, cell
        return
    for row in ws.iter_rows():
        for cell in row:
            if cell.value is not None:
                yield cell.row, cell.column, cell


def _workbook_defined_name_set(wb) -> set[str]:
    names: set[str] = set()
    try:
        for name, _dn in wb.defined_names.items():
            names.add(str(name).lower())
    except Exception:
        pass
    for ws in wb.worksheets:
        try:
            for name, _dn in ws.defined_names.items():
                names.add(str(name).lower())
        except Exception:
            pass
    return names


def _contiguous_runs(indexed: dict[int, str], *, length: int = 1) -> list[list[tuple[int, str]]]:
    """Split {position: value} into lists of consecutive integer positions."""
    runs: list[list[tuple[int, str]]] = []
    current: list[tuple[int, str]] = []
    previous: int | None = None
    for position in sorted(indexed):
        if previous is not None and position != previous + 1:
            if current:
                runs.append(current)
            current = []
        current.append((position, indexed[position]))
        previous = position
    if current:
        runs.append(current)
    return runs


def _inconsistent_formula_findings(
    ws_title: str,
    formulas_raw: dict[tuple[int, int], str],
    skip_names: set[str],
) -> list[Finding]:
    """Find minority formulas inside contiguous row/column runs of >= 3 formulas."""
    if len(formulas_raw) < 3:
        return []

    by_row: dict[int, dict[int, str]] = defaultdict(dict)
    by_row_raw: dict[int, dict[int, str]] = defaultdict(dict)
    by_col: dict[int, dict[int, str]] = defaultdict(dict)
    by_col_raw: dict[int, dict[int, str]] = defaultdict(dict)
    for (row, column), raw in formulas_raw.items():
        signature = canonicalize_formula(raw, row, column, skip_names)
        by_row[row][column] = signature
        by_row_raw[row][column] = raw
        by_col[column][row] = signature
        by_col_raw[column][row] = raw

    # (row, col) -> (run description, majority coord, majority raw formula, actual coord)
    outliers: dict[tuple[int, int], tuple[str, str, str, str]] = {}

    def scan(groups, raw_groups, axis: str) -> None:
        for line, indexed in sorted(groups.items()):
            raw_indexed = raw_groups[line]
            for run in _contiguous_runs(indexed):
                if len(run) < 3:
                    continue
                counts = Counter(signature for _, signature in run)
                if len(counts) < 2:
                    continue
                ranked = counts.most_common()
                majority_signature, majority_count = ranked[0]
                if majority_count <= 1:
                    continue  # all different: no clear majority to call an outlier
                if len(ranked) > 1 and ranked[1][1] == majority_count:
                    continue  # tie between patterns: no clear majority to call an outlier
                majority_position = next(pos for pos, sig in run if sig == majority_signature)
                run_start, run_end = run[0][0], run[-1][0]
                for position, signature in run:
                    if signature == majority_signature:
                        continue
                    if axis == "row":
                        cell = (line, position)
                        actual_coord = f"{_col_letter(position)}{line}"
                        rep_coord = f"{_col_letter(majority_position)}{line}"
                        run_desc = (
                            f"row {line} range {_col_letter(run_start)}{line}:"
                            f"{_col_letter(run_end)}{line}"
                        )
                    else:
                        cell = (position, line)
                        actual_coord = f"{_col_letter(line)}{position}"
                        rep_coord = f"{_col_letter(line)}{majority_position}"
                        run_desc = (
                            f"column {_col_letter(line)} range {_col_letter(line)}{run_start}:"
                            f"{_col_letter(line)}{run_end}"
                        )
                    outliers.setdefault(
                        cell,
                        (run_desc, rep_coord, raw_indexed[majority_position], actual_coord),
                    )

    scan(by_row, by_row_raw, "row")
    scan(by_col, by_col_raw, "column")

    findings: list[Finding] = []
    for (row, column), (run_desc, rep_coord, rep_formula, actual_coord) in sorted(outliers.items()):
        raw = formulas_raw[(row, column)]
        findings.append(
            Finding(
                severity="error",
                code="inconsistent_formula",
                sheet=ws_title,
                cell=actual_coord,
                message=(
                    f"Formula {raw!r} differs from the majority pattern in {run_desc} "
                    f"(e.g. {rep_coord} has {rep_formula!r}); copy the formula across instead of retyping it"
                ),
            )
        )
    return findings


def _col_letter(column: int) -> str:
    from openpyxl.utils import get_column_letter

    return get_column_letter(column)


# ---------------------------------------------------------------------------
# Sheet audit
# ---------------------------------------------------------------------------


def _audit_sheet(ws, value_ws, skip_names: set[str]) -> tuple[list[Finding], int, int, int]:
    """Audit one worksheet. Returns (findings, formula_count, missing_cached_count)."""
    findings: list[Finding] = []
    formulas: dict[tuple[int, int], str] = {}
    missing_cached = 0

    for row, column, cell in _iter_cells(ws):
        coord = cell.coordinate
        formula = _formula_text(cell)
        if formula is not None:
            formulas[(row, column)] = formula
            cooked = _strip_string_literals(formula)
            if "#REF!" in cooked.upper():
                findings.append(
                    Finding(
                        "error",
                        "broken_reference",
                        f"Formula contains a broken #REF! reference: {formula}",
                        ws.title,
                        coord,
                    )
                )
            else:
                other_error = _OTHER_ERROR_LITERAL.search(cooked)
                if other_error:
                    findings.append(
                        Finding(
                            "warning",
                            "error_literal_in_formula",
                            f"Formula embeds error literal {other_error.group(0)}: {formula}",
                            ws.title,
                            coord,
                        )
                    )

            if _EXTERNAL_LINK.search(cooked):
                findings.append(
                    Finding(
                        "warning",
                        "external_link_formula",
                        f"Formula references an external workbook: {formula}",
                        ws.title,
                        coord,
                    )
                )

            cached = None
            if value_ws is not None:
                value_cell = (
                    value_ws._cells.get((row, column))
                    if hasattr(value_ws, "_cells")
                    else value_ws.cell(row=row, column=column)
                )
                cached = value_cell.value if value_cell is not None else None
                if isinstance(cached, str) and cached.strip().upper() in EXCEL_ERRORS:
                    findings.append(
                        Finding(
                            "error",
                            "cached_error",
                            f"Formula evaluates to error {cached.strip()!r}: {formula}",
                            ws.title,
                            coord,
                        )
                    )
            if cached is None:
                missing_cached += 1
        else:
            value = cell.value
            if cell.data_type == "e" or (
                isinstance(value, str) and value.strip().upper() in EXCEL_ERRORS and cell.data_type != "s"
            ):
                findings.append(
                    Finding(
                        "error",
                        "error_value",
                        f"Cell contains Excel error value {str(value)!r}",
                        ws.title,
                        coord,
                    )
                )

    findings.extend(_inconsistent_formula_findings(ws.title, formulas, skip_names))
    return findings, len(formulas), missing_cached


# ---------------------------------------------------------------------------
# Defined names / external links
# ---------------------------------------------------------------------------


def _defined_name_findings(wb) -> list[Finding]:
    findings: list[Finding] = []

    def inspect(name: str, dn, sheet: str | None) -> None:
        text = getattr(dn, "attr_text", None)
        if text is None:
            text = getattr(dn, "value", None)
        if text is None:
            return
        text = str(text)
        cooked = _strip_string_literals(text)
        if "#REF!" in cooked.upper():
            findings.append(
                Finding(
                    "error",
                    "defined_name_broken",
                    f"Defined name '{name}' contains a broken #REF! reference: {text}",
                    sheet,
                    None,
                )
            )
        elif _EXTERNAL_LINK.search(cooked):
            findings.append(
                Finding(
                    "warning",
                    "defined_name_external_link",
                    f"Defined name '{name}' references an external workbook: {text}",
                    sheet,
                    None,
                )
            )

    try:
        for name, dn in wb.defined_names.items():
            inspect(name, dn, None)
    except Exception:
        pass
    for ws in wb.worksheets:
        try:
            for name, dn in ws.defined_names.items():
                inspect(name, dn, ws.title)
        except Exception:
            continue
    return findings


def _external_link_findings(wb) -> list[Finding]:
    findings: list[Finding] = []
    links = getattr(wb, "_external_links", None) or []
    for index, link in enumerate(links, 1):
        target = getattr(link, "Target", None) or getattr(link, "target", None) or str(link)
        findings.append(
            Finding(
                "warning",
                "external_link_part",
                f"Workbook contains external link part {index}: {target}",
                None,
                None,
            )
        )
    return findings


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------


def audit_workbook(path: Path | str, *, ignore: list[str] | set[str] | None = None) -> WorkbookReport:
    """Audit an Excel workbook and return a structured report."""
    path = Path(path)
    if not path.is_file():
        raise AuditError(f"File not found: {path}")
    suffix = path.suffix.lower()
    if suffix not in SUPPORTED_SUFFIXES:
        raise AuditError(
            f"Unsupported file type '{suffix or '(none)'}'; expected one of: "
            + ", ".join(sorted(SUPPORTED_SUFFIXES))
        )

    keep_vba = suffix in {".xlsm", ".xltm"}
    try:
        wb_formula = load_workbook(path, data_only=False, keep_vba=keep_vba)
        wb_values = load_workbook(path, data_only=True, keep_vba=keep_vba)
    except (InvalidFileException, OSError, KeyError, ValueError) as exc:
        raise AuditError(f"Cannot open workbook '{path}': {exc}") from exc
    except Exception as exc:  # zipfile errors, XML errors, ...
        raise AuditError(f"Cannot open workbook '{path}': {exc}") from exc

    report = WorkbookReport(file=str(path))
    skip_names = _workbook_defined_name_set(wb_formula)

    total_formulas = 0
    total_missing_cached = 0
    for ws in wb_formula.worksheets:
        value_ws = wb_values[ws.title] if ws.title in wb_values.sheetnames else None
        sheet_findings, formula_count, missing_cached = _audit_sheet(ws, value_ws, skip_names)
        total_formulas += formula_count
        total_missing_cached += missing_cached
        report.findings.extend(sheet_findings)
        report.sheets.append(
            {
                "name": ws.title,
                "state": ws.sheet_state,
                "max_row": ws.max_row or 0,
                "max_column": ws.max_column or 0,
                "formulas": formula_count,
                "errors": sum(1 for f in sheet_findings if f.severity == "error"),
                "warnings": sum(1 for f in sheet_findings if f.severity == "warning"),
            }
        )
        if ws.sheet_state != "visible":
            report.findings.append(
                Finding(
                    "info",
                    "hidden_sheet",
                    f"Sheet '{ws.title}' is {ws.sheet_state}",
                    ws.title,
                    None,
                )
            )

    report.findings.extend(_defined_name_findings(wb_formula))
    report.findings.extend(_external_link_findings(wb_formula))
    if total_missing_cached:
        report.findings.append(
            Finding(
                "info",
                "missing_cached_values",
                f"{total_missing_cached} formula cell(s) have no cached result; "
                "run recalc.py before relying on cached values",
                None,
                None,
            )
        )

    ignored = {str(code).strip() for code in (ignore or []) if str(code).strip()}
    if ignored:
        report.ignored_codes = sorted(ignored)
        report.findings = [f for f in report.findings if f.code not in ignored]

    report.findings.sort(key=lambda f: _SEVERITY_ORDER.get(f.severity, 9))

    report.stats = {
        "sheets": len(report.sheets),
        "hidden_sheets": sum(1 for s in report.sheets if s["state"] != "visible"),
        "formulas": total_formulas,
        "formulas_without_cached_value": total_missing_cached,
        "external_link_parts": len(getattr(wb_formula, "_external_links", None) or []),
    }
    return report


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def format_human(report: WorkbookReport) -> str:
    stats = report.stats
    lines = [
        f"Workbook audit: {report.file}",
        (
            f"Sheets: {stats.get('sheets', 0)} ({stats.get('hidden_sheets', 0)} hidden) | "
            f"Formulas: {stats.get('formulas', 0)} | "
            f"External link parts: {stats.get('external_link_parts', 0)}"
        ),
        "",
    ]
    if not report.findings:
        lines.append("No findings.")
    for finding in report.findings:
        location = ""
        if finding.sheet:
            location = f"{finding.sheet}!{finding.cell}" if finding.cell else finding.sheet
            location = f" {location}"
        lines.append(f"{finding.severity.upper():7} [{finding.code}]{location}: {finding.message}")
    if report.ignored_codes:
        lines.append("")
        lines.append("Ignored codes: " + ", ".join(report.ignored_codes))
    lines.append("")
    lines.append(
        f"Summary: {len(report.errors)} error(s), {len(report.warnings)} warning(s), "
        f"{len(report.infos)} info(s) - " + ("PASS" if report.ok else "FAIL")
    )
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Static QA audit for an Excel workbook: error values, broken #REF! formulas, "
            "external links, broken defined names, and inconsistent neighboring formulas."
        )
    )
    parser.add_argument("workbook", type=Path, help="Input .xlsx / .xlsm workbook")
    parser.add_argument("--json", action="store_true", help="Print a machine-readable JSON report")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Treat warnings as failures (non-zero exit code)",
    )
    parser.add_argument(
        "--ignore",
        action="append",
        default=[],
        metavar="CODE",
        help="Ignore a finding code (repeatable), e.g. --ignore missing_cached_values",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        report = audit_workbook(args.workbook, ignore=args.ignore)
    except (AuditError, OSError, ValueError) as exc:
        if args.json:
            print(json.dumps({"error": str(exc)}, ensure_ascii=False))
        else:
            print(f"Error: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(report.to_dict(), indent=2, ensure_ascii=False))
    else:
        print(format_human(report))

    failed = not report.ok or (args.strict and bool(report.warnings))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
