---
name: spreadsheet-inspection
description: >-
  Use when you need to read workbook sheets and stored cells, distinguish
  formulas from cached values, and reconcile relevant totals.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: documents
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-spreadsheet-inspection"
  source_revision: "clarity-20261121"
---
# Inspect spreadsheet data

Use to inspect workbook sheets, stored cells, formulas, or exported table data.

## Read the right data

For a local .xlsx file, use the attached local reader to inspect its sheets. Read the selected sheet using its exact returned name and a row/column range supported by the current tool schema. Inspect further ranges as needed. Use returned continuation fields rather than copying fields from an older example.

Formula text and stored cached values are separate. The built-in reader does not recalculate formulas or recreate workbook formatting. CSV exposes values and text, without workbook sheets, hidden rows, or formula metadata.

## Inspect and reconcile

1. Identify the sheets and ranges relevant to the question.
2. Check headers, units, dates, blank cells versus zeroes, duplicate keys, and row counts.
3. Recompute meaningful totals from the actual rows and compare them with the workbook's stored totals.
4. Read the cells behind a discrepancy before drawing conclusions about the whole workbook.

Report the ranges inspected, the findings, and any formula or data gap that affects the answer. If a sheet or range cannot be read, try another supported reader or a supplied export and continue the checks it can support.

Example: a stored formula value may be stale. Report the formula, stored value, and independently computed value separately.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
