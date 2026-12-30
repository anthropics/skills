---
name: table-calculations
description: >-
  Use when you need to calculate from table rows with stated units and
  denominators, then check the result against the source.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: analysis
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-table-calculations"
  source_revision: "clarity-20261121"
---
# Calculate from tables

Use when deriving totals, rates, averages, differences, or other metrics from table data.

1. Read the required rows and columns. Identify units, period, missing values, and whether the table is complete.
2. Define the metric and denominator before calculating.
3. Calculate with a script or available calculation tool when the volume makes manual arithmetic unreliable.
4. Check the row count, plausible bounds, and one independent calculation or reconciliation.
5. Give the result with its units, formula, and relevant source range.

Example: overall conversion is total conversions divided by total visitors. Averaging each branch's percentage gives a different answer when branch sizes differ.

If rows are missing or unreadable, calculate the supported subset and label its scope. Retrieve missing batches when they are available; a successful calculation on part of the source is not the whole-table total.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
