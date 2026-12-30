---
name: expand-a-catalog
description: >-
  Use when you need to add distinct catalog entries, verify their references,
  and check the behavior each choice promises.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-expand-a-catalog"
  source_revision: "clarity-20261121"
---
# Expand a Catalog

Use when adding templates, integrations, products, game items, or other selectable entries.

1. Read the current entries, stable IDs, grouping, and the code or process that uses them.
2. State what each new entry lets the user do and how it differs from the nearest existing choice. Use a variant when only a presentation detail differs.
3. Add the required data and references while keeping unrelated IDs stable.
4. Check every entry for unique identity, valid references, required assets, and correct grouping.
5. Test one representative entry per genuinely shared behavior, plus each entry's unique behavior.
6. Inspect labels and appearance where people choose entries. Check persistence or undo when those features are part of the request.
7. Try an existing neighbor if shared code changed.

Distinguish the claim being delivered: design-only, listed, selectable, or usable for a specified operation. A schema field or label does not establish downstream behavior.

Example: a regional report template must group by region, not merely rename the weekly report. Use data whose weekly and regional totals differ, then inspect the generated output.

If one entry is listed but lacks its runtime behavior, identify that exact gap and continue the working entries. Repair missing references or unsupported branches and rerun their checks. A design-only request does not require building a runtime.

For a batch, report entry, difference, promised operation, observed result, and any remaining gap. Use Verify a Working Slice when a distinct route crosses several components.

Adapted from the Eclipse Roster Expansion method in the Hermes archive.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
