---
name: fail-visibly-no-silent-fallbacks
description: >-
  Use when you need to surface missing inputs, mismatches, and contract
  violations explicitly rather than masking them with silent fallbacks or
  inconsistent heuristic guessing, while allowing explicitly labeled defaults
  and logged outer-boundary skips.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-fail-visibly-no-silent-fallbacks"
  source_revision: "fail-visibly-no-silent-fallbacks-20261228"
---
# Fail Visibly (No Silent Fallbacks)

Use whenever tempted to add a quiet fallback or ad-hoc guess to keep a process moving past a missing, mismatched, or ambiguous input.

## When to Use

- Writing or auditing analysis, data pipelines, reconciliations, integrations, or software where quiet defensive shortcuts can silently corrupt downstream conclusions.

Do NOT use to forbid explicitly labeled defaults when requested, or to abort an entire batch when logging and skipping one bad item is required.

## Principles

1. Silent fallbacks turn local defects into downstream mysteries. Quietly substituting an unrelated entry when a lookup misses hides the real error and corrupts every stage that depends on it.
2. Inconsistent guessing erodes integrity. Guessing how to interpret an ambiguous record on the fly without an authoritative rule can silently overwrite valid data.
3. Labeled defaults are allowed; silent ones are not. When incomplete real-world inputs require a sensible default or best-effort interpretation, apply it only if the substitution is explicitly flagged in the output or diagnostic log.
4. Degrade visibly at the outer boundary, never silently inside core logic. If a larger batch must continue past one corrupt item, skip that item cleanly and record a structured error.

## Method

1. When an expected lookup misses or an input violates its expected structure, check whether the governing authority explicitly defines a fallback.
2. If no authoritative fallback exists:

   - Inside core processing or analysis, emit an explicit error, flag, or "unresolved/unsupported" status; never silently substitute an unrelated item or guess between incompatible interpretations.
   - If the task explicitly calls for best-effort completion on messy inputs, apply a clearly documented default and tag every defaulted item in the output.
   - At the outer batch boundary, catch and log the per-item failure visibly so remaining independent items still complete.

## Warning Signs

- Writing "if not found, just use the first available entry" when an exact match is required.
- Adding an ad-hoc heuristic to guess between two incompatible formats or categories instead of checking the governing rule.
- Catching and swallowing errors without recording them in outputs or diagnostics.
- Mixing defaulted or inferred values with verified values without labeling which is which.

## Example

A financial reconciliation or data pipeline fails to find a referenced ID due to an upstream parsing mistake, and someone considers falling back to the first matching table entry.

- Wrong: Silently substitute the first entry so the report finishes without errors, masking the upstream bug and producing plausible-looking wrong totals.
- Right: Emit an explicit missing-reference diagnostic, let the check fail visibly, and fix the upstream step that dropped the ID.
- Boundary: When processing 500 independent records where one source record is genuinely corrupted (or when a user explicitly asks for best-effort cleanup with flagged defaults), log or label the exception clearly and finish the remaining 499.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
