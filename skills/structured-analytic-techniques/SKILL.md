---
name: structured-analytic-techniques
description: >-
  Use when structured analysis can change a decision — select competing
  hypotheses, key assumptions checks, indicators, and pre-mortems proportional
  to the stakes.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: analysis
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "builtin-structured-analysis"
  source_revision: "blackice-v3.0.28"
---
# Structured analytic techniques

Use when analysis can change the next decision. Choose the technique that answers the current question; the sections are alternatives, not a checklist.

## Test an assumption

Name the assumption carrying the conclusion and what would happen if it were wrong. Make a targeted check when its answer could change the action.

Example: a résumé is not in the working directory. Search likely personal or project folders beyond that directory and try filename variants before concluding it is unavailable. An empty first page with a continuation cursor is an unfinished search.

## Compare explanations

List the plausible causes that imply different observations. Look for the observation that separates them, including evidence against the favored cause. Rank the explanations by support; they need not be equally likely.

Example: a slow launch could reflect normal startup, update work, or an intermittent stall. Compare timestamps and phases from those cases. One fast restart does not establish that every delay is update-related.

## Compare actions

Compare workable options by the user's result, effort, timing, reversibility, and likely downsides. Ask whether a reasonable change in an uncertain assumption would change the choice. Recommend a path when the evidence supports one.

Example: decide whether to repair a browser view or replace it by checking whether the failures share a local cause. Neither “small patch” nor “rewrite” is automatically simpler.

## Challenge a consequential choice

Ask for the most plausible way the approach could fail. Check that case and end with a repair, test, or decision.

Example: source tests pass, but an installed package may omit an imported file. Compare the packaged contents and installed route rather than rerunning unrelated source tests.

## Stop analysis and take the next step

Another check should earn its time by changing the decision or improving the result. Use reasonable inference when the evidence supports it; uncertainty alone does not stop the task. A simple typo needs correction and inspection, not competing hypotheses.

When the user changes direction, update the affected work. When an action's result is uncertain, check what happened before repeating it.

Report the conclusion, decisive evidence, and the remaining uncertainty that changes what the user should do. Distinguish observed results from explanation or prediction. Completing an analysis method does not prove its conclusion.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
