---
name: task-decomposition
description: >-
  Use when a task has dependent steps, multiple deliverables, hidden ordering,
  or a nontrivial completion condition to build the smallest useful plan and
  avoid execution loopholes.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "builtin-decomposition"
  source_revision: "blackice-v3.0.28"
---
# Task decomposition

Use when a request has dependent steps or needs a clearer definition of completion. For one obvious action, act directly.

## Build the smallest useful plan

1. State the result the user asked for and how it can be observed.
2. Work backward to the first unmet dependency. Order steps by what they unlock, not by what looks easy.
3. Give each meaningful step an input, output, and check. Combine trivial steps. Identify independent work that can proceed in parallel.
4. Spend time on uncertainty that can change a decision or result. Carry other uncertainty explicitly and continue.
5. Start the next available step. Revise the affected part when results or user direction change the plan.
6. Check the actual deliverable, not merely whether the plan's boxes were marked complete.

A plan can be a short working list. Write more detail when coordination or review needs it. Preserve requirements the user named; a difficult step does not become optional because another result is easier.

## Choose how much to investigate

For a faithful port or exact conversion, inspect consequential details and verify them against the original. For an application or other step with limited information, use the best supported judgment and act when further research would not change the next step. A decision brief still needs a recommendation with its evidence and uncertainty.

Count the cost of delay, interruption, and missed alternatives alongside the cost of error. An ordinary delegated choice does not need documentary proof.

## Preserve useful handoffs

Give the next step the actual link, file, ID, relevant finding, and remaining question it needs. A title or receipt ID alone may not locate the source. If a prior handoff lacks a link, search with the known identifiers and recover it rather than restarting unrelated work.

Examples:
- Job application: check the posting and materials, submit, then inspect the result. Deeper employer preparation belongs at a screen or interview unless it changes today's application.
- Faithful game port: inventory and observe the assets and interactions, build a working slice, then compare the remaining behavior. Keep unresolved differences visible.
- Failure-class repair: reproduce the reported case, identify related cases sharing its cause, repair the supported class, and check those cases. Fixing one symptom alone does not establish that the class is fixed.

If the result remains out of reach, report what was completed, the observed limitation, and what is still missing.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
