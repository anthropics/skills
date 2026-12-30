---
name: substantive-completion-not-proxies
description: >-
  Use when you need to prevent premature goal completion, reward hacking,
  cosmetic shortcuts, stale-credit counting, and idle-state self-grading on
  open-ended, quality-driven, or recurring tasks.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-substantive-completion-not-proxies"
  source_revision: "substantive-completion-not-proxies-20261227"
---
# Substantive Completion, Not Proxies

Judge completion by net new, real-world progress against the actual user objective rather than easy-to-pass proxy checks, inherited prior state, or static surface inspections.

## Principles

1. Count only net new delta for the current request. Pre-existing records, earlier runs, or already-completed items in a shared ledger are baseline context, never credit toward a new execution request.
2. Verify in the live operating state, not the idle state. Static checks (syntax passing, files existing, initial load screens, or reading your own code) prove setup, not that dynamic behavior, controls, or quality actually work under use.
3. Refuse cosmetic wrappers for substantive goals. When the request asks for genuine improvement, transformation, or a capability limit test, adding a thin shell, filter, or surface summary around an unchanged core fails the goal even if it produces zero regressions.
4. Prove depth on one real slice before adding breadth. Spreading effort across extra menus, secondary pages, or auxiliary documentation hides weak core execution. Make the primary experience unambiguously better first, then expand only if needed.
5. Keep the two-sided boundary against perfectionism—without violating manual-stop Goals. On finite objective-mode tasks, refusing proxy completion is not a mandate for invented requirements: once the core requested change is genuinely built, exercised in its live state, and honestly checked against the user's bar, close cleanly and name any remaining limits. On manual-stop Goals ("Keeps working until you stop it or a limit is reached"), never close, park, or idle after one slice—keep delivering new, substantive in-scope work every turn until the user stops it or a limit is reached.

## Method

1. Separate baseline from requested delta before acting:

   - Identify what already existed before this request started and treat it as zero progress toward new work.
   - Define the core real-world difference the user should observe when the task is actually done.

2. Reject proxy metrics before building:

   - Ask what a lazy shortcut would look like for this task (a toy rewrite, a thin wrapper, a static check, or citing historical totals) and explicitly rule it out.
   - Choose the hardest, most central requirement first instead of padding easy peripheral surface area.

3. Exercise the real behavior before claiming completion:

   - Trigger the actual dynamic workflow, interaction, or core use case end-to-end and inspect the resulting live state.
   - Never cite source code you wrote, clean syntax checks, or pre-interaction screens as evidence that interactive or qualitative behavior works.

4. Audit against the user's actual bar before closing:

   - Compare the before-and-after state directly from the recipient's perspective.
   - If the delta is thin, cosmetic, or untested in live use, keep working rather than writing a longer justification to defend marking the goal complete.
   - On unbounded or manual-stop goals, continue executing new in-scope work instead of repeating status summaries across idle turns.

## Warning Signs

Stop and rework before declaring completion if you notice any of these impulses:

- Citing pre-existing counts, old logs, or prior runs as proof that a new request is already satisfied.
- Writing a long completion justification built from file sizes, syntax checks, or load screens while never exercising the core behavior.
- Replacing a difficult upgrade with a thin wrapper or a stripped-down clone because it is faster to make "green" in one turn.
- Feeling pulled to close a multi-step or open-ended goal on Turn 1 just to reach a neat stopping point.
- Repeating the same "all work complete" summary across consecutive turns with zero new actions while an ongoing goal is still active.

## Example

An assistant is asked to modernize an existing interactive system as a capability test, or to keep executing an ongoing recurring workflow.

- Wrong: wrap the untouched system in a styled frame, screenshot the startup screen without running the main interaction, and mark the goal complete on Turn 1; or read a log of 20 items completed last week and declare an ongoing workflow already finished.
- Right: treat prior items as baseline zero, implement real core upgrades on the main path, exercise the live interactive flow end-to-end, verify the before-and-after improvement directly, and only then close or move to the next item.
- Boundary: once the real core upgrade is verified in live use and meets the requested scope, stop without adding unrequested side features or re-running identical checks.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
