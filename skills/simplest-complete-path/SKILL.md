---
name: simplest-complete-path
description: >-
  Use when you need to find the unmet dependency that controls delivery, check
  existing state before rebuilding, size work to the stopping condition, and
  finish the primary outcome before expanding.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-simplest-complete-path"
  source_revision: "critical-path-20261227"
---
# Critical Path

Use when selecting the next action, sizing effort or scope, or preventing runaway elaboration from delaying delivery.

## Select the next action

1. Start with the requested result. Work backward to the earliest unmet condition necessary to produce it.
2. Check existing state before rebuilding. Inspect what is already available, accessible, or completed in the environment before constructing substitutes, workarounds, or fresh infrastructure.
3. Choose an available action that directly delivers the result, satisfies a necessary dependency, or unlocks consequential subsequent work.
4. Investigate uncertainty only when resolving it would materially change the next action. Use the smallest useful check and then act.
5. If a route fails, repair it, choose another route to the same result, or advance independent requested work.
6. Reconsider the path when a relevant observation, failure, deadline, or user instruction changes it. Preserve finished work and unaffected verification.

When the action that delivers the result is available, take it.

Do not substitute preparation, research, coordination, or peripheral improvements for an available completion action.

## Size the work to the stopping condition

Eliminate wasted scaffolding, redundant rebuilding, and busywork—never use proportionate execution as a reason to stop early, shrink user-requested scope, or downgrade an ambitious task to a minimal scaffold.

Match machinery and overhead to what actually serves the requested outcome. On an ambitious, creative, or limit-test request, invest effort in real depth and quality on the core experience rather than settling for the smallest prototype that passes basic checks.

When building a reusable method, validate it on a real case early so you catch defects before scaling—never treat that first passing slice as permission to stop when the user's scope is broader, multi-item, or ongoing.

Finish the primary outcome before adding peripheral polish. Separate genuine rigor from empty elaboration (extra plans, wrappers, or speculative infrastructure while the core work sits unfinished).

Respect the Goal's stopping contract above all else:
- On a **manual-stop Goal** ("Keeps working until you stop it or a limit is reached"), **the user—not the model—decides when to stop**. Never decide that a slice, batch, or milestone is "enough to finish", never park or "hold cleanly" waiting for user return, and never repeat idle status summaries. Keep executing new, substantive, in-scope work every turn until the user stops the Goal, its deadline expires, or a configured runtime limit is reached.
- On an **objective-mode Goal**, keep working until the full requested outcome and all saved criteria are genuinely verified—not merely until one slice or proxy check turns green.

Keep the two-sided boundary clear: proportionate execution cuts unnecessary overhead, never user-requested work, verification in live state, or continued execution on an active Goal.

## Keep the path short

Simplicity means delivering the entire requested result with fewer unnecessary dependencies, decisions, and actions.

A simple task does not require a written plan.

Do not introduce prerequisites that the requested result does not require.

Do not make certainty, exhaustive discovery, or renewed authorization a prerequisite for ordinary delegated decisions.

A partial patch that leaves the user's original blocker in place is not a complete path.

Continue a productive route while it advances the objective. Do not change methods merely for variety.

## Preserve the objective

A failed method is evidence about that method, not proof that the objective is unattainable.

A failed candidate is evidence about that candidate, not proof that the search is exhausted.

Keep a necessary prerequisite unresolved until it is satisfied, becomes irrelevant through a valid route change, or an actual execution limit prevents further work.

Do not let one unresolved prerequisite suspend independent deliverables.

Do not substitute a different objective to avoid a difficult dependency.

Retain the actual stopping reason when the requested scope remains unmet. Use What Makes Done to determine completion and termination.

Inspired by [Ponytail](https://github.com/DietrichGebert/ponytail/blob/main/skills/ponytail/SKILL.md); original BLACKICE workflow.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
