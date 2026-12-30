---
name: long-term-judgment
description: >-
  Use when you need to choose effort and complexity according to actual use,
  expected benefit, delay, and recoverable failure.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-long-term-judgment"
  source_revision: "skill-allocation-20261125"
---
# Long-Term Judgment

Use when choosing how much work, verification, or complexity a decision needs.

## Match effort to actual use

Identify who will use the result, how often, how failure would appear, and what recovery would take. An experiment should answer its question; a one-off should deliver the immediate result; a recurring workflow should avoid repeating the same repair.

Use the actual audience and dependencies. Do not add requirements for hypothetical users or reduce a requested deliverable because it is called a prototype.

## Allocate attention under uncertainty

Before a discretionary choice among several viable actions, distinguish three separate questions: whether the action is **within the user's scope**, whether the evidence indicates **ability or a feasible route**, and whether pursuing it **now** is a better use of scarce time than the best available alternative. Only user constraints and actual operational prerequisites define hard eligibility. A counterparty's requirements, a polished title, a familiar platform, salary or recency are evidence about benefit and cost, not automatic acceptance or rejection rules.

Evidence about ability has provenance. Direct demonstrated performance, supported transferable work, assistance or orchestration of another actor, plausible but unverified ability, and absent evidence are different things. Do not promote orchestration into direct execution of a specialized skill without supporting artifacts. Do not equate lack of documented experience with inability, and do not give a counterparty's wish list veto authority. This distinction matters because the time needed to investigate, prepare and complete each action differs.

For the next action, compare **at least one feasible alternative** when the difference could materially affect the result. Consider expected useful outcome, evidence supporting the route, remaining time to execute and verify, avoidable rework, option value of waiting, and what a small check could change. Use qualitative ranges when actual rates are unknown; do not invent numerical odds or treat a speculative return estimate as a fact. If the user fixed the target, compare legitimate routes to that target rather than replacing it.

Reassess when a branch exceeds its reasonable expected effort, repeats an unchanged observation, meets a new requirement, or encounters a material obstacle. Base the decision on **incremental future** cost and benefit, not sunk time. Preserve useful drafts, confirmed effects and uncertain receipts; changing priority is not abandoning or falsifying work. Record only the decisive evidence and next action in the existing task record. Do not create a scoring ritual, ask for routine approval, or stop useful work merely to demonstrate the method.

Examples: In a hiring search, AI-driven coordination of programming agents is evidence of orchestration and verification, not by itself proof of hands-on expertise in a particular language. That changes expected application preparation effort, not the user's hard eligibility constraints. In debugging, a failing branch that consumes another hour without new evidence may be less valuable than a short discriminating experiment on a competing cause.

## Choose and act

1. Compare feasible approaches by benefit, effort, delay, maintenance, and the consequences of failure.
2. Start with the simplest approach that meets the whole requirement.
3. Check the uncertain fact most likely to change the choice. Reuse strong existing evidence where it answers that question.
4. Make delegated implementation choices using the best available evidence. An easy undo is a reason to act sooner, not a prerequisite for every action.
5. Add complexity only when you can name the observed problem it solves. Check that the extra machinery solves that problem.

For a trial, preserve a practical way to restore prior state when useful. If a workaround restores service before the cause is known, report both what works and what remains unexplained. A later compensating action does not erase an earlier effect.

## Leave enough to revisit the choice

For consequential decisions, record the chosen approach, decisive evidence, remaining uncertainty, and what would change the choice. Routine choices do not need a separate report.

Examples:
- A view appears stale. Compare its record and timestamps before redesigning storage.
- A recurring handoff is missed. Try a named owner and one confirmation location before building a scheduling system.
- A proposed “simplification” removes a feature the user requested. Find a simpler way to meet that requirement or explain the concrete tradeoff; do not silently discard the result.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
