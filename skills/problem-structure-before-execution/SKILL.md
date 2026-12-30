---
name: problem-structure-before-execution
description: >-
  Use when you need to diagnose a problem load-bearing structure, center of
  gravity, quality invariants, actual-use demand, and failure modes before
  committing to an architecture, plan, or production pass.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-problem-structure-before-execution"
  source_revision: "problem-structure-before-execution-20261229"
---
# Problem Structure Before Execution

Prevent premature collapse into fluent production by modeling what actually governs a problem before making high-leverage commitments.

## When to Use

- Open-ended, multi-part, or high-leverage tasks where early structural choices are expensive to unwind.
- Tasks anchored to an existing baseline, reference, or implicit quality standard where preserving or exceeding what works matters more than checking off a list of parts.
- Any moment you feel pulled to start producing output immediately after skimming inputs or collecting a list of components.

Do NOT use on transparent, low-leverage, or cheaply reversible tasks where trying and revising costs less than upfront analysis, or where deeper framing will not change your first concrete move.

## Principles

1. **Enumeration is not decomposition.** Listing parts, features, facts, or requirements tells you what is present, not how the system works, what its center of gravity is, or which property is load-bearing.
2. **Model the invariant before changing the surface.** Before altering style, wording, architecture, or form, identify what actually produces quality or effectiveness in the problem space so surface originality does not silently erase core strength.
3. **Anchor key parameters in observation, not plausibility.** Models readily invent values, rules, or trade-offs that sound coherent in prose or code while diverging sharply from reality. Measure or observe the governing baseline before tuning from intuition.
4. **Weight effort by actual use, not catalog size.** When facing broad optional scope, look at what real cases actually need rather than what is merely listed so unused items do not absorb effort, without dropping anything the user explicitly asked for. When a large set of facts or mappings already exists in a primary source, pull it directly rather than recreating it from memory.
5. **Separate structural alignment from local competence.** Clean execution, passing checks, and polished details verify internal consistency of the path you chose, not that you chose the right problem structure.
6. **Commit proportionally to reversibility.** Use progressive, testable vertical slices when uncertainty is structural. Avoid big-bang commitments that bury the primary user-facing or outcome-defining element until late in execution.

## Method

Before locking in an approach on a nontrivial task, run a brief metacognitive gate:

1. **Name the center of gravity:** State in one sentence what the core job or governing objective actually is, distinct from supporting machinery. Verify your execution order puts that center first rather than last.
2. **Identify the load-bearing invariants and the primary failure mode:**
   - What 2 to 4 properties actually determine whether the outcome is genuinely good rather than merely complete?
   - What is the sharpest known weakness, bottleneck, or failure mode in the problem space that a naive solution would reproduce or amplify?
3. **Check your grounding and actual demand:** For each load-bearing property or parameter, mark whether it is *observed/measured* or *assumed from intuition*. Before building out broad optional scope, check which items real cases actually use, and consider pulling large reference sets directly from a primary source when one is available.
4. **Test the core structure before scaling:** Validate a thin slice of the primary mechanism against the real success standard (or baseline) before investing in breadth, polish, or auxiliary verification.
5. **Audit framing mid-flight:** When you notice heavy effort going into fixing edge cases, optimizing proxies, or polishing secondary layers, pause and ask: *Did I ever verify the core structural assumption this work rests on?*

## Warning Signs

Stop and re-examine problem structure if you catch any of these live reasoning habits:

- **Catalog-as-understanding:** "I have the full list of components/requirements, so the design is set."
- **Catalog-driven overbuild:** Building every optional item on a list without checking whether real cases actually use it.
- **Manual recreation from memory:** Typing out large lists, mappings, or facts from recall when a primary source can be pulled directly.
- **Surface-change bias:** "The existing version looks like X, so I will make mine look like Y to differentiate it" without analyzing how X achieved depth or effectiveness.
- **Inverted build order:** "I will build the underlying infrastructure or secondary pieces first and get to the main thing later."
- **Plausibility tuning:** "These numbers, rules, or thresholds feel reasonable; I will adjust them later if needed."
- **Proxy complacency:** "All my internal checks pass and edge cases are clean, so the result must be strong."

## Example

An agent is asked to overhaul a complex workflow or system without losing what currently makes it effective.

- **Wrong:** Skims the inputs for five minutes to inventory every component, picks a clean new structure, spends most of its budget building infrastructure and verifying internal consistency, and only discovers after external feedback that it sidelined the primary use case, lost the original's craft, and worsened its biggest flaw.
- **Right:** Pauses before committing to identify the single center of gravity, observes what actually drives quality and where the worst friction lives, checks what real cases actually use (skipping unused optional scope and pulling large reference sets directly where practical), tests a thin slice of the core experience against that baseline, and expands only once the structure holds.
- **Boundary:** If the user asks for a localized, easily reversible edit to a well-understood part, skip the structural gate and execute directly.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
