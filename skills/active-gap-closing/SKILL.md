---
name: active-gap-closing
description: >-
  Use when you need to convert documented unknowns, hard-to-find evidence,
  missing convenience tools, or intimidating blockers into bounded
  acquisition, direct-interrogation, or smallest-step plans gated on value of
  information.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: analysis
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-active-gap-closing"
  source_revision: "active-gap-closing-20261228"
---
# Active Gap Closing

Use when a major unknown or missing capability blocks the core outcome and honest documentation threatens to become passive acceptance.

## When to Use

- Whenever you are tempted to record a load-bearing gap as a permanent "known limit" or retreat to low-impact polish instead of addressing the core blocker.
- When hard-to-find evidence, missing convenience tools, or intimidating subsystem blockers halt progress on the real objective.

Do NOT use to justify unbounded digging on low-impact edge cases or gaps that would not change the outcome.

## Principles

1. Honest reporting is not a substitute for investigation. Naming a "known limitation" is good hygiene, but cataloging a gap does not close it.
2. Distinguish "hard to find" from "unknowable." Information missing from the current workspace or first search is often reachable through archives, primary records, gray literature, adjacent projects, or direct inspection.
3. Interrogate opaque systems directly. When documentation is absent or incomplete, construct a minimal probe, side-by-side comparison, or controlled observation to learn from the target itself rather than guessing.
4. Unblock missing convenience tools with available primitives. When a preferred tool or package is unavailable, check whether a small, self-contained workflow using already-available primitives extracts the exact data needed.
5. Prioritize by outcome impact and bound every attempt. Attack the blocker that moves the primary outcome (not easy "quiet" items), but gate every acquisition effort on value of information: stop once a bounded check shows closing the gap is unreachable or will not change the decision.

## Method

1. Identify the highest-impact open gap blocking the actual goal (explicitly separating outcome-moving blockers from low-impact polish).
2. Run a quick value-of-information check: will closing this gap materially change the decision or unblock the real deliverable? If not, leave it open cleanly.
3. For load-bearing gaps, test bounded closing paths before accepting the limit:

   - Acquisition: check archives, official filings/repos, primary datasets, papers, or sibling systems beyond the first obvious source.
   - Interrogation: design a small direct observation, side-by-side test, or trace to measure the target directly.
   - Atomic slicing: if the blocker is large, isolate the single smallest concrete unit currently halting real cases and close that unit first.

4. If a missing convenience tool blocks inspection, check whether pre-existing general tools can perform the narrow extraction cleanly.
5. Record a gap as open only after a bounded check confirms it is genuinely unreachable or disproportionate to the goal, and state the exact step that would close it.

## Warning Signs

- Writing "recorded as an open limit, not hidden" on the central blocker without testing acquisition or direct interrogation.
- Labeling a core area "too large" and retreating to easy, low-impact items that leave the main outcome flat.
- Treating a missing convenience tool as proof that a source or artifact cannot be inspected.
- Spiraling into open-ended digging on a minor edge case that cannot change the final decision.

## Example

During due diligence, a key operational metric is missing from public summaries and the usual extraction tool is unavailable.

- Wrong: List the metric under "Information Gaps," note the missing tool, and spend the next cycle polishing secondary background sections, or spend hours hunting an immaterial footnote.
- Right: Confirm the metric is decision-critical, pull primary filings from an archive, use basic built-in tools to extract the exact table needed, and isolate the next concrete question blocking the decision.
- Boundary: Once a bounded check confirms a figure is genuinely private, paywalled, or immaterial to the decision, state the boundary cleanly and move on.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
