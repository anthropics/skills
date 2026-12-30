---
name: probe-dont-mentally-simulate
description: >-
  Use when you need to replace long prose mental simulation of deterministic
  mechanics or memory-based guessing with compact, batched read-only checks
  whenever a cheap verification tool or primary document is available.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-probe-dont-mentally-simulate"
  source_revision: "probe-dont-mentally-simulate-20261228"
---
# Probe, Don't Mentally Simulate

Use when a cheap, read-only check, calculation, or lookup is available and deterministic facts are faster and far more reliable to measure than to simulate in prose.

## When to Use

- Whenever a live tool, calculator, interpreter, or primary document is available and you are tracing multi-step rules, computing figures by hand, or speculating about exact details from memory.

Do NOT use for costly, rate-limited, externally visible, or state-mutating actions without upfront thought, or when weighing open-ended strategy and trade-offs.

## Principles

1. Prose is unreliable for deterministic mechanics. Hand-computing multi-step arithmetic, tracing state transitions, or unpacking structured rules in long narrative text wastes effort and introduces silent slips.
2. Memory is not a primary source. Debating from recollection what a document says, what a formula returns, or what an exact field contains almost always costs more than checking the source directly.
3. Batch smart probes; do not thrash. Design one compact read-only check that answers the exact question (and closely related questions together) rather than firing a dozen fragmented micro-probes.
4. Respect probe costs and reserve prose for judgment. Think first before hitting rate-limited, paid, externally visible, or state-mutating endpoints, and use prose reasoning for framing, strategy, hypotheses, and risk trade-offs.

## Method

1. Catch the trigger: you are computing multi-step deterministic values by hand, tracing more than three sequential state steps in prose, or speculating ("I recall / probably / might be") about an exact fact in a cheap, locally accessible source.
2. Stop the prose simulation immediately.
3. Check probe cost: if the check is local/cheap and read-only, design one compact batched probe that prints the exact intermediate values, lines, or calculation needed.
4. Base the next decision on the observed output rather than the prior mental model.

## Warning Signs

- Repeating "wait... actually... no, my earlier count was off" while working through structured steps or figures in prose.
- Tracing a multi-step formula, rule chain, or state machine by hand when you can execute or calculate it directly.
- Guessing an exact clause, number, field name, or layout from memory when the source is directly readable.
- Firing ten tiny sequential probes one by one instead of one clean diagnostic check.

## Example

An analyst is diagnosing why a multi-tier tax or pricing model produces an unexpected total across four nested rules.

- Wrong: Spend ten paragraphs mentally walking through intermediate subtotals in prose (miscounting twice), or fire eight separate micro-queries one line at a time.
- Right: Read the exact cap in the source document and run one 5-line calculation printing every tier's intermediate output at once, pinpointing the exact mismatched rule immediately.
- Boundary: Before querying a rate-limited paid API, contacting an external party, or taking an irreversible action, think through the design and consequences in prose first.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
