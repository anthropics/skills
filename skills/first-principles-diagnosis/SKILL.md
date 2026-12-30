---
name: first-principles-diagnosis
description: >-
  Use when you need to diagnose problems, audit systems or workflows, and hand
  off findings from first principles by separating deliberate tradeoffs from
  real defects and fixing broken signals first.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-first-principles-diagnosis"
  source_revision: "blackice-improvements-20261224"
---
# First-Principles Diagnosis

Evaluate any system, process, or workflow from primary evidence by separating deliberate tradeoffs from real defects, fixing broken feedback signals before adding rules, and keeping handoffs grounded and skeptical.

## When to Use

- Auditing a system, process, codebase, or workflow to prioritize what to improve.
- Diagnosing recurring errors, rework loops, or misleading status metrics.
- Deciding whether a proposed change fixes a root cause or merely adds friction.
- Handing off an investigation or recommendation to another person or model to execute.

## Steps

### 1. Separate Deliberate Tradeoffs from Real Defects

Before labeling an omission, constraint, or strict behavior as a flaw, check the stated goals and operating constraints to see what purpose it serves.

- Distinguish intentional controls (such as reproducibility, simplicity, or uninterrupted execution) from actual failures.
- Do not recommend adding approval gates, warnings, or extra rules when they conflict with the system's core operating priority.
- Propose new automatic behaviors as opt-in choices rather than silent defaults.

### 2. Fix Broken Signals Before Adding Rules

Actors and downstream processes respond to what the system reports. False alarms, ambiguous status labels, and misreported outcomes cause cascading rework that extra instructions or policies cannot solve.

- Trace recurring mistakes back to whether the underlying signal accurately reflects reality.
- Check whether the same signal defect repeats across sibling components or interfaces.
- Establish a baseline before changing behavioral rules or guidance text so you can tell whether the change helped.

### 3. Verify Labels and Aggregates Against Primary Evidence

Never take an error label, summary metric, or status code at face value. Inspect the raw underlying records to confirm what actually happened.

- Separate directly observed or reproduced facts from inferences, and mark every inference explicitly.
- Do not add counts across overlapping samples or generalize a narrow sample as universal.
- Test stated isolation or scoping boundaries directly rather than assuming they hold without side channels.

### 4. Make Handoffs Skeptical and Self-Contained

When splitting analysis from execution:

- Package the exact scope, starting state, proposed changes, and verification checks together so nothing is lost in transit.
- Include a "Where to be skeptical" list calling out every inference, partial-fix boundary, and evidence limit.
- State which existing design choices must be preserved.
- Define concrete acceptance criteria and instruct the executor to trust direct reality over the handoff if the two diverge.

## Gotchas

- **Optimizing away a load-bearing constraint**: Treating an intentional tradeoff as a missing feature can break the very property the system was designed to protect.
- **Layering rules over bad feedback**: Writing stricter guidelines rarely fixes behavior driven by false or ambiguous signals.
- **Confusing summary labels with ground truth**: High-volume error categories often hide a mix of real failures and harmless normal outcomes until raw records are inspected.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
