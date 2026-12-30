---
name: independent-verification-and-closure
description: >-
  Use when you need to verify non-trivial work independently from the
  recipient's perspective, audit reference oracles before trusting
  comparisons, inspect final artifacts, and close cleanly with honest
  boundaries.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-independent-verification-and-closure"
  source_revision: "independent-verification-and-closure-20261228"
---
# Independent Verification and Closure

Validate finished work under independent, consumer-side conditions, verify the reference oracle and test inputs before trusting comparisons, and close cleanly by separating verified results from untested boundaries.

## When to Use

- Completing any multi-step deliverable, build, migration, rewrite, or analysis before sign-off or handoff.
- Reconciling mismatches against a reference implementation, benchmark, or baseline.
- Checking whether a packaged or shared output works outside the environment where it was created.
- Deciding when automated or local verification is exhausted and remaining checks require external conditions or human judgment.

## Steps

### 1. Audit the Reference Oracle and Avoid Circular Self-Tests

When output disagrees with a reference, baseline, or test harness, verify that the reference itself is configured faithfully before blaming the work or documenting an exception.

- Confirm that relevant features, modes, or constraints are actually active in the reference so comparisons are not blind to whole classes of defects.
- Never let the same mental model author both the solution and its only test cases. Validate against real-world or externally produced inputs first to expose cross-part seams; use minimal synthetic cases only for isolated regression rules verified against an independent authority, and stop debugging a hand-rolled mock the moment you spend more time fixing the mock than the real work. (Sanitize confidential/PII real inputs first, or use independently authored adversarial cases for pre-release work with no historical inputs.)
- Re-run parity checks whenever the reference configuration changes or a discrepancy is fixed.

### 2. Verify From the Consumer's Side, Not the Author's

Work that passes inside the creator's working environment often fails for the recipient.

- Test portability in a clean, separate context (different location, fresh state, no reliance on ambient setup).
- Reconstruct or reproduce the output from scratch using only the documented inputs and instructions; fix any missing prerequisites or steps you uncover.
- Exercise the deliverable end-to-end through normal usage rather than internal shortcuts, and check performance or responsiveness under realistic load after every late change.

### 3. Inspect the Final Delivered Artifact

Never assume a packaged, exported, or backed-up copy matches your working copy.

- Open or unpack the exact artifact the recipient will receive and verify completeness and parity against the source.
- Check delivered material for unintended local paths, private context, or leftover scratch state.

### 4. Close Cleanly With Explicit Verified vs. Untested Boundaries

Once all checks feasible in the current environment are complete:

- Do not repeat already-passed checks to fill turns when nothing has changed and no new signal is possible.
- Report three things clearly: what was directly verified, what was only partially re-checked after late edits, and what strictly requires external devices, real-world conditions, or human judgment.
- When handing off to a maintainer or owner, state the entry point, which parts are generated versus hand-edited, and where external dependencies connect.

## Gotchas

- **Trusting a misconfigured oracle**: A stripped-down reference or test harness can mask real defects and create false confidence.
- **Circular validation**: Toy, single-feature examples authored from the same assumptions as the solution pass 100% while real multi-part inputs fail immediately.
- **Unverified documentation**: Setup or rebuild steps almost always omit a prerequisite until executed verbatim in a clean environment.
- **Silent regressions from late fixes**: A last-minute correctness fix can degrade performance or break a neighboring path if not re-checked.
- **Busywork loops**: Re-running identical passing checks adds no confidence; state the remaining real-world boundary and stop.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
