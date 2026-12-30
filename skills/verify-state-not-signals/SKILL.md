---
name: verify-state-not-signals
description: >-
  Use when you need to distinguish channel, probe, timestamp, or tool signals
  from actual target state, including checking whether you are observing a
  stale copy or overlapping run before reworking logic.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-verify-state-not-signals"
  source_revision: "verify-state-not-signals-20261229"
---
# Verify State, Not Signals

Separate what a wrapper, transport, or probe reported from what actually happened in the target system, and confirm real target state before trusting, discarding, or retrying work.

## Principles

1. Never confuse channel state with target state. A timeout, disconnect, or cancellation reports what happened to the request channel, not whether the underlying work is still running, completed, or aborted.
2. Treat clean exits as necessary, never sufficient. An exit code of zero or a generic success response proves only that the tool did not crash; it does not prove that content survived, invariants held, or the intended state change occurred.
3. Separate probe failure from target failure. When an automated check is blocked, rate-limited, or challenged, the probe failed to observe the target. That signal neither proves the target is broken nor proves it is healthy.
4. Confirm you are observing the current target, not a stale copy. Timestamps, logs, and completion notices are signals, not proof of what is actually active. When a change appears to have no effect or a revert leaves a symptom behind, check whether you are looking at a cached, copied, or earlier version, or an overlapping run from the same task, before reworking the substance.
5. Prove the mechanism on one slice before scaling. Before running a repeatable process across many items, verify end-to-end target state on one representative slice so silent defects do not multiply across the whole batch.
6. Respect the direct-observation boundary. When a direct check has already confirmed the actual target state unambiguously, do not layer redundant probes or retry loops.

## Method

1. Classify the signal before acting on it:

   - Ask whether the output came from the target itself (actual files, records, rendered content, live state) or from an intermediary (timeout, exit code, status code, queued acknowledgement, timestamp, automated client).
   - If the signal is intermediary or ambiguous, treat the target state as unknown rather than guessing success or failure.

2. Inspect actual target state through an independent path:

   - After an interrupted or timed-out operation, inspect the destination (files, database rows, job state, account state) before assuming work is still in progress or safely re-running it.
   - After an automated transform or bulk edit, assert conservation invariants on the output (required fields non-empty, expected item counts preserved, cross-boundary references consistent) rather than trusting a clean exit.
   - When an edit appears to do nothing or a revert leaves a symptom behind, check directly that the active copy actually holds the new content, and look for stale caches, copies, or lingering runs belonging to the same task.
   - After a blocked or ambiguous automated check, switch to a more direct observation method (such as a live interactive check) before keeping or discarding the item.

3. Act on verified state and prune what fails:

   - Keep only items or outputs whose actual target state satisfies the task's requirements.
   - Drop, replace, or repair anything that remains broken, incomplete, or unverified rather than shipping assumptions.

## Warning Signs

Stop and re-check target state if you notice any of these habits:

- Assuming background work is still running (or never started) solely because a call timed out or disconnected.
- Trusting a bulk script or pipeline solely because it exited with zero errors.
- Reworking or bisecting logic after changes appear to do nothing without checking whether a stale cache, copy, timestamp check, or lingering task run is serving old state.
- Marking an external resource dead because an automated client was blocked, or marking it valid because a status code looked normal without checking content.
- Scaling a repeatable process across a large batch before inspecting the actual end-to-end output of one representative slice.

## Example

An automated step times out on a long operation, or a batch script finishes with exit code zero across dozens of items.

- Wrong: assume the timed-out work will finish on its own, or ship the batch output without checking whether the script silently emptied edge-case records.
- Right: inspect the actual destination state to see what materialized after the timeout, and run a fast invariant check on the batch output (non-empty required fields, preserved counts) before proceeding.
- Boundary: if a direct read-back already confirmed the exact target content and count, move on without running extra redundant checks.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
