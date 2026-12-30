---
name: resilient-batch-and-eval-execution
description: >-
  Use when you need to protect long-running, parallel, or external-facing
  multi-item workflows from mixed-version contamination, mid-run crashes, and
  stale resumes via frozen snapshots, disjoint outputs, version-keyed
  append-only checkpoints, and separate aggregation.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-resilient-batch-and-eval-execution"
  source_revision: "resilient-batch-and-eval-execution-20261228"
---
# Resilient Batch and Evaluation Execution

Use whenever running long, concurrent, or fragile multi-item jobs where live edits, late failures, or hung child tasks could corrupt or erase progress.

## When to Use

- Running slow (>30s) or concurrent multi-item sweeps, benchmarks, crawls, evaluations, migrations, or bulk reviews alongside ongoing edits.

Do NOT use for fast synchronous checks that finish in a few seconds before the next edit.

## Principles

1. Never mutate what an active evaluation is reading. Editing files, datasets, or builds in place while a background job reads them causes locks, mixed-version results, and invalid attribution.
2. Freeze inputs and isolate outputs. Run concurrent or slow checks against an immutable snapshot of the version under test, and give every parallel worker a disjoint output location.
3. Persist append-only, version-keyed checkpoints per item. Write and flush each item's structured result immediately, tagged with the exact input/logic version key, so a late crash loses at most one item and resuming never silently mixes results from an older version.
4. Decouple output capture and aggregation from execution. Use file-backed logs and explicit per-item timeouts so hung child tasks cannot stall a whole run, and compute final summary tables in a separate fast pass over the saved checkpoints.

## Method

1. Before launching a slow (>30s) or concurrent multi-item job, freeze or snapshot the exact version under test and record its version identifier (hash or timestamp).
2. Configure each worker with a disjoint output path, file-backed logging, and explicit per-item timeouts.
3. Store outputs incrementally (append-only JSONL with immediate flush, or one file per item) with the version identifier stamped on every record.
4. On resume, skip an item only if a valid completed checkpoint exists **for the exact same version identifier**; catch per-item errors, record them in the checkpoint stream, and continue.
5. Keep any concurrent edits strictly in the working copy, never in the frozen snapshot, and run final aggregation as a separate fast step after workers settle.

## Warning Signs

- Accumulating all results in memory across slow external calls and writing the output file only on the final line.
- Editing files or rebuilding artifacts in a directory that a background job is actively reading.
- Resuming from an old checkpoint file after changing the underlying logic without checking whether old records match the new version.
- Letting a single timed-out item or formatting typo at the end abort and erase an entire 15-minute run.

## Example

An analyst or engineer runs a 15-minute, 4-shard evaluation over 50 external targets while continuing to refine the underlying workflow.

- Wrong: Point all 4 shards at the live working folder, buffer all 50 results in memory until the end, and resume from an unversioned cache after editing the logic, causing locks, lost runs on target 48, and silently mixed old/new results.
- Right: Snapshot the exact version under test, stamp each shard's append-only checkpoint with that version ID, redirect logs to files with per-item timeouts, edit freely in the working copy, and aggregate the final table in a separate 1-second pass.
- Boundary: A fast synchronous script that processes local items in a few seconds before your next edit does not need snapshots or checkpointing.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
