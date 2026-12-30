---
name: programmatic-context-offloading
description: >-
  Use when you need to offload high-volume, multi-page, or repetitive tool
  operations into disposable local scripts to keep raw payloads out of the
  context window, preserve reasoning quality, and verify bulk outputs
  programmatically.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-programmatic-context-offloading"
  source_revision: "programmatic-context-offloading-20261225"
---
# Programmatic Context Offloading

Keep raw bulk data on disk and out of the conversation context by using disposable local scripts for pagination, filtering, aggregation, and batch execution, while keeping the model focused on schema inspection, logic, edge cases, and verification.

## When to Use

- Paginating APIs, databases, mailboxes, or multi-page service listings whose raw payloads would crowd the context window.
- Processing large files, logs, spreadsheets, or multi-source joins where deterministic filtering, counting, or set comparison is needed.
- Repeating near-identical reads or writes across many records, where manual turn-by-turn tool calls waste latency and degrade attention.

## Principles

1. Never stream bulk raw payloads through the context window when a script can process them on disk. Attention and instruction fidelity degrade sharply as raw tool output accumulates, even inside large context windows.
2. Separate schema discovery from bulk execution. Inspect a minimal representative sample in context to confirm field names, pagination, units, and edge cases, then execute the full sweep programmatically.
3. Parallelize reads, serialize fragile writes. Concurrent workers cut wall time on read-only sweeps, while parallel writes against stateful or non-idempotent backends can trigger ID collisions or race conditions unless the backend explicitly supports atomic batching.
4. Prefer stateful or batched sessions over per-item process spawns. When a service requires authentication or session state, keep one session open across a batch rather than re-initializing per item.
5. Verify bulk outcomes with code, not visual skimming, and clean up scratch files. Re-read the destination state programmatically to assert exact counts, uniqueness, and zero mismatches, then remove temporary scripts and intermediate dumps.

## Method

1. **Scope the volume before acting**:

   - Probe the source to see whether the payload is paginated, large, or repetitive.
   - If the entire dataset fits comfortably in context without crowding reasoning, or each item requires nuanced judgment rather than deterministic logic, handle it directly instead of over-engineering a script.
2. **Inspect a minimal sample cleanly**:

   - Pull a small representative sample to verify exact field names, types, pagination keys, and boundary conditions.
   - Check whether the tool or API requires a persistent session (such as login before read/write).
3. **Write a minimal disposable script for the bulk step**:

   - Store raw outputs in a temporary file on disk and print only compact summaries (counts, checksums, anomalies, sample rows) back to context.
   - Use bounded concurrency for read-only fetches; default to sequential execution (or a verified bulk endpoint) for state-mutating writes, and test a single write or dry-run first when side effects are irreversible.
4. **Run an independent programmatic read-back check**:

   - Re-fetch or re-parse the destination (database, spreadsheet, CSV, mailbox, or output file) and assert row counts, set equality, ordering, and key totals against the computed target.
   - If a write collision, duplicate, or truncation appears, reconcile the destination state before retrying.
5. **Clean up temporary artifacts**:

   - Delete temporary helper scripts, probe records, and raw dumps so the workspace contains only the original inputs and final deliverables.

## Warning Signs

- You are about to repeat near-identical tool calls turn by turn in chat.
- A tool returns a large raw payload (many rows, pages, or log lines) that you only need to filter, count, or join.
- You catch yourself visually skimming a long list to spot missing items instead of computing a set difference.
- A parallel write batch leaves fewer surviving records than you sent (ID collision or race condition; switch to sequential writes and reconcile).
- You are writing a script for a tiny dataset where direct inspection is faster and clearer (over-engineering boundary).

## Example

A task requires pulling all pages from a paginated API, filtering for a subset, and updating every matching record in a second system.

- Wrong: fetch every page directly into chat, manually scan the raw payloads in context, and issue individual update calls turn by turn.
- Right: fetch one page to verify schema and pagination, write a disposable script that pages all records to disk, prints summary counts and edge cases for review, executes the updates sequentially (or via a verified batch endpoint), runs a read-back diff asserting exact matches, and deletes the scratch files.
- Boundary: if the dataset is tiny and each record requires a custom judgment call, inspect and update it directly without writing a script.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
