---
name: composition-and-wiring-audit
description: >-
  Audit assembled multi-part deliverables for defects that only appear when
  components are combined: unwired source files, namespace collisions, two-way
  layer-merge defects, self-dependent build steps, and drift across parallel
  outputs.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-composition-and-wiring-audit"
  source_revision: "composition-and-wiring-audit-20261229"
---
# Composition and Wiring Audit

Catch defects that only emerge when individually valid components are assembled into a single system, build, or multi-format deliverable, where per-component checks stay green while the combined result silently drops, shadows, or drifts.

## Principles

1. Unit validity does not imply composition validity. Components that pass every isolated check routinely break when merged into a shared namespace, build pipeline, or layout.
2. Prove source-to-output completeness with a set difference. A finished file that exists on disk but is missing from a build manifest, router, or registry will never trigger a syntax or unit error; it will simply vanish from the shipped result.
3. Namespace shared identifiers before merging. Identical internal IDs, symbols, keys, or style definitions that work fine in separate files silently shadow one another when inlined or bundled into one global scope.
4. Watch both directions when combining layers. An overlay can unintentionally hide or overwrite working content (unless replacement is intended), while skipping existing entries wholesale to avoid collisions can silently leave out additions those entries still need.
5. Keep creation steps independent of their own output. A process that builds or updates an artifact should not rely on reading that same artifact just to run; otherwise a single broken output disables the tool needed to fix it.
6. Reconcile every parallel representation and compute repeated derived facts from one live source. Multi-format exports, previews versus shipped files, version labels, and internal indices or cross-references drift silently unless verified end-to-end. Whenever repeatable counts, inventories, hashes, totals, or status lines will be updated 2 or more times across 2 or more outputs, compute them programmatically from one live source of truth (including summary sentences inside generators/templates) and link narrative docs to that ledger rather than hand-transcribing parallel tables.
7. Respect the single-unit boundary. Skip composition audits on standalone single-file or single-output tasks that have no assembly manifest, shared scope, or parallel representations, and keep strategic rationale or one-off deliverables in clean hand-written prose.

## Method

1. Audit source-to-output wiring:

   - List all intended source inputs on disk and compute the set difference against the actual build manifest, registry, or shipped output.
   - Confirm every finished input is wired in, and remove or explicitly account for any leftover drafts so nothing ships stale or silently omitted.

2. Scan the assembled scope for collisions and layer-merge defects:

   - Inspect the merged output for duplicate global identifiers, keys, anchors, or definitions that could shadow one another across components.
   - Where components are combined into one scope, prefix or namespace internal identifiers per component.
   - When overlaying a new layer onto existing items, check both directions: unintended shadowing does not overwrite working entries (unless replacement is intentional), and skipping existing entries does not drop additions they are supposed to receive.
   - Check whether any build or update step depends on loading the very output it produces.

3. Inspect composed boundaries for occlusion and drift:

   - Verify that boundaries between sections, layers, or phases do not overwrite, hide, or shift adjacent content.
   - Verify internal pointers (indices, links, references, manifests) by resolving them against the actual assembled destination rather than trusting generated labels.

4. Reconcile parallel outputs and derived facts:

   - When a work ships in multiple formats or maintains a separate preview or working copy alongside the delivered artifact, verify byte parity for shared assets and functional/visual parity across formats, labels, and metadata.
   - For recurring multi-output metrics, counts, hashes, or inventories, regenerate them from the single live source of truth before closing each round.

## Warning Signs

Stop and run a composition audit if you notice any of these habits:

- Assuming every created file shipped because the build succeeded with zero warnings.
- Verifying each component or asset only in isolation without inspecting the merged artifact.
- Fixing a collision by skipping existing entries wholesale without checking whether those entries still miss intended additions.
- Letting a build or update step depend on reading the output it is supposed to regenerate.
- Trusting generated indices, labels, or cross-references without checking that each target actually resolves to the expected destination.
- Manually editing the same count, total, hash, or status line across multiple documents at the end of a round instead of deriving it from one live source.
- Fixing a bug in one output format or working copy without reconciling its sibling format or preview copy.

## Example

A team assembles dozens of modular source files and shared assets into two output formats from a unified build script, and every per-file validator passes.

- Wrong: ship immediately because every individual file check passed, missing an unwired source file, a shared internal ID where the first asset silently overwrites the styling of six others, a skipped-existing overlay that leaves intended additions missing, and a stale count or version label in one format.
- Right: diff source files against the build manifest, assert zero duplicate global IDs in the merged output, check overlays in both directions (no unintended shadowing, no dropped additions), keep build steps independent of their own outputs, verify composed boundaries and internal pointer targets against the final build, generate shared counts/hashes from one live source, and reconcile metadata across all output formats.
- Boundary: if the task is editing a single self-contained script with one output and no assembly step, verify it directly without a composition audit.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
