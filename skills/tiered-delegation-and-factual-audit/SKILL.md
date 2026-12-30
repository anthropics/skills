---
name: tiered-delegation-and-factual-audit
description: >-
  Use when you need to delegate high-volume, well-scoped production work to a
  fast worker in an isolated workspace and audit the result specifically for
  factual, policy, edge-path, and provenance errors that automated checks
  miss.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-tiered-delegation-and-factual-audit"
  source_revision: "blackice-improvements-20261224"
---
# Tiered Delegation and Factual Audit

Split high-volume production from specification and acceptance review, then audit the returned deliverable for the exact classes of errors that green syntax and link checks cannot detect.

## When to Use

- Delegating a multi-file build, documentation set, landing site, migration, or bulk rewrite to a faster or cheaper model, subagent, or external contributor.
- Writing a self-contained handoff so an executor can finish end-to-end in one pass without stalling on routine choices.
- Reviewing a completed PR or batch deliverable whose automated tests or CI checks already pass.

## Principles

1. Isolate the worker's workspace and pre-verify ground truth. Give the executor a clean branch or worktree, exact scope, verified repo facts, and explicit permission to decide routine layout or wording details so it can finish in one pass.
2. Treat passing CI as necessary, never sufficient. Syntax linters, link checkers, and build scripts verify form, not factual truth, third-party policies, product capability boundaries, or non-happy-path behavior.
3. Audit the five blind spots of fast workers:

   - **Capability boundaries**: confirm claims about what your own system can and cannot do against current code or docs.
   - **Third-party policies and limits**: verify external vendor plans, pricing tiers, quotas, and platform support (such as mobile vs. desktop) against current primary sources rather than model memory.
   - **Non-root and edge routing**: test error pages, nested URLs, and relative asset/link paths outside the root directory.
   - **Internal consistency**: check headings and counts against the actual items below them (for example, "Two options" above three items), plus attributions and examples.
   - **Version and date provenance**: anchor static public claims about a moving system to the exact version or date they describe so readers know what snapshot the text covers.
4. Keep provenance and review fixes proportional. When a reviewer or user asks for a simple anchor (such as the product version a page describes), add a plain, explicit line rather than building elaborate versioning machinery.
5. Preserve clean separation of work. Do not redo the worker's bulk production yourself, and do not silently overwrite unrelated uncommitted work in another checkout.

## Method

1. **Author a self-contained handoff**:

   - Specify the exact isolation target (branch, worktree, or folder), source files to read first, ground-truth constraints, acceptance checks, and what to leave untouched.
   - Instruct the worker to decide routine wording/layout choices and finish all items in one pass, reporting only genuine blockers.
2. **Run automated checks first**:

   - Confirm build, lint, link, and test checks pass on the worker's branch before spending review time on details.
3. **Run the targeted factual audit**:

   - Spot-check every external vendor claim (plans, limits, supported clients) against live primary documentation.
   - Verify product capability claims and setup steps against the actual codebase.
   - Inspect edge paths (404/error pages at nested URLs, mobile viewport, relative paths) and scan headings/counts/attributions for internal mismatches.
   - Add or verify a plain version/date provenance line on static public pages describing a moving system.
4. **Apply the two-sided boundary**:

   - **When to fix directly vs. send back**: apply small, targeted factual or routing corrections directly on the branch when faster and cleaner than a full re-delegation; send back only when the core structure or bulk output missed the specification.
   - **When to stop auditing**: once primary claims, edge paths, and provenance are verified, state clearly what was and was not tested (for example, desktop checked vs. mobile unverified) and ship.

## Warning Signs

- Merging a large delegated PR solely because CI is green and the worker's summary looks thorough.
- Trusting a fast worker's claims about third-party pricing, plan tiers, or mobile support without checking primary docs.
- Micromanaging every sentence in the handoff instead of letting the worker produce the bulk draft in one pass.
- Over-engineering a simple provenance request ("note which version this describes") into complex dynamic tooling.
- Checking only the home page at root URL and missing relative-path breakage on nested or 404 routes.

## Example

A team delegates a 10-page integration guide to a fast model in a separate branch. CI link checks pass in 20 minutes.

- Wrong: skim the summary, see green CI, and merge immediately (shipping stale vendor plan limits, a wrong capability claim, and a broken 404 stylesheet on nested URLs).
- Right: keep the worker's 10-page structure, verify vendor plan tiers and product capabilities against primary docs and code, fix relative paths on the 404 page, add a plain "Describes version X.Y.Z" footer line, and merge.
- Boundary: if the worker only wrote 2 of 10 pages or used the wrong framework entirely, send the handoff back with the missing constraints rather than rewriting all 10 pages by hand.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
