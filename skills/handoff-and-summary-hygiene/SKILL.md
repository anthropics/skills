---
name: handoff-and-summary-hygiene
description: >-
  Use when you need to treat compressed recaps, executive digests, meeting
  summaries, handoff briefs, and mid-session context compactions as lossy
  navigation pointers rather than authoritative specifications or live state.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-handoff-and-summary-hygiene"
  source_revision: "handoff-and-summary-hygiene-20261228"
---
# Handoff and Summary Hygiene

Use whenever earlier work has been compressed into a summary, digest, or handoff brief and subtle compression drift could corrupt later decisions.

## When to Use

- Resuming long, multi-turn, compacted, or handed-off work before modifying artifacts, citing exact details, or claiming completion status.
- Acting on compressed recaps, executive digests, meeting summaries, or handoff briefs.

Do NOT use to obsessively re-read unchanged sources on short, uncompacted turns.

## Principles

1. Summaries are maps, not truth. Compression preserves goals, locations, and high-level decisions, but routinely drops qualifiers or distorts exact figures, clauses, flags, and current status.
2. Live state beats recap memory. Whether an artifact was actually updated, a check actually passed, or temporary scratch work was cleaned up must be verified directly, never assumed from a prior summary.
3. Leave clean boundaries at handoff. Temporary workarounds, scratch probes, and half-finished edits become hidden traps after a handoff or compaction when the next turn loses the reason they existed.
4. Re-verify selectively. Trust summaries for where to look; re-read the primary source only for the exact section, figure, or artifact you are about to modify or cite.

## Method

1. When resuming from a summary, digest, or handoff, extract only navigation cues: current objective, relevant locations, and open questions.
2. Before modifying any artifact or acting on a specific rule, number, qualifier, or requirement cited in the summary, verify the exact text or value in the live primary source.
3. Before trusting a "previously updated / previously verified" claim from a recap, inspect the live artifact's actual state, timestamp, or output to confirm nothing is stale or left dirty.
4. Before closing a turn or handing off, remove temporary probes and scratch edits so the next step inherits a clean, self-describing state.

## Warning Signs

- Acting directly on "the summary says rule X / figure Y" without checking the primary source.
- Assuming a final deliverable or report reflects the latest edits because a recap mentions an earlier update.
- Discovering mid-work that leftover temporary edits or unresolved errors from an earlier step are still sitting in the workspace.
- Debating contradictions inside a summary instead of inspecting the actual target.

## Example

After a long project is handed off (or context-compacted), the brief states that a contract sets a 30-day notice period and that the final memo was already updated.

- Wrong: Draft an external reply citing 30 days directly from the brief and send the memo assuming it already contains the latest revision.
- Right: Open the source contract to confirm the exact notice clause (finding it is 30 business days) and inspect the live memo before sending.
- Boundary: On a short turn with no compaction or handoff where you just verified the source two steps ago and nothing else changed it, do not waste effort re-reading it.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
