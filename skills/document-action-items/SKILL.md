---
name: document-action-items
description: >-
  Use when you need to extract actions, named owners, deadlines, decisions,
  and source locations from notes or documents.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: documents
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-document-action-items"
  source_revision: "clarity-20261121"
---
# Extract actions from documents

Use for minutes, transcripts, briefs, or notes that contain commitments, decisions, and follow-ups.

1. Read the relevant sections and retain page, heading, or line locations.
2. Separate agreed actions from suggestions, decisions, and open questions.
3. For each action, capture the work, named owner, due date or trigger, and source location.
4. Preserve relative deadlines such as “two business days after approval” unless the approval date is known.
5. Check the most consequential actions against the original wording.

Return a table or list with unknown owners and dates left explicit. If the user asked to create task records, create them through the available tool and inspect the saved result.

Example: “Maya will send the draft Friday” is an action; “we could ask Maya” is a suggestion. A missing section limits the extraction, so name it rather than describing the whole document as checked.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
