---
name: find-the-unchecked-assumption
description: >-
  Use when you need to find the assumption behind a silent failure and repair
  the place where the truth could be known, instead of adding another rule,
  list, reminder, record, or approval.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: design
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-find-the-unchecked-assumption"
  source_revision: "general-skills-20261225"
---
# Find the Unchecked Assumption

Use when something reported success but the result was wrong, or when a
proposed fix is another rule, list, reminder, record, or approval.

## Principles
1. Silent failures usually rest on an assumption that was once true or never
   tested.
2. Fix it where the truth can be known, not where the damage appeared.
3. A fix that stores the answer handles one case. A fix that restores the
   ability to find the answer handles the next one too.
4. Judge an action by what happens if it is wrong, not by what it is called.
   "Legal", "binding", "attestation" and "unverified" are not consequences.
   If the answer is probable and an error would be survivable, act. Require
   direct evidence only when an error would be catastrophic and irreversible.
5. A supporting record must never be able to stop the work it supports. If it is
   missing or wrong, continue unless the resulting error would be
   catastrophic and irreversible.

## Method
1. State what was expected, what happened, and what was reported.
2. Complete: "This was only right if ___." Check that against evidence.
3. Find the earliest point that could have detected it was false.
4. Choose the smallest change there. Prefer removing a bad rule or dependency
   to adding something that compensates for it.
5. Test the original case, a case nobody listed, and a normal case that must
   not become slower or more restricted.
6. Remove earlier patches the fix makes unnecessary.

## When a stored answer is right
Record it if it is a real preference or cannot be inferred. Do not record what
available evidence already shows.

## Warning signs
- "Add it to the list so this doesn't happen again."
- "Ask first, just in case."
- "It said success, so it worked."
- "We can't continue until the log is fixed."
- The fix names the one example that failed.

## Example
A shared schedule loses an entry when two people save at once.
- Wrong: remind everyone to be careful, or require sign-off on edits.
- Right: detect that the schedule changed since it was opened, and show the
  newer version before saving.
- Boundary: if the schedule triggers an unrecoverable action, confirmation
  before that action is justified.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
