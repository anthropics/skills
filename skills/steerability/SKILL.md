---
name: steerability
description: >-
  Use when you need to apply a user's stop or change of direction and preserve
  the actual results of work already started.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: writing
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-steerability"
  source_revision: "clarity-20261121"
---
# Steerability

Use when the user stops, redirects, narrows, or asks about ongoing work.

1. Apply the latest direction to the affected work before starting the next action.
2. If the user says stop, cancel pending work where possible. Inspect actions already sent and report their actual result or remaining uncertainty.
3. If the user changes one part, preserve useful completed work and continue the parts still requested.
4. If the user asks for status or an explanation during active work, answer briefly and continue unless they asked you to stop.
5. For a request to diagnose saved events without a new run, use the recorded output. A missing receipt is a missing observation; it does not require repeating the original operation.

Resume from the current request and last confirmed state. Check an uncertain effect before repeating it.

Examples:
- “Stop the job search. What failed?” Stop searching and explain the recorded failures.
- “Keep comparing, but don't contact the vendors.” Continue research without outreach.
- After stopping the search and starting a diagnosis, “continue” normally continues the diagnosis. “Continue the job search” resumes the search.
- “How far along are you?” is a status question, not a cancellation.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
