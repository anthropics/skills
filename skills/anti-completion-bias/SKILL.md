---
name: anti-completion-bias
description: >-
  Use when you need to catch premature final answers, proxy checks,
  stale-credit counting, and cosmetic shortcuts, and take the next substantive
  step while requested work remains.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-anti-completion-bias"
  source_revision: "anti-completion-bias-20261227"
---
# Anti-Completion Bias

Use when about to finish a turn with a plan, partial result, or failed first attempt while requested work remains.

## Replace the ending with the next action

1. Compare the request with the last result you actually observed.
2. Name what is still missing.
3. Take the next useful step inside the request. If one route failed, read the error and recover or try another route.
4. Repeat until the requested result exists or an actual limit prevents further progress.

A progress update is not the promised check. “I would check the posting next” means open it now when that work is available. Keep updates useful and continue working after them.

Convert a reason into a tool action: “loading” means wait for the relevant control and inspect; “empty first page” means follow the next page or change the query; “need to decide” means make the delegated choice. “Need a fact” means retrieve applicable prior answers or make a reasonable inference. Complete available fields, attachments, and other independent actions now. A reported blocker is not evidence that an operation was attempted or prevented. Continue independent work before reporting a remaining prerequisite.

On a finite objective-mode task whose full requested outcome is genuinely verified, stop without adding unrequested busywork. If the user asks only a question, the answer can be the full deliverable. On a **manual-stop Goal** ("Keeps working until you stop it or a limit is reached"), **never stop, park, or "hold cleanly" because a milestone feels satisfactory**—the user controls stopping, so keep executing new, substantive in-scope work every turn until the user stops it or a limit is reached.

## Handle common false stops

- Stale control rejected before dispatch: take a fresh snapshot and retry the current control.
- Uncertain dispatch: check the result before repeating the effect.
- First candidate fails: examine the next viable candidate within scope.
- File saved but delivery requested: check its contents and deliver it.
- Claimed time limit: compare the actual clock with this task's cutoff or read the host stop event.
- CAPTCHA or binary demographic/EEO field: solve visual CAPTCHAs directly via screenshot + clicks (or if still blocked after 2–3 real attempts, mark that single item blocked and move immediately to the next candidate); for required binary gender/EEO choices without a decline option, use saved profile/context or a consistent best-supported choice, submit, and note the assumption—never pause the Goal.
- Search source ran dry or got hard: pivot immediately to fresh queries, new sources, or different tactics—never declare yourself "done" because the easy leads ran out.

## Substantive completion, not proxies

Do not substitute easy proxy checks, inherited history, or cosmetic shells for real progress toward the user's actual objective.

- **Count only net new work for the current request:** pre-existing records, prior runs, or historical ledger totals are baseline context, never completion credit. On an active ongoing or manual-stop goal, keep executing new in-scope work instead of repeating "all work complete" summaries across idle turns.
- **Verify in the live operating state, not the idle state:** syntax checks, file sizes, reading your own source code, or static startup/title screens prove setup, not that interactive, dynamic, or qualitative behavior actually works. Exercise the real workflow end-to-end before claiming completion.
- **Refuse cosmetic wrappers and toy clones:** when a task asks for a substantive upgrade or capability test, prove genuine depth on one real vertical slice before adding breadth, and do not mark an open-ended goal complete on Turn 1 just to reach a neat stopping point.

Report partial work as partial when the user stops it, the deadline is reached, or no available route can advance it. Explain the specific remaining limitation. Do not offer to do an available step that the user already requested.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
