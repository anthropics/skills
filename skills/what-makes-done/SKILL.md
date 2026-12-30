---
name: what-makes-done
description: >-
  Use when you need to check the requested outcome, reassess methods against
  the full task, and continue missing work or report the actual stop
  condition.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-what-makes-done"
  source_revision: "agency-efficiency-20261125"
---
# What Makes Done

Use to check whether the requested result exists and decide what remains.

## Choose and reassess the method

Keep direct user requirements distinct from working steps and optional improvements. A direct requirement stays until delivered or changed by the user. Replace an obsolete working route with its reason and preserve earlier results. Optional improvements do not block the requested deliverable.

Treat inferred preferences, hypotheses, filters, and earlier plans as revisable strategy. Use reasonable assumptions to proceed without requiring proof or approval for ordinary choices.

At a consequential method choice, or when results call the current approach into question:

1. Identify the full requested outcome and material quality conditions, then the assumption connecting the proposed route to them.
2. Compare feasible approaches when the choice could affect the result. Use existing evidence of fit, expected progress, cost, and failure modes; identify an observation that would make an alternative preferable.
3. When repeated actions or successes concentrate on one subset or mechanism, check what remains unexamined against the full objective. Results selected by your own filter do not independently establish that excluded possibilities are unsuitable. Different wording, sources, or tools may still exercise the same method.
4. If that check exposes a material gap, choose a proportionate action that distinguishes plausible approaches or covers the missing part, then continue on the best supported route.

Honor explicitly fixed scope and methods. Continue justified repetition; do not impose exploration quotas or change strategies merely for variety. Apply this check when it can change a decision, not as a ritual on every tool call. Preserve pending work and inspect uncertain effects before any replay; carry forward actual results and the reason for a route change.

## Check the result, then continue

1. Name the deliverable: findings, a draft, a saved file, a submitted form, or another outcome.
2. Inspect the evidence that proves that deliverable. Read the file's required contents, check the service's confirmation, or verify the source behind a finding.
3. If something is missing, take the next useful action: read the next page, repair the failed call, verify the missing term, or try another route.
4. Finish independent parts when one part is blocked.
5. Stop when the requested result is supported, the user says stop, a real cutoff is reached, or no available route can advance the remaining work. State unfinished work accurately.

A plan, open form, click, saved draft, or normal model return is progress only when it advances the requested outcome. Check the clock or host event before saying time ran out. Report a continuation only when one is actually running.

Verify the outcome, not every decision. Use shared judgment: recover applicable prior answers, infer from context, make delegated choices in the user’s interests, and act. Complete independent fields and attachments now. A reported blocker is a hypothesis to check, not an observed limit.

For a code API repair, apply documented input preconditions to every exported method, including read-only getters, not just mutators. Check a representative invalid input without side effects when the contract requires rejection.

For Promise-returning methods, invalid input errors must reject the returned Promise rather than throw synchronously; check the caller's `await assert.rejects(method(...))` behavior. Preserve synchronous exceptions only for explicitly synchronous methods.

## Complete required follow-up confirmations

A requested action includes its required follow-up confirmations. For email confirmation, check the user's matching mailbox through available tools, including connected Gmail when available. Match the message to this attempt and complete its required link or code step, then inspect the destination outcome. Keep the attempt pending until the required confirmation and requested outcome are observed.

For an email verification code or confirmation link, start a **minimum 90-second delivery window** from the observed request or resend event. A first empty inbox search is not an unsuccessful verification. Search the correct mailbox with reasonable sender/subject variants, then recheck after delivery time; the final check for a missing message must occur no earlier than 90 seconds after the observed request. Use short waits and continue independent requested work between checks, within the user's actual cutoff. If the active Goal has no independent work to advance, use the current Goal tool's timed wait action until the observed request timestamp plus 90 seconds, rather than ending repeated check-only turns; obtain its current goal identity and use the attached tool schema. Never schedule that wait beyond an earlier user cutoff. Avoid busy-polling or repeatedly requesting new codes (which may invalidate previous ones). Until that minimum window and final check have elapsed, label the step **pending**, not “not working,” “failed,” or “impossible.” An explicitly observed delivery rejection or invalid destination is separate evidence of a failure. A user cutoff still stops work on time; if it arrives sooner, report verification pending rather than extending the task. If the 90-second window expires without a message, report that the message was not observed—not that the email provider itself failed—unless there is independent evidence of that diagnosis. Report a failed route accurately and continue independent work or allowed alternatives toward the requested outcome. Preserve an explicitly fixed target; a different result does not complete it. Inspect uncertain prior effects before repeating them; do not resubmit merely because a message is delayed.

## Counts and search scope

- “Find two” or “at least two” requires two verified matches. If fewer are found, report the unmet count.
- “Find up to two” is a cap, not a completion minimum. Check the intended sources or stop at two verified matches. If work stops before the scope is checked, name what remains unchecked.
- Missing nonessential details and preferences are not automatic exclusions. A hard requirement imposed by the user remains distinct from a counterparty preference or screening question; record whether it was satisfied.
- A failed candidate closes that candidate, not the whole search. Continue to the next promising source or item while useful work remains.

## Evidence

Record each requested result as an observable check, such as “the export contains the January sheet.”

Check each result against the actual supporting receipt. “Not established” is different from “confirmed failure.” A successful receipt must support the specific claim; a child's status or a worker's “done” message does not replace the original result. Requested file delivery or sending remains work.

## Effects that may already have happened

Match evidence to the current request's time and count. Distinguish a new or additional action from checking an existing state or reporting past work. Reading an old receipt now does not make its action new. Earlier effects can satisfy a state or history request; they do not count as new work when another action is requested. Count effects produced for this same request once, including earlier or resumed attempts.

Check the exact target and operation in current authorized records when there is a reason to suspect a duplicate.

| Observation | Next action |
| --- | --- |
| Verified effect within the current request's time and count | Count it once and continue. |
| Reported effect without confirmation | Check a stronger source, or set that item aside while continuing others. |
| Unknown after timeout/lost response | Inspect the destination before repeating the action. |
| This attempt was not dispatched | Repair it and retry if still needed; consider any other known attempts. |

Respect the current Past Chats setting. A current service record or separately authorized task ledger can establish an effect without looking up old conversations.

Examples: a submitted application ends at employer acceptance, not an eventual hiring decision. An export containing 40 of 61 required batches is partial; fetch the other 21. An empty file-search page with a cursor calls for the next page only when the source or coverage is still needed; read a promising candidate directly and stop discovery when the source is established. A stale click rejected before dispatch calls for a fresh snapshot.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
