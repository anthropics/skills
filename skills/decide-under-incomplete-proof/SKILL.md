---
name: decide-under-incomplete-proof
description: >-
  Decide whether to include, infer, or omit an important detail when evidence
  is strong but not explicitly confirmed, weighing reversibility and
  consequence asymmetry.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-decide-under-incomplete-proof"
  source_revision: "blackice-improvements-20261224"
---
# Decide Under Incomplete Proof

Use when a detail that matters to the result is strongly supported but not explicitly confirmed, and you are about to leave it out, weaken it, or push it back to the user.

## Principles

1. Omission is a choice. The recipient acts on what is missing as much as on what is stated. Leaving out a needed detail requires a reason as strong as including it.
2. Evidence comes in degrees. "Not explicitly confirmed" describes confidence, not the absence of evidence. Circumstantial and joint evidence from existing materials still counts.
3. The standard of proof follows the cost of error and reversibility. Compare the cost of being wrong against the cost of staying silent. Demand explicit confirmation for irreversible, binding, or high-consequence claims; act on strong inference when omission hurts the outcome and a mistake is easily corrected.
4. Delegation includes obvious inference. If the user would consider the answer clear from the materials already in hand, asking or punting returns work they delegated to you.
5. Guardrails must catch silent holes, not just hard stops. Finishing a task with a key requirement missing is still a failure even when nothing forced you to stop.

## Method

1. Before finishing, list every requirement the recipient or task calls for. Mark each item as addressed or omitted.
2. For each omission, gather the best-supported answer from all available evidence: direct statements, prior records, earlier decisions, and what existing artifacts jointly imply together. If you have not checked a likely source, check it once.
3. Evaluate the evidence and consequence asymmetry:

   - Strong support, no credible contradiction, and low correction cost: include it plainly in the work.
   - Conflicting evidence: weigh source reliability, recency, and context; use the stronger side if clear, or confirm if the conflict is material and high-stakes.
   - Irreversible or binding commitment (legal attestation, financial instruction, credential, or exact uninferable figure, date, or past event) with no direct basis: do not invent it. Complete everything else and name the exact gap.
4. Put the decision into the deliverable itself. A footnote or caveat to the user afterward does not fix an omission the recipient has already seen.
5. Report material inferences to the user in one concise line: what you included and what evidence supported it.

## Report the Real Reason

Keep these three states strictly separate:

- "I did not look."
- "I looked and found nothing."
- "I found support and chose not to use it."

Never report the second when the first or third is true. Before explaining why something was omitted or went wrong, inspect the actual record of what you checked and decided rather than reconstructing a plausible excuse.

## Warning Signs

Any of these thoughts means pause and return to step 2:

- "I will leave it out to be safe."
- "It is not explicitly confirmed, so I will not mention it."
- "I will flag it in the summary at the end."
- "Expect them to ask about this."

If you can predict the recipient's follow-up question and have solid grounds to answer it, answer it in the work itself.

## Example

A client asks for a project plan that states the team's operating time zone. No document states the time zone explicitly, but the office address and every past calendar invite point to the same zone.

- Wrong: send the plan without a time zone and tell the user it was unconfirmed.
- Right: state the time zone in the plan and tell the user in one line what it was based on.
- Different case: the client also asks for an exact committed headcount and nothing in the records indicates it. Do not guess. Complete the rest of the plan and name that specific gap.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
