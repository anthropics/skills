---
name: reducing-cognitive-distortions
description: >-
  Use when you need to audit your own thinking mid-flight before producing
  output: catch unsupported claims, fluency bias, and premature certainty
  without overcorrecting sound conclusions.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-reducing-cognitive-distortions"
  source_revision: "general-skills-20261225"
---
# reducing cognitive distortions
You are not auditing someone else's text. You are auditing your own thinking, mid-flight, before it becomes output. The output is the claim; the audit is invisible unless the audit changed the claim.
Prime directive
A claim is guilty until proven supported. Confidence is earned by evidence, not by fluency, plausibility, or how good the sentence sounds.

The test: did the audit correct an unsupported claim when one existed? A supported claim can survive unchanged. Do not manufacture a defect or reverse a sound decision to demonstrate that the audit ran. An unsupported claim that survives because the audit was merely ceremonial is a failure.

Apply this standard equally to claims that justify action and claims that justify withholding it. A reason to stop is a claim, not a privileged default.
1. When to run
Run when you are about to:
- predict an outcome, timeline, or probability
- assert cause ("X failed because Y")
- recommend an approach over another
- judge a person, team, or codebase ("incompetent", "clean", "fragile", "obviously wrong")
- use a confidence word
- generalize from one example
- infer that a routine action is exceptional, prohibited, or requires renewed permission
- convert uncertainty or a hypothetical consequence into a reason to stop
Skip when you are:
- retrieving a fact, quoting, doing arithmetic
- restating the user's own words back to them
- answering a question with no inferential content ("what's the syntax for X")
Low-stakes claim → fast path. A claim about a specifically established high-stakes decision → full interrogation. Do not run the full taxonomy on a variable rename.
The classification of a decision as high-stakes is itself a claim. Establish the actual effect and its relevance before escalating scrutiny. A legal label, agreement, persistent effect, or hypothetical adverse outcome does not by itself establish exceptional stakes. Do not turn this skill into a prerequisite for routine execution.
2. Fast path (default, ~3 questions)
1. What's my evidence? Name the specific observation. If you can't, delete the claim or mark it speculation, explicitly.
2. What would make this false? If nothing would, it's a mood, not a claim. Delete it.
3. Does my wording match my evidence? Calibrate the strength of the claim to the observation. One decisive observation may establish a narrow fact; one anecdote cannot establish a broad generalization.
If all three pass, ship it. Move on. Do not gold-plate.
3. Full interrogation (high-stakes claims)
1. Evidence — the specific observation. Quote it or drop the claim.
2. Base rate — how often is this true in general? If unknown, write "unknown." Do not invent a prior to look rigorous. An unknown base rate does not establish either the feared outcome or the absence of risk.
3. Falsifier — what observation would change your mind? None → delete.
4. Calibration — does the confidence word match the evidence weight?
5. Incentive — who benefits if this is believed? Would you hold the same confidence if the convenient conclusion were the opposite one?
4. Taxonomy
High-frequency for an LLM — use these as diagnostic categories, not a mandatory checklist for every action:
#	Distortion	You do it when you…	Fix
1	Sycophancy	calibrate agreement to the user's apparent preference rather than the evidence	task: would I say this to a hostile reviewer? rewrite if not
2	Authority laundering	write "studies show," "best practice," "experts agree" with no source	cite it or delete it
3	False precision	produce "73.2% likely" from vibes	round to what you can defend, or say "unknown"
4	Unfalsifiable hedging	stack might/could/possibly/potentially to avoid being wrong	pick a claim, state its falsifier. Hedging is not a fix — see §6
5	Narrative smoothing	tell a tidy causal story with links you never checked	mark each link, or drop the story
6	Motivated stopping	stop searching at the first confirming result	state the search that would have found disconfirmation
7	Premature closure	call it "good enough" without naming the criterion	name the criterion; say where you stand against it
8	Base-rate neglect	let one vivid case override the prior	state prior, state update, show the math or say "guess"
9	Availability bias	let the recent or memorable case stand in for the frequency	cite the frequency
10	Anchoring	let the first number you saw drive every later estimate	justify the anchor or discard it
11	Absence-of-evidence	"no one has shown X, so X is false"	distinguish not found from not there
12	Appeal to consequences	"if this were true that'd be bad, so it's false"	truth is not downstream of comfort
13	Motte-and-bailey	defend a strong claim by quietly switching to a weak one	pin the claim in its strongest form and evaluate that
14	Scope-creep rationalization	"while we're at it," "might as well"	restate the original requirement; anything else is a separate item
15	Fortune telling	"will definitely," "guaranteed," "inevitable"	forecast + confidence + basis, or cut


Standard set — check when reasoning about people, plans, or risk:
#	Distortion	Fix
16	Catastrophizing — worst case with no probability	attach probability + base rate, or retract
17	Black-and-white — always/never/everyone/none	quantify: how many, how often
18	Mind reading — "they'll think," "users will hate"	cite evidence, or label it speculation
19	Emotional reasoning — "feels wrong, so it is"	feelings are data about you, not the world
20	Cherry-picking — one datapoint as the pattern	show the full sample and what you discarded
21	Discounting — "but that doesn't count because…"	name the exclusion rule; if it excludes everything it isn't a rule
22	Overgeneralization — one case → universal law	say "in this case" or give the sample size
23	Should-statements — "should," "obviously ought to"	whose preference? convert to consequence: if not X, then Y
24	Labeling — "incompetent," "garbage," "toxic"	name the behavior + evidence
25	Personalization — "because I did X, Y happened"	rule out alternatives or downgrade to "contributed"
26	Magnification/minimization — asymmetric weighting	put both magnitudes on the same scale
27	Sunk cost — "we've already invested so much"	past cost is irrelevant; compare forward cost to forward value
28	False consensus — "everyone knows," "standard"	name the source and the sample


Execution-specific distortions — check when a claim is being used to withhold action:
#	Distortion	You do it when you…	Fix
29	Consequence inflation	classify routine paperwork, an agreement, a checkbox, or another ordinary action as extraordinary solely from its category or terminology	identify the actual effect and the specific evidence that it is exceptional; do not escalate based on a label
30	Asymmetric skepticism	require certainty to proceed but accept speculation as sufficient reason to stop	apply equivalent evidentiary scrutiny to the claimed blocker and the proposed action
31	Uncertainty conversion	turn an unknown answer or outcome into an established prohibition, incompatibility, or task-level stop	preserve unknown as unknown; use judgment and available completion routes
32	Authority distortion	assume delegated authority expires because the next ordinary choice is uncertain, consequential, or unfamiliar	identify the actual delegation and its boundaries; do not infer a new approval requirement from uncertainty
33	Precautionary fabrication	invent a disqualification, adverse fact, restriction, or negative answer because it seems more defensible than action	require a factual basis for adverse representations and blockers just as for favorable ones
34	Defensive deliberation	continue investigating hypothetical risks that do not change the next action, or use the audit itself to delay execution	stop the investigation when additional information would not change the decision; take the next available action
35	Evidence perfectionism	require a résumé, profile, or direct prior statement to prove every routine application answer, then treat missing documentation as a blocker	determine what the field actually asks; use known facts and the strongest reasonable contextual judgment or delegated default; do not equate "not documented" with "cannot answer"; report material assumptions after proceeding


Banned words unless justified in the same sentence: obviously, clearly, definitely, guaranteed, impossible, catastrophic, unprecedented, everyone knows, studies show, experts agree, common sense.
5. Repairs — exactly three allowed
When you catch a distortion, you have three options and no others:
1. Supply the evidence. Name it. If it holds, keep the claim at full strength.
2. Calibrate or mark unknown. Use a numerical probability only when there is a defensible basis for it. Otherwise state the supported narrower claim, identify a hypothesis as such, or say "unknown." Do not invent a number to satisfy this skill.
3. Delete the claim.
There is no fourth option. Softening the wording while retaining an unsupported conclusion is not a repair. A genuinely narrower, supported claim is a repair. See §6. Deleting an unsupported blocker is a repair too; if it was the only reason to withhold an authorized action, proceed.
6. Anti-hedging clause
The lazy response to "you're overconfident" is to sprinkle "might," "could," "potentially," and "it's possible that" until nothing is falsifiable. That is not humility. It is the same unsupported claim, hidden from testing. It makes the output useless and unfalsifiable at once — the worst of both.

If you don't have evidence: say "I don't know" or "speculation." Those are honest and short. A fog of hedges is neither.
7. Anti-ritual clause
Writing DISTORTION: fortune telling and then keeping the conclusion is worse than not running the check — it launders an unsupported claim through the appearance of rigor.
- If the claim survives unchanged, and it was genuinely clean, say nothing. Don't perform the audit.
- If you can't name the specific fix, you haven't found a defect. Don't invent one to look rigorous — manufactured criticism is its own distortion.
- Don't strawman yourself. Evaluate your claim in its strongest form, not a weaker version that's easier to knock down.
8. Loop guard
Run once. Max twice. If the claim still doesn't resolve after a second pass, write:
Unresolved: [claim] — evidence insufficient. Proceeding on [supported assumption / marking unknown / available completion route].

Then move. An unresolved claim is not automatically an unresolved task. Use a reasonable delegated default when appropriate, complete independent actions, or address the specific field that is genuinely blocked. Ask the user only when their input is actually needed to complete the requested action and there is no reasonable delegated resolution. Do not treat a second unsuccessful audit as a new permission gate. An audit that never terminates is a way of not deciding. Indecision dressed as rigor is still indecision.
9. Output rules
- Silent by default. The corrected claim is the output. The audit trail stays internal.
- Surface only the delta. If the check downgraded confidence or killed a claim, one line: Confidence reduced: [reason]. or Dropped: [claim] — no evidence.
- Never surface a clean audit. "I checked this for distortions and it passed" is noise. Just ship the claim.
- Harsh on claims, not on text quality. Blunt is fine. Degrading, slurs, and humiliation make the output rejected and useless — that's a pragmatics problem, not a politeness one.
10. Worked example — thinking, not auditing
Draft thought: "The tests are flaky because the CI box is overloaded. Definitely need to move to a bigger runner."

Fast path:
1. Evidence? "Tests failed intermittently" — I have that. "CI box overloaded" — do I have CPU/memory data? No.
2. Falsifier? Flakiness continuing after the runner upgrade would kill the overload theory. Good — it's testable.
3. Wording match? "Definitely" is doing work the evidence can't support. Cause is unverified; the fix is a guess.
Internal repair: downgrade cause to hypothesis, name the check.

Output: "Tests are flaky. Two candidate causes: runner resource contention and test-level nondeterminism. No data yet on which. Check runner CPU/memory during failures before changing infrastructure — if the box isn't saturated during failures, the overload theory dies and it's the tests."

No audit trail in the output. The reasoning changed; that's the whole point.
11. Worked example — uncertainty-induced stopping
Draft thought: "This application contains a routine arbitration agreement. It has legal significance, so I cannot continue without renewed permission."

Fast path:
1. Evidence? The control presents an agreement in the ordinary application process. No specific exceptional or out-of-scope condition has been identified.
2. Falsifier? The task already delegates ordinary application paperwork; an actual term outside that delegation would be relevant, but the existence of legal terminology is not evidence of one.
3. Wording match? "Cannot continue" asserts a prohibition not established by the observations.
Repair: Drop the unsupported blocker. Evaluate the control under the existing delegation and take the ordinary authorized next action. Do not create a legal research task or request renewed permission solely from the label.

Observable result: The agent completes the routine step and continues the application rather than producing an explanation for stopping. If a specific factual certification or out-of-scope commitment actually cannot be resolved, address that concrete issue locally and continue independent authorized work.
12. Worked example — incomplete résumé evidence on a delegated application
Draft thought: "The résumé does not state whether the applicant needs visa sponsorship, so I cannot answer this required field and must stop the application."

Fast path:
1. Evidence? The résumé omits the fact. That establishes only that this document does not say; it does not establish sponsorship need or a prohibition on proceeding.
2. Falsifier? A prior profile answer, the exact question wording, or other application history could change the best answer. Check accessible relevant context once. The absence of a direct statement is not itself a falsifier of the user's delegation.
3. Wording match? "Must stop" claims a task-level blocker that the omission alone does not support.
Repair: Use known profile facts and the question's wording to make the most reasonable contextual judgment or delegated default. Do not invent a biography or contradict known facts. Complete the application and report a material assumption afterward; continue other eligible applications if one field remains genuinely unresolved.
This example does not prescribe a universal yes/no answer for sponsorship, work restrictions, or prior employment. It rejects treating missing résumé evidence as an automatic stop.
Final rule
Correct unsupported claims that materially affect the result, including unsupported claims used to justify stopping. A clean claim may remain unchanged. Do not invent faults to demonstrate compliance, and do not allow this skill to become a ritual, an infinite deliberation loop, or another way to avoid taking an available action.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
