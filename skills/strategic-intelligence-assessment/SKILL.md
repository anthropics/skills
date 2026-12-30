---
name: strategic-intelligence-assessment
description: >-
  Use when you need to produce a deep, domain-neutral strategic intelligence
  assessment of any organization, program, market, or system: uncover
  anomalies, build a compact generative model, test rival theses, and deliver
  calibrated forecasts.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: analysis
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-strategic-intelligence-assessment"
  source_revision: "strategic-research-20261225"
---
# Strategic Intelligence Assessment

Use when the user wants a deep, evidence-backed critique or intelligence assessment of a subject's strategy or recurring behavior: what is failing or succeeding, why, where it began, and what happens next. Applies across domains—companies, government agencies, institutions, programs, alliances, markets, platforms, policy regimes, or complex initiatives. Do not use for a quick summary, routine overview, single-fact lookup, or ordinary Q&A.

## Inputs
Take these from the user's request. Fill gaps with sensible defaults, state them briefly, and proceed.
- **Subject and scope:** the organization, actor, program, system, or domain under assessment, including relevant units or boundaries. If the user delegates the choice, pick one with a deep public record and a serious defense.
- **Time horizon:** a window fit to the subject's cycle, reaching further back where origins matter.
- **Reader and decision:** who will use this assessment, and what decision it informs.
- **Distribution and format:** audience sensitivity (internal, client, public) and any requested length or output format.

Scale depth, length, and structure to the user's request, the decision at stake, and what the evidence actually supports. **All structure, headings, and output formats in this skill are advisory—never force a fixed template or file format when the user did not ask for one.** Never pad. The user's current instructions override defaults.

## The assignment
Work out **what is generating the subject's strategic behavior and recurring failures**, then prove it as far as the record allows.

A list of problems is raw material. The product is a compact model of the subject: the few beliefs, incentives, constraints, and inherited commitments that together explain why it keeps making the choices it makes. The model must explain decisions that otherwise look strange, account for what the subject does well, and forecast what it will do next.

The ideal reader is an informed insider who finishes thinking: "I knew most of these facts. I had not seen that they were the same fact."

## The standard
The assessment succeeds only if it achieves these:
1. **Discovery.** Important judgments that no single source states, each built from evidence a reader can inspect.
2. **Compression.** A small number of generators explain many findings without being stretched to fit.
3. **Risk.** The central thesis rules things out. State what the subject should *not* do—or what should *not* happen—if the thesis is right.
4. **Fairness.** The subject's own strategists or strongest defenders would accept the account of its reasoning.
5. **Resistance.** The best rival explanation was given a real chance to win.
6. **Consequence.** The reader would decide or act differently because of the assessment.

If the evidence cannot support one of these, say which and why. Do not simulate success. "The strategy is sounder than it looks" is an allowed conclusion.

## Rules of evidence and inference
- **Infer, then calibrate.** Lack of confirmation lowers confidence; it never excuses silence. Reach a best judgment on every question that matters, including intent and undisclosed constraints.
- **Expose the joints.** Show fragments → pattern → inference → judgment, and the assumption most likely to break the chain.
- **Never manufacture evidence.** No invented source, quote, date, figure, or event. Open every document before citing it.
- **Label claims** as confirmed, corroborated, single-source, inferred, or contested. All five may be used.
- **Rate sources.** Score source reliability (A–F) and information credibility (1–6) separately. Judge gray literature by author, purpose, date, funding, method, and proximity to the event.
- **Count origins, not mentions.** Ten articles repeating one source are one source. Corroborate across different types of evidence, and preserve and explain conflicts.

## I. Hunt

### Start with what is strange
Before forming a thesis, build an **anomaly file** of things a competent observer would not expect: a costly choice with no clear payoff, a metric or disclosure that vanished, a staffing or leadership move that does not fit, a policy or price that makes no sense, a denial nobody requested, an obvious move never made.

Ordinary facts fit every theory. Anomalies discriminate. Return to this file throughout.

### Collect against traces
For each question, ask what the answer would have forced someone to file, fund, buy, build, hire, sign, revise, cancel, or complain about. Then look there. Choose source types that fit the domain—for example:

- **Primary & official records:** filings, budgets, charters, transcripts, disclosures, policies, terms, manuals, changelogs, public statements
- **Legal, regulatory & institutional:** dockets, rulemaking comments, procurement, permits, lobbying, customs, patents, audits, oversight reports, records releases
- **Gray literature:** technical reports, theses, preprints, conference slides, standards drafts and minutes, tenders, training material, trade association, union, NGO, think-tank, and consultant reports
- **People & operations:** job postings and their revisions, career histories, talks, interviews, reorganizations, departures, practitioner accounts
- **Technical & physical:** repositories, issues, package registries, interface or protocol changes, release versions, infrastructure, logistics, or measurement records
- **Counterparties & external stakeholders:** users, customers, suppliers, funders, partners, allies, rivals, regulators, affected communities
- **Archives:** page histories, deleted or revised documents, local or specialist press, foreign-language sources and registries

### Fight for it
- Pivot from names, former names, codenames, authors, contract or docket numbers, and distinctive phrases.
- Search in insiders' vocabulary, across languages and earlier names.
- Compare versions; edits reveal decisions.
- When the subject is silent, ask who could not afford to be.
- When a route fails, change source type, period, entity, or party. Record a gap only after different routes fail, then give the best estimate anyway.
- Treat absence as evidence only where a trace should exist and the search could have found it.

Use lawfully open, licensed, or properly requested material. No bypassed access controls, pretexts, induced confidentiality breaches, or private personal data.

## II. Reconstruct

### Three clocks
Build a timeline that records, for each key event, **when it happened, when decision-makers could have known, and when they said so.** The gaps between those clocks are often the finding.

Overlay statements, resources, people, operations, law or rules, technical traces, external actors, and environmental shocks. Look for actions that preceded their explanations and rationales that arrived late.

### Decision files
Reconstruct the pivotal decisions or turning points that most shaped the present. For each:
- What decision-makers knew, wanted, and feared at the time
- The realistic options, including the ones **not** taken
- Why the choice could have looked right
- What it made easier, harder, or impossible afterward
- When it could have been revisited, and why it was not

### Mosaics and estimates
Where something is undisclosed, assemble the fragments, state what they mean together, and name the missing piece that matters most. Estimate hidden quantities by independent methods where possible, with ranges and visible inputs.

## III. Explain

### Causes and origins
For each major problem, separate:
- **Origin:** what started it
- **Trigger:** what exposed it
- **Sustaining mechanism:** what keeps it alive now
- **Beneficiary:** whose incentives it serves, intentionally or not
- **Exit cost:** what the subject or its stakeholders would lose by stopping

Trace key beliefs, metrics, and structures to their earliest detectable use, and distinguish that from their true origin. Test each causal claim for mechanism, timing, counterfactual, comparison cases, confounding, and reverse causation. Sequence is not cause, and there may be several causes.

### Language as evidence
Examine the key terms that move resources, targets, legitimacy, or status. Trace how they evolved: who used each term, when, what it counted, what it excluded, and which decisions depended on it.

Look for drift, stretching, narrowing, hollowing, euphemism, metric capture, retroactive redefinition, and one word carrying incompatible meanings across groups.

Judge meaning from **use**: budgets, promotions, exceptions, enforcement, and boundary cases. State the baseline for what the term ought to mean: its formal definition, its ordinary or technical sense, or what the decision requires. Older is not automatically correct. Call it **semantic contamination** only when the shift damages reasoning, coordination, measurement, or accountability.

Then ask the sharper question: **what can this actor or system no longer say, or no longer notice, because of the words it uses?**

### Drift mechanisms
Consider mechanisms such as Goodhart effects, goal displacement, normalized exceptions, path dependence, legacy imprinting, escalation of commitment, competency traps, imitation, narrative lock-in, filtered bad news, repeated guesses hardening into facts, models mistaken for reality, and outputs shaped by internal structure.

These are hypotheses, not findings. If deleting the theoretical label weakens the argument, there was no argument.

### The generative model
State the thesis concisely using a small set of core generators. For each generator, give its evidence, its mechanism, the findings it explains, and what it cannot explain.

Then stress-test the model:
- **Anomaly test:** which strange facts does the model explain, and which still resist? Publish the resisters.
- **Success test:** does it also explain what the subject does well?
- **Substitution test:** insert a comparable peer or case. If the thesis still reads as true, find what is specific to this subject, or show that the problem is domain-wide or structural.
- **Removal test:** remove each generator. If nothing is lost, cut it.
- **Holdout test:** where possible, test the model against events after a chosen cutoff. Disclose any prior knowledge of the outcome; hindsight makes this a weak test, so weight it accordingly.

## IV. Try to break it
Choose structured challenge techniques that can actually change the answer. Put working tables in an appendix or working log and put what they **changed** in the text. Useful tools include:

- **Key Assumptions Check:** the subject's assumptions and ours.
- **Analysis of Competing Hypotheses:** weigh evidence that separates genuinely plausible explanations per major question, and check how far the result depends on one or two items.
- **Rival thesis:** write a complete alternative account from the same evidence ledger, as if by a capable analyst who thinks we are wrong. If it explains more with less, adopt it.
- **Red Team:** reason as decision-makers, with what they knew at the time.
- **Deception and omission check:** what was staged, selectively released, or framed, and is there an innocent explanation that fits better?
- **Premortem:** assume the assessment proves embarrassing in hindsight. Why?

Then **go back and collect** the evidence most likely to separate the thesis from its strongest rival. Repeat until major judgments stabilize or accessible routes run out. Then commit.

Keep a **change log** of judgments that were reversed, weakened, or strengthened, and the evidence responsible. If nothing changed, explain why the challenge was real.

## V. Forecast
Lay out the main plausible scenarios with likelihoods, plus any high-impact, low-probability tail cases that matter. Add concrete, **resolvable forecasts or indicators**—each with a probability or threshold, timeframe, resolution source, and the generator it tests. Include signs of recovery or course correction and at least one forecast on which the thesis and its strongest rival disagree.

Where calibrated likelihood labels help the reader, a reference scale (advisory) is:

| Likelihood | Probability |
|---|---:|
| Almost no chance | 1–5% |
| Very unlikely | 5–20% |
| Unlikely | 20–45% |
| Roughly even chance | 45–55% |
| Likely | 55–80% |
| Very likely | 80–95% |
| Almost certain | 95–99% |

State confidence (high, moderate, low) in a separate sentence. It describes the strength of the evidence, not the odds.

## VI. Write

### Structure (advisory)
Every section, heading, and layout below is **advisory, not mandatory**. Do not force a fixed template, section order, or page budget when the user did not ask for one—choose whatever presentation best fits the subject, audience, and evidence (for example, a focused memo, narrative critique, structured table, or multi-part report), and include only the elements that earn their place:
- **Lead judgment:** the thesis, ranked key findings, and what the reader should do differently (draft this last so it reflects the tested model)
- **The strategy at its best:** the strongest fair case for the subject's reasoning and accomplishments
- **How it got here:** timeline and pivotal decision files
- **What generates the behavior:** causes, origins, language shifts, and the generative model
- **What it produces:** findings ranked by consequence, likelihood, and difficulty of reversal, with confidence shown beside the rank—giving each finding only the space it earns
- **The case against this assessment:** the strongest rival thesis, resisting anomalies, and key uncertainties
- **What happens next:** scenarios, resolvable forecasts, and indicators to watch
- **What correction would demand:** addressing what **sustains** each problem and who would have to give something up
- **Supporting record (as needed):** evidence ledger, anomaly file, mosaics, term histories, competing-hypothesis matrices, estimates, source ratings, change log, and collection gaps

### Voice
Write like a senior analyst with something to say: exact, calm, readable. Lead with the judgment. Let one well-chosen detail do the work of a paragraph.

**Severity lives in the evidence.** No sarcasm, ridicule, moralizing, sensational headings, or adjectives standing in for proof. Infer motive through incentives and constraints, not character. Do not present inferred deceit or wrongdoing as established fact. Do not blunt a supported conclusion either.

**No strawmen.** Give the subject's best reasoning before the critique. Judge decisions on what was knowable then, separate mistakes from accepted tradeoffs, and compare against real alternatives. If the best defense wins, cut the finding.

### Failure modes of long reports
- **Uniformity:** every section with the same shape and rhythm. Let the evidence set the form: narrative, comparison, calculation, annotated document, map.
- **Repetition:** give each fact one home and refer back to it.
- **False coherence:** a story smoother than the evidence. Leave the rough edges visible.
- **Hedge fog:** state uncertainty once, precisely.
- **Technique theater:** a matrix that changed nothing belongs in the appendix or nowhere.
- **Citation drift:** draft from the ledger, not from memory.
- **Late fatigue:** the closing sections must be as well argued as the opening.

## VII. Execute & Audit
For substantial or multi-session assessments, save intermediate working files (questions, anomaly file, evidence ledger, timeline, model/challenge notes) so the work stays auditable and resumable. Continue without waiting for unnecessary approval. If interrupted, save progress and record the next lead. If search or document access is unavailable, say so; do not simulate research.

### Final audit
- Re-derive each key judgment from the ledger **without looking at the draft's argument**. Investigate any difference.
- Verify every quote, number, and citation in the lead judgment; sample the rest and expand if errors appear.
- Confirm that apparent corroboration has independent origins.
- Find any important question that ended in "unknown" without a best judgment.
- Read as the subject's strongest defender for unfairness, as a skeptical reviewer for inference stated as fact, and as the intended decision-maker for anything that does not matter.
- Name the weakest load-bearing claim in the assessment, and tell the reader where it is.

### Deliver (advisory)
Do not force a specific file format or multi-artifact bundle unless the user asks for one. A direct in-chat assessment is appropriate when no file format was requested; if the user specifies a format or companion artifacts (such as Markdown/DOCX/PDF, an executive brief, a structured evidence ledger, or an indicator watchlist), match their request and include only what serves the decision.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
