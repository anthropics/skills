---
name: investigative-research
description: >-
  Use when you need to gather primary and gray-literature evidence across
  sources, trace origins, test competing explanations, and deliver a
  calibrated judgment scaled to the stakes.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-investigative-research"
  source_revision: "strategic-research-20261225"
---
# Investigative Research

Use when a question needs evidence gathered across sources and a reasoned judgment: explaining why something happened, comparing claims, sizing something undisclosed, or assessing a topic, organization, policy, technology, or trend. Do not use for a single-fact lookup, a summary of one supplied document, or a full-scale strategic intelligence assessment (use `Strategic Intelligence Assessment` for that).

## Principles
1. **Answer the question.** Research ends in a judgment the reader can use, not a pile of findings.
2. **Infer, then calibrate.** Missing confirmation lowers confidence; it does not excuse "unknown." Give the best explanation and say how sure you are.
3. **Never manufacture evidence.** No invented source, quote, number, or event. Open a source before citing it.
4. **Count origins, not mentions.** Ten articles repeating one report are one source.
5. **Let the answer lose.** Look for what would prove it wrong, and change it if something does.

## Core moves
Treat these as moves to iterate and combine as the evidence develops—not a rigid lockstep script. Skip any move that cannot change the answer.

- **Frame.** State the question, who needs the answer, and what it will decide. Fill gaps with a sensible assumption and proceed.
- **Note what is strange.** Identify facts that do not fit the obvious explanation. Anomalies separate competing accounts better than facts that fit everything.
- **Follow traces.** Ask what the answer would have caused someone to publish, file, buy, build, change, or complain about, then look there. Start with primary records. Add gray literature where useful (technical reports, theses, slides, standards drafts, tenders, archived pages, specialist forums, or domain-relevant records).
- **Pivot when stuck.** Change the source type, vocabulary, language, period, or party involved. Treat absence as evidence only if a trace should exist and the search could have found it.
- **Piece it together.** Build a timeline when order matters. Combine fragments openly: evidence → inference → judgment. Estimate missing quantities with a range and visible inputs.
- **Check causes and words.** Separate what started something from what keeps it going; sequence alone is not cause. Check whether key terms mean the same thing across sources, groups, and dates.
- **Challenge it.** Test the strongest rival explanations against the same evidence. State opposing views as their holders would. Run targeted follow-up checks on whatever would best separate the leading answers.
- **Commit.** Stop when more searching is unlikely to change the answer, or the user's limit is reached.

## Scale to the stakes
Match breadth, verification depth, and structure to what is at stake, how much the sources conflict, and any constraints the user set:
- Go **lighter** when the question is narrow, easily verified, or cheap to reverse (a few strong primary sources, a sanity check against the main alternative, and a crisp answer).
- Go **deeper** when a wrong answer would be costly, evidence is sparse or contested, or multiple mechanisms compete (independent origin checks for major claims, explicit timelines or comparisons, an evidence log, and falsifiable signs to watch).

## Output (advisory)
Format is **explicitly advisory**—do not force a fixed template, section order, headings, or file output when the user did not ask for one. Choose whatever shape fits the question and audience (a short direct answer, prose memo, table, or structured breakdown), while making clear where relevant:
- The judgment first, with calibrated confidence and the main reason for it
- The decisive evidence, with links and dates
- What is established versus inferred, where the difference matters
- How the strongest competing explanation fares and why it ranks lower
- What would change the answer

Write plainly. Put severity in the evidence, not the adjectives. State uncertainty once.

## Warning signs
- "There is limited information available" appears where a best judgment should be.
- Every source agrees, but none has been traced to its origin.
- The first plausible explanation was never tested.
- A theory's name is doing the work of an explanation.
- The report describes the search more clearly than the answer.
- Searching continues although no likely result would change the conclusion.

## Illustration
For a question like *"why did a city's transit ridership fall?"*:
- **Weak:** repeat an official statement attributing it to remote work.
- **Overcautious:** declare the cause unknowable without internal data.
- **Better:** compare routes and dates, notice the drop started earlier and was steepest where service was cut, verify whether "ridership" was counted consistently, and judge that service cuts were likely the primary driver with remote work compounding the decline.
- **Out of scope:** if the user only asked for last year's ridership figure, look it up and answer directly.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
