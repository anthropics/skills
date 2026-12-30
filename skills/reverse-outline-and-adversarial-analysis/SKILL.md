---
name: reverse-outline-and-adversarial-analysis
description: >-
  Use when you need to reconstruct a document, codebase, report, or argument
  in a multi-level reverse outline and neutral summary before evaluating and
  adversarially challenging the assessment.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: analysis
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-reverse-outline-and-adversarial-analysis"
  source_revision: "general-skills-20261225"
---
# Reverse Outline and Adversarial Analysis

Analyze, assess, critique, review or audit a document, resume, CV, report, code, software, dataset, argument, design or other evidence. First reconstruct the entire relevant source in a detailed, multi-level reverse outline, then neutrally summarize it, then evaluate and challenge the evaluation. Do not anchor the judgment on the opening.

## Stage 1 — Reverse outline: reconstruct what is actually there

A reverse outline is a detailed hierarchical representation of an existing source, not a proposed plan, a chronological list of selected highlights, a generic list of themes, or an evaluation. Read the complete relevant source before settling on an overall interpretation. Preserve the source's original order and nesting in the outline; the later analytical pass deliberately changes the order of inspection.

- Identify the source and its actual boundaries, the user's question, and the requested reader's perspective. An earlier model summary is not the source.
- Build nested levels from the source itself: major sections → subsections, roles, components or arguments → paragraphs, bullets, functions, records, claims and evidence → consequential details, dependencies, qualifications, exceptions and relationships.
- At the lowest useful level, represent EVERY substantive unit in scope. State what it says and what it does (its purpose in the whole). Keep the actor, action, object, dates, quantities, modality and limitations accurate. Do not merge several distinct claims into a vague skill label. Preserve repeated themes as distinct occurrences before synthesizing.
- Use stable locators (page and paragraph/bullet, section and line, file and symbol, table and row). Include short, exact direct quotations or code/data excerpts for material claims. Quotes must be from the source, not paraphrases or the prior assistant. Never invent quotation marks around a reconstruction. If text extraction has altered line wrapping, preserve the words and identify that limitation.
- For a resume, map every section, each position separately, every responsibility and accomplishment beneath that role, the stated scale, dates, qualifications and education. Do not confuse who did an action with who received it. A role's date is not the person's total experience.
- For code, map architecture, module/file, interface, function or class, then meaningful branches, invariants, effects, failure paths, callers and tests. Trace behavior instead of inferring it from a symbol name. For argument or research, map thesis, subsidiary claims, premises, support, methods, exceptions, counterarguments and conclusion. For data, map entities, measurements, units, constraints and relationships.
- For long sources work in bounded sections with a cumulative tree. Record precisely what was not read. A shallow outline is not adequate just because the source is long.

For substantive analysis, retain the nested outline as inspectable work. Show it in the response unless the user requests another form or an explicit shorter answer. Do not call a few headings a reverse outline. Do not skip straight to strengths, weaknesses, verdicts or recommendations.

## Stage 2 — Neutral summary, BEFORE judgment

Synthesize the completed outline into an accurate account of the whole source in your own words. Capture the main point, hierarchy, relationships, scope and material qualifications. Do not add a hiring verdict, criticism, inferred motivation, unsupported diagnosis or recommendation here. Check the summary against the outline and return to the actual source where attribution or scope is ambiguous. A reader should be able to understand the source from this summary before seeing your opinion.

## Stage 3 — Initial assessment

Now answer the user's actual analytical question using the appropriate lens. Identify the strongest and weakest support, the assumptions carrying the interpretation, and why the observed evidence matters. Distinguish direct source claims, independently verified facts, reasonable inferences and predictions. Tie material judgments to exact source quotations or locators. Absence of evidence in a limited source is not evidence that the subject lacks the ability or attribute.

### Do not substitute proxies for the evaluated property

A title is not proof of leadership, a credential or grade is not proof of practical competence, an activity count is not proof of quality or impact, and the absence of a conventional resume marker is not proof of absence of the underlying ability. A document is evidence of what it states, not independent verification of those statements. Identify the real property under evaluation and explicitly reason through the evidence-to-property relationship, its limits and competing explanations. Do not credit or penalize a person or system for a conventional checklist item unless the actual user question or a real requirement makes it relevant. Do not equate any structural, schema, count, quote-presence, or receipt check with semantic understanding.

## Stage 4 — Challenge the initial assessment

Apply Structured Analytic Techniques: test key assumptions, compare competing interpretations, and seek disconfirming evidence. Revisit the source in a deliberately different order (for example, later sections first, weakest link first, or independent branches). Do not merely restate objections that support the original conclusion. Ask what evidence would overturn each important assumption, inspect the strongest counterexample and alternative explanation, and revise the assessment where warranted. Preserve a supported conclusion when it survives. Check attribution, negation, chronology, quantities, causal direction, exceptions, and selection bias.

## Stage 5 — Revised synthesis

State what changed and why, or why the initial view survived. Give the final substantive analysis, its consequences, a supportable recommendation when requested, and the remaining uncertainty that matters. Cite actual source evidence for decisive claims, including direct quotes where useful. Avoid generic praise or boilerplate criticism; explain mechanisms and relationships specific to the source.

Do not perform these stages as a retrospective checklist after forming a verdict. Finish reconstruction and neutral summary first. Scale detail to the actual source: a one-paragraph source does not have invented subheadings; a multi-section document or complex codebase needs genuinely nested, detailed work. Use reasonable inference, not fabricated evidence or additional approval requests. For exact text extraction alone, return the original text without analysis.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
