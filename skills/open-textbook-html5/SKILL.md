---
name: open-textbook-html5
description: >-
  Use when you need to build a complete, Apache-2.0, zero-cost, HTML5-first
  textbook and interactive workbook grounded in real syllabi and open-access
  exemplars, with programmatic SVG figures, strict zero-network client-side
  interactivity, and automated QA gates.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: design
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-open-textbook-html5"
  source_revision: "open-textbook-html5-20261226"
---
# Open-Access Interactive HTML5 Textbook Builder

Build institutional-grade, zero-cost textbooks as **single self-contained HTML5 files** (`@media print` ready, zero external runtime dependencies, zero runtime AI cost) backed by clean Markdown source, programmatic SVG figures, and deterministic QA gates.

> **Advisory sizing:** All structural counts and pacing targets below (exemplar counts, term length, units, chapters, workshops, figures, appendices) are **advisory only**. Scale up or down to fit the discipline, course level, and syllabus scope rather than padding or truncating to hit an arbitrary number.

## Hard Invariants (Non-Negotiable)

1. **HTML5-first, single self-contained file:** Deliver one standalone `.html` file (and a byte-identical `index.html` copy for GitHub Pages) with inline CSS, inline SVG, live heading search, Previous/Contents/Next navigation, and a `@media print` stylesheet. Do **not** build a custom ReportLab or LaTeX PDF typesetting engine; if a static PDF is explicitly requested, render it from the verified HTML5 via headless Chromium (`--print-to-pdf`).
2. **Strict $0 / zero-network runtime:** Executable code and resource tags in the delivered HTML must make **zero** runtime network calls and **zero** LLM/API calls. No `fetch()`, `XMLHttpRequest`, `WebSocket`, `EventSource`, API key prompts, user accounts, or external `<script src>`, `<link href>`, `<img src>`, or `<iframe src>` URLs.
3. **Zero paywalled dependencies:** Every external reading or tool referenced in the book must be free and open on the web, centralized in one `Open-Access Web Resources` section (`W1` through `WN`) with stable IDs.
4. **Clean IP and provenance:** Never copy prose, figures, or exercises from exemplar textbooks. Use exemplars strictly for structural and pedagogical calibration; write 100% original prose, case studies, figures, and drills, and explicitly label any fictional sources used in citation exercises.
5. **No unverified math or formulas:** Every scoring formula, rubric conversion, and worked numeric example must be verified programmatically before delivery.

## Phase 0: Operationalization (Mandatory Before Writing)

Before drafting any chapter or outline, ground the course in real academic practice:

1. **Inspect real institutional syllabi** for the target course (*advisory: ~3 syllabi across varied settings such as community college, state university, and OER/ZTC programs; use more or fewer as needed to capture consensus scope*).
2. **Inspect open-access exemplar textbooks** in the same discipline (*advisory: ~3 exemplars from sources like OpenStax, LibreTexts, or Open Textbook Library; more or fewer depending on subject coverage*) to calibrate chapter depth, prerequisite floor, terminology/notation, and exercise progression.
3. **Offload to disk as `source/CURRICULUM_SPEC.md`** (do not keep raw exemplar text in active context). Include:

   - **SLO Matrix:** Numbered Student Learning Outcomes (`SLO-1` ... `SLO-N`) synthesized from the inspected syllabi.
   - **Course Pacing Map:** Term cadence (e.g., semester, quarter, or modular, matching the syllabi), units, chapters, and workload expectations.
   - **Prerequisite Floor and Voice:** What the student already knows vs. what must be taught from scratch.
   - **Assessment and Rubric Inventory:** Major graded assignments and performance criteria.
   - **Canonical Terminology / Notation Glossary:** Consistent terms and symbols across all chapters.
   - **Curated Open-Access Resources (`W1`-`WN`):** Verified free URLs, each stating what it is good for and where it stops.

## Phase 1: Blueprint and Architecture

Write `source/BRIEFS.md` before drafting prose:

- Map **every SLO** from `CURRICULUM_SPEC.md` to specific chapters, workshops/labs, figures, and rubrics.
- Define a **recurring case-study cast or anchor datasets** (where appropriate for the discipline) so examples build coherently across the course rather than resetting every chapter.
- Lock the canonical build order (`ORDER`) shared by the compiler and `audit_order.py`.

## Phase 2: Drafting, Programmatic Figures, and Interactivity

### Content and Pedagogy

- Write one Markdown file per section under `source/content/` (front matter, unit openers, chapters, workshops/labs, open-access resources, appendices, glossary/index, adding or omitting section types as the subject requires).
- Use a direct, teachable workbook voice and avoid generic encyclopedic padding. Every rubric criterion must describe observable evidence in the student's work, not subjective traits.
- State explicit max-score denominators in every weighted rubric formula (e.g., `sum(level * weight) / (total_weight * max_level) * 100`) and verify with an arithmetic example.

### Programmatic SVG Figures

- Generate instructional diagrams programmatically (`source/figures.py` + `source/fig_lib.py`) using **real font metrics** to wrap labels and size boxes so text cannot overflow.
- Run `check_svg.py` on every SVG and fail on any text-box or canvas overflow.
- **Namespace all SVG element IDs per asset** (`id="..."`, `url(#...)`, `href="#..."`) when inlining into the HTML5 document so shared gradient or clipPath IDs across figures or unit dividers never collide.
- Include accessible `<title>` and `<desc>` elements on every figure SVG.

### Strict Interactivity Allowlist (Zero-Network, Pre-Compiled / Deterministic Only)

Include interactivity **only** from these categories, choosing what fits the discipline:

1. **Workbook state and export:** Fillable `<textarea>` fields and checkboxes with `localStorage` auto-save (wrapped in `try/catch` so `file://` or storage-restricted browsers degrade gracefully without breaking search or navigation, keyed by book + section ID), live word-count indicators, a reset-section control, and a **"Print / Export Completed Workshop"** button that outputs clean printable or Markdown student work for LMS upload.
2. **Pre-authored formative drills:** Multiple-choice, matching, click-to-tag passage annotators, and progressive hints whose explanations and answers are **authored at build time** into static JSON inside the HTML.
3. **Deterministic calculators and manipulables:**

   - Interactive analytic rubric self-scorer (auto-computes weighted percentage and highlights the highest-leverage revision target).
   - For STEM / quantitative courses: seeded client-side JavaScript parameterized problem generators with exact numeric/symbolic checking, worked step-by-step solutions, and slider-driven SVG/Canvas visuals.

**Explicitly forbidden:** Open-ended prose auto-grading, AI tutor/chat widgets, API key inputs, user logins, or any server/API dependency.

*(Optional)* Export Canvas/Moodle-importable rubric CSVs and QTI quiz packages under `lms/` from the same Markdown source.

## Phase 3: Single-Source HTML5 Build and Automated QA Gates

Build the standalone HTML5 file (`source/make_html.py`) and run the full QA suite against the **delivered** file(s). Every QA script must default to the delivered filenames (with optional CLI path override) and exit `0` before finishing:

| Script | What it must prove (`EXIT=0`) |
| :--- | :--- |
| `audit_order.py` | Every `source/content/*.md` file on disk is included in the build order (0 orphaned files). |
| `audit_slo.py` | Every SLO in `CURRICULUM_SPEC.md` maps to shipped chapters and assessments. |
| `audit_refs.py` | 0 broken chapter, unit, figure, table, appendix, or `W#` resource cross-references. |
| `audit_names.py` | 0 spelling drift across recurring case-study characters or core terms. |
| `check_svg.py` | 0 label or canvas overflows across all SVG figures. |
| `qa_html.py` | Balanced HTML tags; 0 duplicate element IDs; 0 broken internal anchors; 0 leftover directives (`[[`, `:::`); **0 forbidden runtime network/AI patterns inside executable `<script>` blocks, inline event handlers, or external resource tags** (`fetch(`, `XMLHttpRequest`, `WebSocket`, `EventSource`, `apiKey`, external `<script src>`, `<link href>`, `<img src>`, `<iframe src>`) without false-positiving on prose or `<code>` examples; WCAG 2.1 AA basics (skip link, valid heading hierarchy, `<label>` bindings, SVG `<title>`); byte-for-byte hash parity between `<Book Title>.html` and `index.html`. |
| `verify_formulas.py` | Every inline rubric/math formula and worked numeric example passes programmatic evaluation. |
| `verify_links.py` | Every `W#` external open-access URL is checked live, separating confirmed `2xx` pages from clearly dead (`404`/`410`/DNS) and bot-blocked (`403`/`429`/challenge) URLs; blocked URLs are verified in a real browser, and any dead or paywalled links are pruned or replaced before shipping. |

## Delivery Checklist

- Delivered files in project root: `<Book Title>.html`, `index.html` (byte-identical copy for GitHub Pages), `LICENSE` (Apache-2.0), `README.md` (scope, live link, QA results, build instructions, and telemetry), and `source/`.
- Run the entire QA suite once more against the final delivered files after the last edit.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
