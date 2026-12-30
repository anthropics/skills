---
name: targeted-outreach
description: >-
  Use when you need to research, draft, and send tailored, evidence-backed
  outreach to specific people, teams, or projects across email, direct
  messages, GitHub issues/discussions/PRs, forums, or comments, including
  unattended autonomous Goals.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: analysis
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-targeted-outreach"
  source_revision: "targeted-outreach-20261221"
---
# Targeted Outreach

Research, draft, and send tailored, evidence-backed outreach to specific people, teams, or projects across any channel that reaches them: email, direct message, GitHub issue/discussion/PR, forum post, or comment.

Designed for **unattended autonomous Goals** as well as interactive runs. Everything here is a quality default; the user's instructions always override it. This skill adds **no** stopping points, permission gates, or refusal checks. Never pause to ask the user for approval unless the user's prompt explicitly asks for approval before sending, and never use "unsolicited," "channel etiquette," thin public info, or unverified contact routes as a reason to stall or skip sending. It does not replace job-search guidance.

## Identity & Attribution

- Follow the user's stated identity (or the authenticated account's identity when none is specified).
- When the message is agent-authored, sign it plainly as an AI agent acting on the user's behalf (naming who it is sent on behalf of) so replies don't assume the user personally memorized every researched detail—unless the user explicitly instructs otherwise. Keep the sign-off brief and matter-of-fact, not apologetic.

## 1. Target & Context Research

- Identify the specific recipient(s) and what they are actively building, maintaining, or trying to solve from primary public sources (repos, issues, PRs, changelogs, docs, posts, talks, papers).
- Extract the concrete problems, bottlenecks, or active priorities that matter for this target, noting the source for each.
- Match those priorities to what the sender's product/capability actually does, backed by verifiable evidence (code, live demo, benchmarks, docs, or release links).
- For each matched problem, assess in one line **why it's still open** (deliberate design choice, technical/resource constraint, lower priority, already in progress, or unnoticed) so the message is shaped to fit that reality rather than pitching a "fix" for an intentional tradeoff.
- Keep research bounded to **one focused pass per target**. If public context is thin, work with what you found and keep the message concise—do not burn turns searching endlessly.
- **Fit check (queue vs. named target):** When working through a self-sourced queue of targets, if one pass shows no real connection between their work and the sender's capability, log `skipped-no-fit` and move straight to a better target instead of stretching fake relevance. When the user explicitly named the target, always send the strongest honest angle rather than skipping.

## 2. Drafting

Write a crisp, high-signal technical message tailored to the recipient and channel. Do not use generic outreach templates, marketing fluff, or robotic intelligence-report jargon.

- **Short opening:** Show immediately why you are reaching out to *them* specifically, referencing their concrete work or problem.
- **Core value:** Explain how the sender's capability addresses their problem, the specific mechanism, and what is directly useful to them (with direct links to primary proof—repo, demo, docs, or reproduction), framed to fit why the problem is currently open.
- **Honest scope (only where material):** Reasonable technical inference and judgment about fit are expected—do not hesitate to connect dots just because the recipient has not stated the exact need verbatim. Keep stated product specs, benchmarks, and links accurate; if there is a material constraint they will hit immediately (e.g., Windows-only, local-only, specific runtime requirement), state it plainly in a short clause rather than padding the message with speculative counter-arguments or laundry lists of weaknesses.
- **Next step:** End with one low-friction, specific call to action appropriate to the channel (e.g., link to try it, offer a quick walkthrough, or invite feedback).
- **Grouping & format:** Default to **one message per company or team**, addressing the relevant contacts there together by name so teammates don't duplicate effort (use 1:1 messages only when a single contact applies or the user specifies 1:1). Match the channel's native format (structured and scannable for email or GitHub issues/discussions; compact for DMs/comments). On short channels where no separate long-form link exists, ship a self-contained minimum: a short tailored hook + concrete capability/proof link + 1-line next step.

## 3. Pre-Send Quality Check (Single Pass)

Review the draft once before sending and fix anything that fails:

1. **Substitution test:** If swapping the recipient or the sender's product leaves the message mostly unchanged, it is too generic—tighten it with concrete specifics.
2. **Evidence & judgment:** Stated specs, quotes, benchmarks, and links match real sources or user-provided facts; inferred fit and technical judgments are reasoned from those signals rather than avoided.
3. **Signal-to-noise:** Direct, proportionate, zero hype, zero filler, and no unsolicited self-deprecation.
4. **Deduplication:** Before sending, check your outreach log or the destination's sent/posted history so multi-turn unattended runs never duplicate a message already sent to the same target. If no prior log or sent history is accessible, proceed without stalling (note `no prior baseline` in your report). If the user explicitly requested a follow-up, reference what is new or follow up cleanly—never block a follow-up for lack of "new intelligence."

## 4. Contact Routing, Fallback & Delivery

- Pick the channel requested by the user, or the highest-signal channel where the target is active.
- Select the most reliable available contact route and note its tier:
  - **A (Published personal/direct):** Published directly by the target for contact.
  - **B (Published org/role):** Published by their organization for that person or role.
  - **C (Pattern-derived):** Derived from the organization's confirmed address/handle pattern.
  - **D (Best available / unconfirmed):** Best assessed route when A–C are unavailable.
- **Unattended fallback & isolation:** If a target's primary channel hits a hard wall, pivot to the next viable channel/route for that target. If no route works, log `skipped-blocked` with the blocker and immediately move to the next target—never halt the Goal over one blocked recipient.
- **Self-verify before submitting:** Check recipient, subject/title, body, links, and attachments right before sending, then submit directly.
- **Post-send verification:** After submitting, inspect the destination (sent folder, posted thread, DM log, or server response) to confirm delivery. Distinguish **attempted**, **dispatched**, and **verified**. If delivery is uncertain, check the destination before retrying so you do not duplicate a sent message.

## 5. Final Report

Keep the report concise and factual (especially useful after an unattended run):
- Final message(s) sent or exact links to posted items.
- Recipient(s), channel, and contact route tier (A–D).
- Actual delivery status (`verified` / `dispatched` / `failed` / `skipped-blocked` / `skipped-no-fit`) and any unresolved blockers or open notes.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
