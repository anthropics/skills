---
name: cursor-cost-saving
description: Batch related coding prompts into a single PR to cut CI runs and token spend. Use when queuing or shepherding coding work through a prompt-runner + Cursor (or equivalent) pipeline, choosing how to scope a prompt or branch, reviewing a PR's CI checks, or deciding whether to split a failing part out of a batch.
license: MIT
compatibility: Claude Code, Cursor, or any agent that reads SKILL.md; requires a git host with CI (GitHub Actions), the `gh` CLI, `cursor-agent` (or a compatible coding CLI), and a prompt-runner that creates worktrees and runs local gates.
metadata:
  author: Ivan (Fotium)
  tags: cursor, prompt-runner, ci, cost, batching, workflow
allowed-tools: Bash(gh:*), Read, Write
---

# Cursor coding with CI/cost saving

Coding happens through a **prompt-runner + Cursor** pipeline, not by editing code directly.
Each task is a numbered prompt; the runner creates a fresh git worktree from the base branch,
invokes the coding agent, runs the local gates, commits and pushes, opens a PR, waits for CI,
runs a lane review, and stops at the PR. A human operator reviews, merges, deploys, verifies.

## Core loop

1. Write the prompt as a note with a `Repo:` / `Base: main` / `Branch: <type/slug>` header and a
   worktree-aware WORKSPACE clause.
2. `prompt-runner plan <N>` - confirm it maps to the right repo and gates.
3. `prompt-runner run <N> --execute` in the background (`notify_on_complete=true`).
4. On completion: read the report + review log. If REQUEST_CHANGES, fix inside the run's worktree
   with the coding agent, then commit and push. Else merge (squash), deploy, verify live (health +
   one key selector), then remove the worktree and branch.

## The batching rule (the CI saver)

- Combine **same-area** prompts into ONE prompt -> ONE PR -> ONE CI run.
- Each part stays independently gateable: its own files, its own tests, its own `### Part N`
  heading. If one part keeps failing CI, split it out - do not let it hold the rest.
- Do NOT batch: exploratory/spike work, risky refactors, or anything whose acceptance is unknown
  (they need more fix rounds; a big prompt that re-runs 3x costs more CI and tokens than three
  clean small ones).
- Prefer a lean prompt plus a linked brief note over a 15k-char monolith.

## Cost levers

- Default the agent model to `auto`; pin a stronger model only for novel/security work where
  `auto` would fail and re-run.
- Fewer fix rounds is the real saving: put exact files, exact acceptance, and the test names in
  the prompt so the first pass lands. Measure, do not assume: log CI minutes and tokens per
  prompt, and revisit the rule when drift appears.

## Fail-closed CI, with an infra-flake escape hatch

- Never merge on a failing check. But distinguish a real failure from runner infra: read the
  failed job log (`gh api .../actions/jobs/<id>/logs --allow-escape-sequences`). A known infra
  class is Docker Hub auth/rate on a pinned image (e.g. `postgres:17-alpine` "authentication
  required" / "failed to fetch oauth token") during `Initialize containers`. Retry the failed
  job (`gh run rerun <id> --failed`); only after N retries with the same infra error, merge on
  local gates + the green checks and note it on the PR. Pin images or use a mirror to eliminate
  the class.

## Prompt boilerplate to include in every prompt

```text
**WORKSPACE - this is a ready git worktree**, branch `BRANCH`, already checked out where you
were started. Work only in the current directory. Never cd into or edit `<operator-checkout>`
(the operator's checkout; touching it breaks the harness). Do **not** git commit, push, or
create branches - leave your edits in the working tree; the harness runs the gates, commits as
`<committer-name> <committer-email>`, and pushes. Prove your work with `git diff --stat`.

RULES: Stop at the PR. Never merge, never deploy, never SSH, never restart services.
No em dashes (U+2014) in added lines. Never print or commit secrets.
At most 5 tries to get tests green and 3 refinement passes, then a draft PR listing what fails.
```

## Idempotency when a re-import must produce a new draft

When settings change but the external id is a stable key (e.g. an import keyed on a stable slug),
append a short hash of the changing inputs to the id (`<slug>:<8 hex>`), so changed inputs create
an updated draft and identical inputs stay idempotent. Never let a knob silently no-op.

## Pitfalls

- Do not merge or deploy before reading the CI check list yourself; a green preview is not a
  green test suite.
- Test-artifact PNGs (e.g. `qa/screenshots`) are rewritten by the frontend gate - reset them to
  origin before any commit.
- Worktrees live under the runner's run dir; remove them and the branch after merge.
- Run one prompt at a time per repo; parallel across different repos is fine.
- Record every delivered prompt with PR number, squash SHA, deploy ref, and the live proof.
