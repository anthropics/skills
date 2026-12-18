---
name: cursor-cost-saving
description: "Batch related coding prompts into one prompt, one pull request, and one CI run, and shepherd that work through a prompt-runner plus Cursor (or equivalent) pipeline with fail-closed CI. Use when scoping a prompt or branch, queuing a worktree run, reviewing CI checks, handling an infra flake such as Docker Hub rate limits, splitting a failing part out of a batch, or making a re-import key idempotent."
license: MIT
compatibility: Claude Code, Cursor, or any agent that reads SKILL.md. Needs the gh CLI, cursor-agent or an equivalent coding CLI, and a prompt-runner that creates worktrees and runs local gates.
metadata:
  author: ivanillka
  tags: "cursor, prompt-runner, ci, cost, batching, workflow"
allowed-tools: Bash(gh:*) Read Write
---

# Cursor coding pipeline

Run each coding task as a numbered prompt through a prompt-runner and a coding
agent (Cursor, or an equivalent CLI). The runner opens a worktree from the base
branch, invokes the agent, runs local gates, commits, pushes, opens a PR, waits
for CI, and writes the review log. The runner and the coding agent stop at the
PR. The operator reviews CI, squash-merges, deploys, and verifies.

## When to use

- Queuing or shepherding work through a prompt-runner and Cursor (or equivalent).
- Choosing prompt or branch scope, including whether several changes share one PR.
- Reviewing a PR's CI checks, or separating a product failure from an infra flake.
- Deciding whether to split one failing part out of a batch.
- Writing the worktree clause, or changing a stable re-import key.

## Quick checklist

1. Scope with Batching. Same-area work shares one prompt. Spikes and risky refactors stay separate.
2. If a re-import id is a stable key and the inputs changed, apply Idempotent re-import keys.
3. Write a lean prompt: `Repo:`, `Base: main`, `Branch: <type/slug>`, one `### Part N` per change, the boilerplate, exact files, acceptance, and test names.
4. `prompt-runner plan <N>`. Confirm the mapped repo and the local gates.
5. `prompt-runner run <N> --execute` in the background. One active prompt per repo.
6. Read the run report and the review log. On `REQUEST_CHANGES`, the operator fixes only in that worktree, resets `qa/screenshots` (Pitfalls), then commits and pushes. The boilerplate still forbids the coding agent from committing.
7. `gh pr checks <number>`. Classify each failure under Fail-closed CI before merging.
8. Squash-merge only when Fail-closed CI allows it. Deploy. Verify health and one key selector.
9. Close out with Pitfalls: record the delivery, then delete the worktree and the branch.

## Batching

One prompt, one PR, one CI run for related work in the same area.

- Each part stays independently gateable: its own files, its own tests, and its own `### Part N` heading. If one part keeps failing CI, move it to its own prompt so it does not hold the rest.
- Keep exploratory work, risky refactors, and anything whose acceptance is unknown out of the batch. A large prompt that re-runs three times costs more CI minutes and tokens than three prompts that pass once.
- Link a short brief instead of a monolith of about 15k characters. Put precision in file paths, acceptance, and test names.

## Cost

- Check the model list before pinning: `cursor-agent models`. If a pick returns "not included in your weekly usage", switch to the highest available Grok tier (e.g. `grok-4.7-xhigh`) instead of retrying other vendor models.
- Default the coding model to `auto`. Pin a stronger model only for novel or security-sensitive work where `auto` would fail and force a re-run.
- Cut fix rounds in the prompt: name the files, the acceptance check, and the tests so the first pass can land.
- Measure CI minutes and tokens per prompt. Revisit batch size when those numbers drift.

## Fail-closed CI

Merge when every check is green. The escape hatch below is only for a known infra class, and only after retries.

1. List jobs and use `databaseId` as the job id. The job number in the Actions URL returns 404 from the jobs API.

   `gh run view <run-id> --json jobs --jq '.jobs[] | {name,conclusion,databaseId}'`

2. Read the failed job log. `gh` fills `{owner}` and `{repo}` from the current repository.

   `gh api "repos/{owner}/{repo}/actions/jobs/<job-id>/logs" --allow-escape-sequences`

3. Test, lint, build, or behavior failures are product failures. Fix in the worktree, or split that part out, then push. Leave the PR unmerged while that check is red.
4. Infra class: Docker Hub auth or rate limiting while starting a pinned image (for example `postgres:17-alpine`) during `Initialize containers`. The log includes `authentication required` or `failed to fetch oauth token`.
5. Retry the failed jobs: `gh run rerun <run-id> --failed`. After two retries that show the same infra error and no product failure, squash-merge only if local gates passed and every other check is green. Comment on the PR with the job name, the error class, and the retry count.
6. Stop the class from recurring. Keep the image pinned, and pull it through a mirror or an authenticated registry so startup does not depend on anonymous Docker Hub.

## Prompt boilerplate

Put this block in every prompt. Replace `BRANCH` and `OPERATOR_CHECKOUT`.

```text
**WORKSPACE.** This is a ready git worktree. Branch BRANCH is already checked
out in the current directory. Work only here. Do not cd into or edit
OPERATOR_CHECKOUT (the operator checkout). Touching it breaks the harness.
Do not git commit, push, or create branches. Leave edits in the working tree.
The harness runs the gates, commits, and pushes. Prove the work with
`git diff --stat`.

**RULES.** Stop at the PR. Do not merge, deploy, SSH, or restart services.
No em dashes (U+2014) in added lines. Do not print or commit secrets.
If a gate rewrites qa/screenshots PNGs, restore them to the base branch
before you finish. At most 5 tries to get tests green and 3 refinement
passes, then open a draft PR that lists what still fails.
```

## Idempotent re-import keys

When an import keys a draft on a stable external id (usually a slug), append
a short hash of the inputs that change: `<slug>:<8 hex chars>`. Identical
inputs keep that id. If the inputs change and the id does not, the import
silently no-ops.

## Pitfalls

- Read every CI check yourself before merge or deploy. A green preview is not a green test suite.
- Frontend gates rewrite `qa/screenshots` PNGs. Restore tracked files to the base (`git checkout <base> -- qa/screenshots`) and drop untracked PNGs in that directory before any commit, including the harness commit.
- The runner stores worktrees in its run directory. After merge, delete that worktree and the branch.
- One prompt at a time per repo. Parallel prompts across different repos are fine.
- Record each delivery: PR number, squash SHA, deploy ref, and live proof (health plus the selector you checked).
