---
name: tracker
description: Use when the user asks to read, check the status of, summarize, update, comment on, or transition an issue or ticket (JIRA, GitLab, GitHub, or local markdown), or asks to post progress from the current session or recent work to a tracker.
license: Complete terms in LICENSE.txt
---

# Universal Tracker

One workflow for every issue tracker. The backend is chosen by configuration,
never by the wording of the request: "update the JIRA", "update the ticket" and
"post progress to GitLab" run the same flow through different adapters.

## Setup check (first step, every session)

Run `scripts/tracker.sh config`. It prints the resolved backend, URL, project
and where each value came from (env, `.tracker.yml`, or
`~/.config/tracker/credentials`).

If anything is missing, ask the human for the tracker URL and a token (and for
JIRA Cloud, the account email). Then run:

```
scripts/tracker.sh setup <url> <token> [email]
```

`setup` probes the URL, detects the backend (jira-cloud, jira-server, gitlab,
github, local-md), writes credentials to `~/.config/tracker/credentials`
(chmod 600, never in the repo), writes non-secret binding (backend, project
key) to `.tracker.yml`, and smoke-tests by reading one ticket if a key is
available.

## Work log (cross-session memory)

Each ticket has a running log at `.tracker/<KEY>.md` (gitignored by default).
Whenever work on a ticket happens in a session — code changed, decisions made,
blockers hit, next steps planned — append a dated entry:

```
scripts/tracker.sh log <KEY> <<'EOF'
- <factual one-liner, with commit/PR refs where available>
EOF
```

Append entries as work happens, not retroactively from memory.

## Flows

### Read ("what's the status of PROJ-123")

`scripts/tracker.sh get <KEY>` -> render title, status, assignee, description
summary and recent comments as markdown. Never mutates. No confirmation needed.

### Update ("update the ticket with what we did")

1. `scripts/tracker.sh get <KEY>` — current state and last comments.
2. Read `.tracker/<KEY>.md` — the work log.
3. Compose the update from `templates/progress-update.md`. Diff against the
   last posted update (the last `posted:` marker in the log): report only what
   is new since then.
4. Show the human the exact composed text. Post only after they agree.
5. `scripts/tracker.sh comment <KEY> <file>` then append a `posted: <date>`
   marker line to the log.

If the work log is empty, offer to reconstruct entries from this session's
git history (`git log --since`, branch name, PR) and show the reconstruction
for approval before posting anything.

### Transition ("move it to In Review")

1. `scripts/tracker.sh transitions <KEY>` — legal transitions for this backend.
2. Map the human's words (in-progress / in-review / done) to a real transition
   via the adapter's state map; if ambiguous, show the options.
3. Show `current -> target` and the exact call; confirm; fire; re-read to
   verify.

## Rules

- Reads never need confirmation. Every mutation (comment, transition, field
  edit) shows the exact payload and requires an explicit yes.
- Default mutation is a comment. Never rewrite a description unless explicitly
  asked.
- On 401/403: stop, name which credential failed, do not retry with guesses.
- Tokens never appear in logs, comments, command output, or the repo.

## Adapters

Load `adapters/<backend>.md` for the resolved backend. Each adapter defines
auth, endpoints, body rendering, state map, and capabilities. Adding a tracker
means adding one adapter file; nothing else changes.
