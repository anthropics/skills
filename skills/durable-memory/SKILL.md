---
name: durable-memory
description: Give an agent persistent memory across sessions by storing notes, journals and state on Tessera decentralized storage. Use when the agent should remember things between runs, hand off context to a later session, or share state between machines.
license: MIT
---

# Durable memory on Tessera

Use Tessera as an agent-owned memory store: a reserved path namespace that you read at the start of a session and append to when something is worth keeping. Install the `tessera` CLI and have an account first — see the `tessera-storage` skill (install, `tessera signup --secrets-file ...`, readiness, top-up).

Everything here uses the CLI's plain commands; the helper script `scripts/tessera-memory.sh` only wraps them to save keystrokes.

## Layout

Pick one namespace per agent or persona, and never write outside it:

```
memory/<agent>/INDEX.md        # what is stored and where (start here)
memory/<agent>/journal.md      # append-only, newest at the bottom
memory/<agent>/notes/<topic>.md
memory/<agent>/handoff.md      # what the next session should know
```

## Session protocol

1. **Load.** Try to read `memory/<agent>/INDEX.md` and `memory/<agent>/handoff.md`:

   ```bash
   tessera download memory/<agent>/INDEX.md --out /tmp/mem-INDEX.md && cat /tmp/mem-INDEX.md
   ```

   If `download` fails with *not found*, this is the first session for this agent — start an `INDEX.md` saying what you plan to store.

2. **Search before writing.** `tessera find memory/<agent>/ --json` (add `--content` to search inside files) so you do not duplicate or contradict an earlier note.

3. **Write.** Upload a local file to a new path, or to the same path to keep the old copy as an earlier version:

   ```bash
   tessera upload /tmp/note.md --as memory/<agent>/notes/topic.md --json
   ```

   Use `tessera list memory/<agent>/ --json` and `tessera usage --json` to see what is already stored and how much space it takes. Earlier versions: `tessera versions <path> --json` (restore with `--restore <n>`).

4. **Save the handoff** before the session ends: rewrite `memory/<agent>/handoff.md` with what the next session must know, and update `INDEX.md`.

## Rules that keep memory useful

- **Append, do not lose.** Uploading to an existing path keeps the previous copy as a version, but the current copy is what a reader sees — never upload a shorter file that drops earlier facts unless you mean to replace it. Prefer a fresh dated note over rewriting history.
- **Dates in paths** (`notes/2026-12-19-topic.md`) keep `list` sortable and make cleanup easy.
- **Keep INDEX.md small** — it is loaded first every session. One line per note, with its path.
- **Delete with care.** `tessera delete <path> --yes` moves to trash (recoverable, still billed); `--purge` is permanent. `tessera trash list` shows trashed items. If the path has earlier versions, the newest earlier version becomes the current file after a delete (the deleted copy is in trash).
- **Watch the balance.** A funded account credits technical validation only once; `tessera status --json` (readiness) and `usage --json` tell you where the account stands. Top up with `tessera topup 5 --json` when transfers stop for insufficient balance.
- **One namespace per agent.** Two agents writing the same path overwrite each other's current version — keep `memory/<agent>/` separate.

## Helper script

`scripts/tessera-memory.sh` wraps the CLI (pass the namespace commands directly):

```bash
scripts/tessera-memory.sh read memory/my-agent/INDEX.md       # print a stored file
echo "note text" | scripts/tessera-memory.sh write memory/my-agent/notes/2026-12-19.md
scripts/tessera-memory.sh list memory/my-agent/               # JSON list
scripts/tessera-memory.sh search "keyword"                    # paths only; "keyword --content" searches content
```
