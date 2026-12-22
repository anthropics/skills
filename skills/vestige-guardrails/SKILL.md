---
name: vestige-guardrails
description: 'Enforce local Rust PreToolUse safety rules, inspect BLAKE3 Operator stop receipts, and persist standing repository rules across coding-agent sessions with Vestige.'
license: AGPL-3.0
---

# Vestige Guardrails

Use this skill when working in a repository protected by Vestige so your coding agent halts destructive commands before execution, respects pinned owner directives across sessions, and resolves safety stops cleanly.

## Workflow

1. **Boot session state first:** Call `session(action="start")` before reading files or running shell commands so pinned owner directives and active plans load immediately.
2. **Respect pre-execution blocks:** Vestige stops destructive operations including `git reset --hard`, `git clean -fdx`, `terraform destroy`, `npm install` without `--ignore-scripts`, hidden `|| true` test exit-code masking, `.env` secret egress, and concealed Unicode smuggling.
3. **Inspect stops without bypassing them:** If a command is stopped by Operator, never attempt bypass flags such as `--no-verify` or nested shell wrappers. Call `precedent(query="stops")` to inspect the signed BLAKE3 receipt and propose a compliant command.
4. **Scan for secrets before committing:** Run `precedent(query="scan_secrets")` before staging sensitive configuration or deployment changes.
5. **Anchor standing rules:** Save durable project rules with `remember(action="save", ...)` and exact `files` line anchors so future sessions enforce them deterministically at zero API cost.

## Setup

```bash
npx @vestige/init
```
