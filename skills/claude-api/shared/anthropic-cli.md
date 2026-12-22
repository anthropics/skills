# Anthropic CLI (`ant`)

The `ant` CLI exposes every Claude API resource as a shell subcommand. Compared to `curl`: request bodies are built from typed flags or YAML on stdin instead of hand-written JSON, `@path` inlines file contents into stdin bodies and structured flag values, `--transform` extracts fields with a GJSON path (no `jq`), list endpoints auto-paginate (cap total results with `--max-items N`; `--limit` only sets the server page size), and the `beta:` prefix auto-sets the right `anthropic-beta` header.

## When to use the CLI vs the SDK

**CLI for the control plane, SDK for the data plane.** Agents and environments are relatively static resources you define, configure, and debug with `ant` - keep them as files in your repo, sync them with `ant apply` (by hand or from CI), inspect from a terminal. Sessions are dynamic and driven by your application through the SDK - create per task, stream events, react to tool calls, integrate into your product. Both hit the same API; the split is about where the call lives, not what's possible.

| | Control plane -> `ant` | Data plane -> SDK |
|---|---|---|
| Resources | agents, environments, skills, vaults, files | sessions, events |
| Cadence | Once per deploy / ad-hoc | Every task / every turn |
| Lives in | `agents/`, `environments/`, `claude-lock.json` in your repo + CI + terminal | Application code |
| Typical calls | `ant apply`, `list`, `retrieve`, `archive`, `--debug` | `sessions.create()`, `events.stream()`, `events.send()` |

## Install and auth

```sh
# Linux, WSL and macOS - latest release, no sudo. Run it again to upgrade; end with `sh -s X.Y.Z` to pin a version
curl -fsSL https://platform.claude.com/install/ant.sh | sh

# macOS with Homebrew
brew install anthropics/tap/ant

# Or from source (Go 1.26.11+)
go install github.com/anthropics/anthropic-cli/v2/cmd/ant@latest
```

**Auth** - the CLI resolves credentials in this order (first match wins): `ANTHROPIC_API_KEY` or `--api-key-stdin`, then `ANTHROPIC_AUTH_TOKEN` or `--auth-token-stdin`, then the profile named by `--profile` or `ANTHROPIC_PROFILE`, then Workload Identity Federation env vars, then the Claude Models on Google Cloud (Anthropic managed) settings, then the Claude Platform on AWS settings (both below), then `ANTHROPIC_FOUNDRY_API_KEY`, `ANTHROPIC_FOUNDRY_AUTH_TOKEN` or `--foundry-resource` for Microsoft Foundry (`ant` 2.6.0 or later; `ANTHROPIC_FOUNDRY_RESOURCE` alone doesn't select it), then `ANTHROPIC_BEDROCK_REGION` or `--bedrock-region` for Amazon Bedrock (`ant` 2.15.0 or later), then the active or default profile on disk. Override the host with `ANTHROPIC_BASE_URL` or `--base-url`. From `ant` 2.17.0, `--profile <name>` makes a request ignore `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN` and `ANTHROPIC_BASE_URL`, and fail if that profile doesn't exist or isn't logged in (unless `--api-key-stdin` or `--auth-token-stdin` passes a credential). With `ANTHROPIC_PROFILE`, the three variables still win. `ant beta:worker` ignores `--profile`. Current SDKs follow the same order without `ant`'s platform steps; Python before 2.0, TypeScript before 1.0 and PHP before 1.0 try the active profile before federation (TypeScript a `default` profile too).

- **API key**: set `ANTHROPIC_API_KEY` in the environment.
- **OAuth profile** (no static key to manage): `ant auth login` opens a browser, exchanges for a short-lived token, and stores a profile under `$ANTHROPIC_CONFIG_DIR` (default `~/.config/anthropic/` on Linux/macOS, `%APPDATA%\Anthropic` on Windows - `configs/<profile>.json` for settings, `credentials/<profile>.json` for tokens). Subsequent `ant` (and SDK) calls pick it up automatically - a bare `Anthropic()` client works after login, but scripts that read `ANTHROPIC_API_KEY` directly do not. Claude Code and the Claude Agent SDK honor the same profile resolution, unless `CLAUDE_CONFIG_DIR` is set and that directory has a profile of its own (`claude-code-` and eight characters). `ant auth status` shows which credential source and profile won (it reports status only - don't script against its exit code as a health check); `env -u ANTHROPIC_BASE_URL ant auth logout` deletes the active profile's tokens (`--all` deletes every profile). From `ant` 2.9.0 it also revokes them, at the profile's saved `base_url` or else at `ANTHROPIC_BASE_URL`, so without `env -u` a proxy or gateway named there gets the tokens. PowerShell has no `env`: run `$env:ANTHROPIC_BASE_URL = $null; ant auth logout` in a new window, since it clears the variable there. With Claude Code's Bash sandbox on, a sandboxed call can't save a renewed token, and the user may then have to sign in again: once the `expires` time in `ant auth status` has passed, have the user type `! ant models list` first (`!` runs it outside the sandbox). On a remote host without a browser, `ant auth login --no-browser` prints the authorize URL and accepts the code back in the terminal.
- **Non-interactive workloads** (CI, servers, containers): interactive login is for development on your own machine - use Workload Identity Federation instead (see the authentication docs via `shared/live-sources.md`).
- **Claude Platform on AWS** (needs `ant` 1.42.0 or later, and a newer one for `ant apply`, given in its section below): set `AWS_REGION` and `ANTHROPIC_AWS_WORKSPACE_ID`, or pass `--aws-region` and `--aws-workspace-id`. Every command, `ant apply` included, then goes to the AWS gateway, SigV4-signed with whatever the AWS default credential chain finds (`AWS_PROFILE`, SSO, environment keys, a role). To use an API key generated in the AWS Console instead, set `ANTHROPIC_AWS_API_KEY` or pipe it to `--aws-api-key-stdin`. The workspace ID, `--aws-region` or an AWS API key selects AWS; `AWS_REGION` alone doesn't. `ant auth login` doesn't apply there. Unset `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN` and `ANTHROPIC_PROFILE`, leave out `--profile`, and set no federation variables, `ANTHROPIC_GOOGLE_CLOUD_PROJECT`, `ANTHROPIC_GOOGLE_CLOUD_WORKSPACE_ID` or `ANTHROPIC_GOOGLE_CLOUD_LOCATION`, since each outranks these settings, then confirm with `ant auth status` that AWS is the active credential. `--base-url` and `ANTHROPIC_BASE_URL` aren't used (`--aws-base-url` or `ANTHROPIC_AWS_BASE_URL` overrides the gateway URL), and `ant beta:worker` doesn't read these settings. Platform details: `shared/claude-platform-on-aws.md`.
- **Claude Models on Google Cloud (Anthropic managed)**: set `ANTHROPIC_GOOGLE_CLOUD_PROJECT` and `ANTHROPIC_GOOGLE_CLOUD_WORKSPACE_ID`, or pass `--google-cloud-project` and `--google-cloud-workspace-id`. `ant auth login` doesn't apply there, and other credentials can outrank these settings: follow `shared/google-cloud-anthropic-managed.md` -> `ant` CLI.
- **An SDK doesn't find the login, or finds an older one:** on Linux and macOS with `XDG_CONFIG_HOME` set, `ant` uses `$XDG_CONFIG_HOME/anthropic`, but the Python, Java, Ruby and PHP SDKs read `~/.config/anthropic/`. On Windows, the PHP SDK before 1.11.0 also reads a different folder from `ant`. A miss shows up as a 401 or a credential error. Have the user set `ANTHROPIC_CONFIG_DIR` to the `Config dir` in `ant auth status`.

> **The #1 auth trap:** a stale exported `ANTHROPIC_API_KEY` or `ANTHROPIC_AUTH_TOKEN` overrides every profile (from `ant` 2.17.0, all but one passed with `--profile`). `ant` says so in a note on stderr, and `ant auth status` shows which source won. To use the profile, **unset** the variable (per-command: `env -u ANTHROPIC_API_KEY -u ANTHROPIC_AUTH_TOKEN ant ...`) - an empty `ANTHROPIC_API_KEY=""` still wins its precedence slot and authenticates with an empty key.

**Named profiles** - an interactive-login token is bound to one organization and at most one workspace, and the API only shows resources belonging to that workspace. If an agent, session, or file you created "disappears", the usual cause is a token scoped to a different workspace than the one that created it (`ant auth status` shows the active workspace). Multi-workspace work means one profile per workspace:

```sh
ant auth login --profile <name>                  # creates the profile if it doesn't exist; org/workspace picker in browser
ant auth login --profile <name> --workspace-id wrkspc_01...   # bind directly, skip the picker
ant profile activate <name>                      # switch the default profile
ant --profile <name> models list                 # one-off; or: ANTHROPIC_PROFILE=<name> ant models list
ant profile list                                 # inspect
ant profile set workspace_id wrkspc_01... --profile <name>    # edit config keys (workspace_id, base_url, organization_id, ...)
```

`ant profile set` edits an existing profile's config - it never creates one, and it does **not** rebind already-issued credentials; run `ant auth login` again under that profile to mint a token for the new target. In current SDKs, pointing `ANTHROPIC_PROFILE` at a profile that doesn't exist is an error, not a fall-through (TypeScript before 1.0 and PHP before 1.0 skip it). From `ant` 2.17.0 it is an error there too, unless `ANTHROPIC_API_KEY` or `ANTHROPIC_AUTH_TOKEN` is set. Before that, `ant` skips the profile with no note and doesn't try the active one, so with no key, token, federation or platform settings the request goes out with no credential. When a federation rule needs a workspace ID and you use `ant`, set `workspace_id` in a federation profile and set `ANTHROPIC_PROFILE` to its name: without a profile, `ant` doesn't pass `ANTHROPIC_WORKSPACE_ID` into the exchange. Refresh tokens eventually hard-expire (they don't slide with use) - when a previously working profile starts failing auth, re-run `ant auth login` before debugging anything else (on the Ruby gem, first see `ruby/claude-api/README.md`).

**Scopes** - a profile's OAuth scope set is requested at login (`--scope`) and persists on the profile (`scope` is also a `profile set` config key; like other config edits, changing it requires a fresh `ant auth login` to take effect). Privileged scopes - e.g. `org:admin` for organization-administration endpoints - are **not** in the default scope set. `ant auth login --profile admin --admin --base-url https://api.anthropic.com` (`ant` 1.39.0 or later; the last flag keeps the login off a proxy or gateway named in `ANTHROPIC_BASE_URL`) adds `org:admin` to the scopes a login already requests, so other commands keep working (unless the profile already stores `org:admin` alone); `--scope "org:admin"` replaces them and asks for that scope alone, which can't call Claude. The server grants a privileged scope only if your role actually has it. Because the scope set rides on every token the profile mints, keep privileged work on a dedicated profile (`admin` vs `default`) and do day-to-day inference on the unprivileged one, switching with `--profile`/`ANTHROPIC_PROFILE`. If `ANTHROPIC_BASE_URL` names a proxy or gateway, keep the privileged token from reaching it: start each command on that profile with `env -u ANTHROPIC_BASE_URL`. An existing profile keeps the base URL of its first login, so after logging in also run `ant profile set base_url https://api.anthropic.com --profile admin`. A login that names a profile also makes it the active profile. Before a privileged login, run `ant profile list`, which marks the active profile with `*`. Afterwards, run `ant profile activate <profile>` with the marked profile, or with another profile from that list if none was marked or the privileged one was. Only if there is no other profile, run `env -u ANTHROPIC_BASE_URL ant auth logout --all`, which removes every profile and credential, so the privileged one doesn't stay active. If Claude Code's sandbox refuses one of these commands, ask the user to type it after `!`. `ant auth status` shows what the active token carries.

To hand the active credential to a subprocess or raw-HTTP script:

```sh
# Bare access token - for curl's Authorization header
curl https://api.anthropic.com/v1/messages \
  -H "Authorization: Bearer $(ant auth print-credentials --access-token)" \
  -H "anthropic-version: 2026-10-21" \
  -H "content-type: application/json" \
  -d '{"model": "claude-opus-5-6", "max_tokens": 1024, "messages": [{"role": "user", "content": "Hello"}]}'

# .env format - sets ANTHROPIC_AUTH_TOKEN (and ANTHROPIC_BASE_URL if the profile has one).
# Output is bare KEY=value (no `export`), so use `set -a` to auto-export for child processes:
set -a; eval "$(ant auth print-credentials --env)"; set +a
python my_script.py   # SDK picks up ANTHROPIC_AUTH_TOKEN
```

OAuth tokens go on `Authorization: Bearer` (not `x-api-key:`) - converting a raw curl/httpx script from an API key is a header change, not a key swap. The docs' curl example calls `/v1/messages` with this token and no OAuth beta header. The Python and TypeScript SDKs add `anthropic-beta: oauth-2025-04-20` when they use an OAuth or federation token, so if a raw HTTP call answers 401, try adding it. The token is short-lived and not auto-refreshed when passed via env var, so re-run `print-credentials` before it expires for long-running scripts (`print-credentials` itself refreshes the token if needed). If both `ANTHROPIC_API_KEY` and `ANTHROPIC_AUTH_TOKEN` are set, the API key wins over the token, so unset `ANTHROPIC_API_KEY` before `eval`ing the `--env` output.

**Foot-gun:** `ant auth print-credentials` with **no flags** prints the entire credentials JSON, not the bare token - putting that in an `Authorization` header yields an empty response or HTTP/2 protocol error. Always use `--access-token` for headers (it always reads the named/active profile; a set `ANTHROPIC_API_KEY` doesn't override credential printing).

## Command structure

```
ant <resource>[:<subresource>] <action> [flags]
```

Beta resources (agents, sessions, environments, deployments, vaults, memory stores) live under `beta:` - the CLI auto-sends the right `anthropic-beta` header, so don't pass it yourself unless overriding with `--beta <header>`. For self-hosted environments, `ant beta:worker poll/run` and `ant beta:environments:work stats/stop` drive and monitor the work queue - see `shared/managed-agents-self-hosted-sandboxes.md`.

```sh
ant models list
ant messages create --model claude-opus-5-6 --max-tokens 1024 --message '{role: user, content: "Hello"}'
ant beta:agents retrieve --agent-id agent_01...
ant beta:sessions:events list --session-id session_01...
```

`ant --help` lists resources; append `--help` to any subcommand for its flags.

## Global flags

| Flag | Purpose |
| --- | --- |
| `--format` | `auto` (default: indented JSON), `json`, `jsonl`, `yaml`, `pretty`, `raw`, `explore` (interactive TUI). In scripts, read lists and streams as `jsonl`: their `yaml` form changes in `ant` 2.17.0, to one YAML list. At a terminal with no `--format`, list and retrieve commands (and `stream` before 2.17.0) open `explore`, which on lists and streams ignores `--transform`, `-r` and `--max-items`. On a list, pass `--format json`. To see a live `stream`'s events as they arrive, pass `--format yaml` without `-r`. |
| `--transform` | GJSON path applied to the response. On list endpoints it applies to each item, or with `--format raw` to the whole page. |
| `-r`, `--raw-output` | If the transformed result is a string, print it without quotes (jq semantics). Pair with `--transform` for scalar capture. |
| `--max-items` | Cap total results returned from auto-paginating list endpoints (distinct from `--limit`, which is the server page size). |
| `--format-error` / `--transform-error` | Same as `--format`/`--transform`, applied to error responses. `-r` also unquotes a string picked with `--transform-error` (`ant` 2.7.0 or later). |
| `--base-url` | Override API host |
| `--debug` | Print HTTP requests and responses to stderr. `ant` redacts only a fixed list of request headers (`Authorization`, `X-Api-Key`, `Cookie` and a few others). Request and response bodies (prompts, uploaded files, vault secrets), response headers and other request headers (such as a token in `ANTHROPIC_CUSTOM_HEADERS`) print in full, so check the output before sharing it. |

## Output - `--transform` + `--format`

`--transform` takes a [GJSON path](https://github.com/tidwall/gjson/blob/master/SYNTAX.md). On list endpoints it runs **per item**, not on the envelope, except with `--format raw`.

```sh
ant beta:agents list --transform '{id,name,model}' --format jsonl
```

**Extract a scalar for shell use:** pair `--transform` with `-r` (`--raw-output` - prints strings unquoted, jq-style):

```sh
AGENT_ID=$(ant beta:agents create --name "My Agent" --model '{id: claude-sonnet-5-6}' \
  --transform id -r)
```

## Input - flags, stdin, `@file`

**Flags** - scalar fields map directly. Structured fields accept relaxed-YAML syntax (unquoted keys) or strict JSON. Repeatable flags build arrays (each `--tool`, `--event`, `--message` appends one element):

```sh
# a research agent needs the web; otherwise set both to false
ant beta:agents create \
  --name "Research Agent" \
  --model '{id: claude-opus-5-6}' \
  --tool '{type: agent_toolset_20260401, default_config: {permission_policy: {type: auto}}, configs: [{name: web_fetch, enabled: true}, {name: web_search, enabled: true}]}' \
  --tool '{type: custom, name: search_docs, description: Search the docs, input_schema: {type: object, properties: {query: {type: string}}}}'
```

**Stdin** - pass a full JSON or YAML body as a heredoc, a here-string (`<<<"$body"`, in bash and zsh) or `< file`, so it is ready when `ant` starts. Don't use output from a running command (`cmd | ant ...`, `ant ... < <(cmd)`): `ant` checks stdin once, waits at most 10 ms and doesn't read it at all if nothing has arrived by then. It then usually fails with a `Required flag` error if a required field is missing; otherwise it sends the request without the body and gives no warning, so a success doesn't show that the body arrived. To send a command's output, capture it first, with `&&` so that `ant` doesn't run if the command fails: `body=$(python3 gen.py) && ant ... <<<"$body"`. A here-string can put the body in a temp file, so when a required field holds a secret (`auth` on `beta:vaults:credentials create`), use `printf '%s' "$body" | ant ...` instead: if `ant` misses that body, it stops and sends nothing. If a body can hold text you don't control, escape a leading `@` in its strings (`\\@` in JSON), or `ant` sends the named local file (see `@file` references below).

The body is merged with flags. A flag wins over the same top-level scalar or array field (any flag **replaces** the stdin array entirely - it does not append). Set an object, such as `model` on `beta:agents create`, in the body or in flags, not both: which side wins can depend on the `ant` version. Quote the heredoc delimiter (`<<'YAML'`) to disable shell expansion inside the body:

```sh
ant beta:agents create <<'YAML'
name: Research Agent
model: claude-opus-5-6
system: |
  You are a research assistant. Cite sources for every claim.
tools:
  - type: agent_toolset_20260401
    default_config: {permission_policy: {type: auto}}
    configs:   # a research agent needs the web; otherwise set both to false
      - {name: web_fetch, enabled: true}
      - {name: web_search, enabled: true}
YAML
```

**`@file` references** - in a stdin body or a structured flag value, a string that starts with `@` is replaced by the contents of the file it names (quote it: `system: "@./prompt.txt"`). Binary files are auto-base64'd; force with `@file://` (text) or `@data://` (base64). In those two places, write a literal leading `@` as `\@`, unquoted or in single quotes. A stdin body can't load a file into some nullable strings inside an object, such as `agent.system` on `beta:sessions create`: the path is sent as text. Pass that object as a flag instead: `--agent '{type: agent_with_overrides, id: ..., system: "@./prompt.txt"}'`. On plain scalar flags `@path` is not reliable: some, such as `--system` on `beta:agents` and `--content` on `beta:memory-stores:memories`, send it as written. To load a file into one of those fields, set the field in a stdin body instead:

```sh
ant beta:agents create --name "Researcher" --model '{id: claude-sonnet-5-6}' <<'YAML'
system: "@./prompts/researcher.txt"
YAML

ant messages create --model claude-opus-5-6 --max-tokens 1024 \
  --message '{role: user, content: [
    {type: document, source: {type: base64, media_type: application/pdf, data: "@./scan.pdf"}},
    {type: text, text: "Extract the text from this scanned document."}
  ]}' \
  --transform 'content.#(type=="text").text' -r   # the first block can be thinking
```

Flags that natively take a file path (e.g. `--file` on `files upload`) accept a bare path without `@`.

## Version-controlled Managed Agents resources (`ant apply`)

This is the recommended flow for defining agents, environments, skills, memory stores, vaults and deployments: one file (or skill directory) per resource in your repo, synced with `ant apply` (needs `ant` 2.18.0 or later, because earlier versions can refuse to apply some agents and deployments - check `ant --version`). It prints a plan, creates or updates what differs, and records each resource's ID in `claude-lock.json`. See `shared/managed-agents-core.md` for the field reference, and the `ant apply` page in `shared/live-sources.md` for `--force`, `--prune`, `--lock-file`, renamed or deleted files and CI setup (written for a person at a terminal; the rules below still apply).

```
agents/summarizer.md          # YAML frontmatter = agent config, Markdown body = system prompt
environments/cloud.yaml       # the environment create body
skills/pr-summary/SKILL.md    # a skill is a directory with SKILL.md at its root
memory_stores/notes.yaml
vaults/team.yaml              # display_name (+ metadata) only - the container, never a credential
deployments/nightly.md        # frontmatter = deployment create body, Markdown body = the message that starts each run
claude-lock.json              # written by ant apply - commit it
```

```markdown
---
# agents/summarizer.md
name: Summarizer
model: claude-sonnet-5-6
tools:
  - type: agent_toolset_20260401
    default_config: {permission_policy: {type: auto}}
    configs:
      - {name: web_fetch, enabled: false}
      - {name: web_search, enabled: false}
---

You are a helpful assistant that writes concise summaries.
```

```yaml
# environments/cloud.yaml
name: summarizer-env
config: {type: cloud, networking: {type: limited, allow_package_managers: true}}
```

```sh
ant apply --dry-run -v agents/summarizer.md environments/cloud.yaml   # print the plan with every field, change nothing
ant apply agents/summarizer.md environments/cloud.yaml   # print the plan, then ask (y)es / (n)o / (d)etails - needs a terminal
ant apply   # later: reconcile every file claude-lock.json already tracks
```

- **Name the files you wrote; pass `.` or a directory only when the user asks for the whole tree.** A directory is walked to any depth and everything that looks like a resource is applied: any file that has a top-level `type:`, sits directly in `agents/`, `environments/`, `memory_stores/`, `vaults/` or `deployments/`, or has a filename that is or starts with `agent`, `environment`, `memory_store` or `deployment` (`agent.md`, `environment_staging.yaml`; the kind has to lead, so `staging-environment.yaml` is not recognized), plus any directory holding a `SKILL.md`. A filename never makes a vault: outside `vaults/`, a vault file needs `type: vault`. Claude Code plugins, conda (`environment.yml`) and Kubernetes (`deployments/`) use the same names, and a cloned repo can hold files its user never read.
- **Without a terminal (a coding agent's shell), `ant apply` prints the plan and exits; it applies only with `--yes`.** If you are a coding agent running this for a user, that flag is their approval, not yours: show them the dry-run plan and add `--yes` (or answer the prompt) only once they say go ahead. The plan also covers whatever `claude-lock.json` already tracks: if it would create or change anything you did not write, or a file you did not write sits at a path you need, stop and ask; never add `--force` or `--prune` on your own.
- **Reference other resources by path, not ID** (relative to the file that names it): `skills: [../skills/pr-summary]` on an agent; `agent: ../agents/summarizer.md` and `environment_id: ../environments/cloud.yaml` on a deployment. `ant apply` also applies whatever the files you pass reference, in dependency order, and fills in the IDs. For a resource these files don't manage, write its ID (`agent_01...`, `env_01...`); anything else is sent as written.
- **Commit `claude-lock.json`** (the first run writes it where you run the command - use the repo root). The next run uses it to update the same resources instead of creating duplicates. A resource created any other way (Console, `ant beta:agents create`, an SDK) cannot be adopted: a file describing it creates a second one.
- **To change a resource, edit its file and run `ant apply` again** (an agent gets a new version; whatever references it is updated in the same run). If it refuses a deployment that nobody edited, update `ant` to 2.18.0 or later: some older versions read the `async_tools` field in the deployment's response as an edit. From 2.18.0, it refuses a deployment that was paused or unpaused since its last apply, even if the server paused it after a failed run. That apply needs `--force`: each time, have the user check that nobody made other changes to their resources, and add the flag only once they say go ahead.
- **To change or reset a key inside a field, such as a toolset's `default_config` or the `permission_policy` inside it, write out the full value you want, even the default, rather than deleting the key or writing `{}`.** If you delete it, `ant apply` can report no change and keep the old value, and any other update to that resource can reset the key to its default without showing it in the plan. Deleting a `metadata` key does remove it.
- **CI in the user's own repository:** run from the directory that holds `claude-lock.json` (normally the repo root) and name the resource directories the project has, not `.` (a walk of `.` also applies look-alike files elsewhere in the repo): `ant apply --dry-run agents environments` on pull requests, `ant apply --yes agents environments` only on push to the default branch (there the merge is the approval), then commit `claude-lock.json`.
- **One directory per agent works too:** `agents/<agent-name>/agent.md` with `environment.yaml`, `vault.yaml` (`type: vault`) and `deployment-<name>.yaml` beside it. A file named for its kind alone takes the directory's name. Full layout: `shared/managed-agents-onboarding-from-url.md` §4.
- **Vaults are managed as containers only.** The file creates and renames the vault; credentials are added separately (`ant beta:vaults:credentials create`, or an SDK) and are never read or diffed. `vault_ids` on a deployment takes `vlt_...` IDs, not paths: apply the vault first, then copy its ID from `claude-lock.json`. Removing a vault with `--prune` archives it, which purges its secrets.
- **Not managed:** credentials, uploaded files, sessions.

**One-off provisioning** can still use `ant beta:agents create <<'YAML'` (see Input above) and `ant beta:agents update --agent-id ... --version N`; you keep track of the IDs yourself.

Start a session with the IDs from `claude-lock.json` (each `resources` key is the file's path as the plan prints it):

```sh
AGENT_ID=$(jq -r '.resources["./agents/summarizer.md"].id' claude-lock.json)
ENV_ID=$(jq -r '.resources["./environments/cloud.yaml"].id' claude-lock.json)
SID=$(ant beta:sessions create --agent "$AGENT_ID" --environment-id "$ENV_ID" --title "Task" --transform id -r)
ant beta:sessions:events send --session-id "$SID" \
  --event '{type: user.message, content: [{type: text, text: "Summarize X"}]}'
ant beta:sessions:events list --session-id "$SID" --transform 'content.0.text' -r --format json
```

To watch a session live, open the stream before you send: see "Interactive session loop" below.

### Attach a terminal to a session (`ant beta:sessions connect`)

`ant beta:sessions connect <session-id>` attaches your terminal to an existing session: it loads the transcript, follows it live, and lets you step in - send a message, interrupt, or allow/deny a tool call that is waiting for approval. Ctrl+C detaches; the session keeps running, and reconnecting reloads the full history. Read-only if the session is `terminated` or archived.

```sh
ant beta:sessions connect sesn_011CZkZAtmR3yMPDzynEDxu7          # terminal view
ant beta:sessions connect sesn_011CZkZAtmR3yMPDzynEDxu7 --web    # Console session viewer, served locally
```

| Key | Action |
|---|---|
| Enter | Send input as a `user.message` (Alt+Enter / Ctrl+J for a newline) |
| Esc | Interrupt the running agent (`user.interrupt`) |
| Ctrl+O | Toggle detail: tool inputs/results, token usage, status events (`--verbose` / `-v` starts expanded) |
| PgUp / PgDn | Scroll; scrolling up pauses following, End resumes |
| Ctrl+C (or Ctrl+D on empty input) | Detach |

When a call is waiting for approval (`always_ask`, or `auto` with no determination), the input line becomes **Allow tool call?** with **Yes** / **No** / **No, and tell the agent why** - the CLI sends `user.tool_confirmation`, with your typed reason as `deny_message`. In multiagent sessions the terminal view follows the primary thread only (which includes coordinator<->subagent messages).

`--web` serves the Console's session viewer from a local server on `127.0.0.1`, prints the URL, and opens the browser (`--no-browser` to skip). The URL works once, within two minutes (reloading that tab is fine; to open it elsewhere, run the command again). The page talks only to the local `ant` process, which makes the API calls, so credentials never leave the CLI; the server runs until Ctrl+C. Unlike the terminal view, the browser viewer follows every thread of a multiagent session.

Needs an interactive terminal (except `--web`) - for scripts use `ant beta:sessions:events stream` / `send`, below.

### Interactive session loop (stream-before-send)

`ant beta:sessions:events stream` only delivers events emitted *after* the stream opens - so open it **before** sending the kickoff to avoid missing early events. Use process substitution to hold the stream on a file descriptor, give it a moment to connect, send, then read (needs `ant` 2.14.1 or later and `jq`):

```sh
exec {stream}< <(ant beta:sessions:events stream --session-id "$SID" \
  --transform '{type,text:content.#(type=="text").text,err:error.message}' --format jsonl)
sleep 1  # ant prints nothing when the stream connects, so an event sent too soon can still be missed

ant beta:sessions:events send --session-id "$SID" > /dev/null <<'YAML'
events:
  - type: user.message
    content:
      - type: text
        text: Summarize the repo README
YAML

while IFS= read -r -u "$stream" event; do
  case $(jq -r .type <<<"$event") in
    session.status_idle|session.status_terminated) break ;;
    session.error) printf '\n[Error: %s]\n' "$(jq -r '.err // "unknown"' <<<"$event")" ;;  # keep reading: the session may retry
    agent.message) jq -r '.text // empty' <<<"$event" ;;
  esac
done
exec {stream}<&-
```

This works for interactive exploration and demos; it stops at `session.status_terminated` or the first `session.status_idle`, even one that is waiting on you (`stop_reason.type: requires_action`, such as a call paused for approval - answer it with `ant beta:sessions connect`). For application code that needs to react to `agent.tool_use` / `agent.custom_tool_use` events, reconnect after drops, or dedup against `events.list`, use the SDK - see `shared/managed-agents-client-patterns.md`.

## Scripting patterns

`--transform id -r` on a list endpoint emits one bare ID per line - compose with `xargs`, or use `--max-items N` to bound the result set without piping through `head`:

```sh
FIRST=$(ant beta:agents list --transform id -r --max-items 1)
ant beta:agents:versions list --agent-id "$FIRST" --transform '{version,created_at}' --format jsonl
```

Error shaping mirrors the success path. The method, URL and status go to stderr, and so does the message from `ant` 2.17.0 (before that, to stdout):

```sh
ant beta:agents retrieve --agent-id bogus --transform-error error.message -r
```

Shell completion: `ant '@completion' {zsh|bash|fish|pwsh}` (keep the quotes: without them, PowerShell treats `@completion` as a variable and drops it).

For the full, always-current reference (including per-endpoint flags), fetch the **Anthropic CLI** URL in `shared/live-sources.md`.
