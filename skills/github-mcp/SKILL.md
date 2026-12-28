---
name: github-mcp
description: >
  Configure and use the official GitHub MCP server in Claude Code. Use it to
  list repositories, read files, create issues and pull requests, push commits,
  and manage GitHub resources without leaving the conversation.
---

# GitHub MCP skill

Use this skill before asking Claude Code to do anything with GitHub through the
Model Context Protocol (MCP). It walks you through setting up the official
`github-mcp-server`, authenticating with a personal access token, and using it
safely.

## What the GitHub MCP server does

The [`github-mcp-server`](https://github.com/github/github-mcp-server) exposes
GitHub's REST and GraphQL APIs as MCP tools that Claude Code can call. With it,
Claude Code can (depending on your token's scopes):

- List your repositories and organizations
- Read file contents and directory trees from any repo
- Create, edit, and delete issues and pull requests
- Create branches, commit changes, and push to remotes
- Search code, issues, and pull requests
- Manage repository settings, labels, and milestones

## Prerequisites

1. **Claude Code** installed and working.
2. A **GitHub personal access token (classic)** with at least these scopes:
   - `repo` (full control of private/public repositories)
   - `workflow` (if you need to interact with GitHub Actions)
3. The token value available as an environment variable named `GITHUB_TOKEN`.

## Step 1 — Create a GitHub token

1. Go to https://github.com/settings/tokens/new
2. Give it a name such as `claude-code-mcp`.
3. Select scopes: at minimum `repo` (and `workflow` if you use Actions).
4. Generate the token and copy it — you won't be able to see it again.

## Step 2 — Export the token

Add it to your shell profile so Claude Code can read it:

```bash
# ~/.bashrc, ~/.zshrc, or equivalent
export GITHUB_TOKEN=ghp_yourtokenhere
```

Then reload your shell:

```bash
source ~/.bashrc   # or ~/.zshrc
```

Verify it's set:

```bash
echo "$GITHUB_TOKEN" | head -c 4; echo   # should print ghp_
```

## Step 3 — Configure the MCP server

Create or edit `~/.claude/.mcp.json` and add the `github` server:

```json
{
  "servers": {
    "github": {
      "command": "npx",
      "args": ["github-mcp-server@latest"],
      "env": {
        "GITHUB_TOKEN": "${GITHUB_TOKEN}"
      }
    }
  }
}
```

## Step 4 — Enable the server in settings

Open `~/.claude/settings.json` and add `"github"` to `enabledMcpjsonServers`:

```json
{
  "enabledMcpjsonServers": ["github"]
}
```

If you already have other servers enabled, add `github` to the existing list:

```json
{
  "enabledMcpjsonServers": ["filesystem", "github"]
}
```

Save the file. Claude Code will pick up the change on the next turn.

## Step 5 — Verify it works

Ask Claude Code to list your repositories:

> "List my GitHub repositories using the GitHub MCP server."

If it returns a list of repos, the MCP is connected and authenticated.

## Using the GitHub MCP in Claude Code

Once connected, you can ask Claude Code to do GitHub work in natural language:

- "List the repositories in the `anthropics` organization."
- "Read the file `README.md` from `owner/repo`."
- "Create a new branch called `fix-typo` in `owner/repo`."
- "Commit this change and push it to `origin/fix-typo`."
- "Open a pull request from `fix-typo` to `main`."
- "Search for issues labeled `bug` in `owner/repo`."
- "Show me the last 10 commits on `main`."

Claude Code will call the MCP tools behind the scenes. You don't need to know the exact tool names — just describe what you want to do.

## Security

- **Never commit your `GITHUB_TOKEN` to a repository.** It is a secret.
- The token is referenced via `${GITHUB_TOKEN}` in `.mcp.json`, so the value stays in your environment, not in the config file.
- Use a token with the minimum scopes you need. If you only need to read public repos, `public_repo` is enough.
- Rotate the token periodically at https://github.com/settings/tokens.

## Troubleshooting

| Problem | Likely cause | Fix |
|---------|--------------|-----|
| `GITHUB_TOKEN` not found | Token not exported or wrong shell | Run `echo "$GITHUB_TOKEN"`; add `export` to your profile and restart Claude Code |
| MCP server not listed | Not enabled in `settings.json` | Add `"github"` to `enabledMcpjsonServers` |
| `npx: command not found` | Node.js not installed | Install Node.js, then re-run |
| Permission denied on repo | Token lacks `repo` scope | Regenerate token with `repo` scope at github.com/settings/tokens |
| Server crashes on start | `github-mcp-server@latest` not reachable | Ensure you have internet access; try `npx github-mcp-server@latest` manually |

## Learn more

- Official server: https://github.com/github/github-mcp-server
- Claude Code MCP docs: https://docs.anthropic.com/claude-code/mcp
- GitHub token scopes: https://docs.github.com/en/authentication/keeping-your-account-and-data-secure/managing-your-personal-access-tokens
