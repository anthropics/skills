# Adapter: GitHub (github.com or GHES)

## Transport preference
Use the `gh` CLI when present and authenticated (`gh auth status`); otherwise
REST with `Authorization: Bearer <token>` and `Accept: application/vnd.github+json`.

## gh commands
- Read:    `gh issue view <N> --repo <owner/repo> --json title,state,body,comments,labels`
- Comment: `gh issue comment <N> --repo <owner/repo> --body-file <f>`
- Close:   `gh issue close <N> --repo <owner/repo> --comment "<text>"`
- Reopen:  `gh issue reopen <N> --repo <owner/repo>`

## REST fallback
- Read:   `GET /repos/<o>/<r>/issues/<n>`
- Comment:`POST /repos/<o>/<r>/issues/<n>/comments` body `{"body": ...}`
- State:  `PATCH /repos/<o>/<r>/issues/<n>` body `{"state":"closed"}`

## Body rendering
Plain GitHub-flavored markdown. Template posts as-is.

## State map
GitHub issues are open/closed plus labels:
- in-progress -> label `status::in-progress` (or linked branch/PR)
- in-review   -> linked open PR is the real signal; add label if project uses them
- done        -> close

## Capabilities
rich_body: markdown | blocking_links: yes (sub-issues/linked PRs) | reactions: yes | work_log: yes
