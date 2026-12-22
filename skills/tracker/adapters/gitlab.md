# Adapter: GitLab (gitlab.com or self-hosted)

## Transport preference
Use the `glab` CLI when present and authenticated (`glab auth status`);
otherwise REST with `PRIVATE-TOKEN: <token>` header.

## glab commands
- Read:    `glab issue view <N> --repo <group/proj>` (or `glab mr view`)
- Comment: `glab issue note <N> --repo <group/proj> -m "<markdown>"`
- State:   `glab issue update <N> --repo <group/proj> --state-event close|reopen`
- In-review equivalent: label or MR linkage; GitLab issues have only
  open/closed states — map "in-review" to adding a `status::in-review` label
  if the project uses workflow labels, else skip transition and say so.

## REST fallback
- Read:   `GET /api/v4/projects/<urlenc proj>/issues/<iid>`
- Comment:`POST /api/v4/projects/<id>/issues/<iid>/notes` body `{"body": ...}`
- Update: `PUT /api/v4/projects/<id>/issues/<iid>` body `{"state_event":"close"}`
- Detect: `GET /api/v4/version` (self-hosted) or URL host gitlab.com.

## Body rendering
Plain GitHub-flavored markdown. The shared template posts as-is.

## State map
- in-progress -> label `status::in-progress` or assignee set
- in-review   -> label `status::in-review` (or linked open MR)
- done        -> `--state-event close`

## Capabilities
rich_body: markdown | blocking_links: yes (related issues) | reactions: yes | work_log: yes
