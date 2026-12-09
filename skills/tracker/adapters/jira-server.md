# Adapter: JIRA Server / Data Center (self-hosted)

## Auth
Prefer `Authorization: Bearer <personal_access_token>` (Settings -> Personal
Access Tokens). Some installs use Basic (user:password) — probe Bearer first,
fall back to Basic if 401.

## Endpoints (REST API version depends on server version; v2 is common)
- Read:   `GET /rest/api/2/issue/<KEY>?fields=summary,status,assignee,description,comment`
- Comment:`POST /rest/api/2/issue/<KEY>/comment`  body `{"body": "<wiki markup>"}`
- Transitions list: `GET /rest/api/2/issue/<KEY>/transitions`
- Do transition: `POST /rest/api/2/issue/<KEY>/transitions` body `{"transition":{"id":"<id>"}}`
- Detect: `GET /rest/api/2/serverInfo` has `deploymentType` != "Cloud" (often
  "Server" or absent) and a `baseUrl` that is not `*.atlassian.net`.

## Body rendering: JIRA wiki markup (NOT markdown, NOT ADF)
- Heading:  `h2. Progress`
- Bullet:   `* item`  (single `*`)
- Bold:     `*text*`   Italic: `_text_`
- Inline code: `{{code}}`  Code block: `{code}...{code}`
- Link:     `[text|url]`
Convert the shared markdown template to this form before posting.

## State map
Same as Cloud: fetch transitions, match `to.name`/`to.status.name`. Server
installs frequently use "In Progress", "In Review", "Done" but names vary —
confirm on mismatch.

Close-transition quirk (verified live): some Server/DC workflows require a
`resolution` on close even though `transitions?expand=fields` reports zero
required fields. If the transition POST returns 400 with no field errors,
retry once with `"fields": {"resolution": {"name": "Done"}}`.

## Capabilities
rich_body: wiki | blocking_links: depends_on_version | reactions: no | work_log: yes
