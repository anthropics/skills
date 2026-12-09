# Adapter: JIRA Cloud (`*.atlassian.net`)

## Auth
`Authorization: Basic base64(email:api_token)`. Requires both email and token.
Token from https://id.atlassian.com/manage-profile/security/api-tokens.

## Endpoints (REST v3 for issues, v2 for others)
- Read:   `GET /rest/api/3/issue/<KEY>?fields=summary,status,assignee,description,comment`
- Comment:`POST /rest/api/3/issue/<KEY>/comment`  body `{"body": <ADF>}`
- Transitions list: `GET /rest/api/3/issue/<KEY>/transitions`
- Do transition: `POST /rest/api/3/issue/<KEY>/transitions` body `{"transition":{"id":"<id>"}}`
- Detect: `GET /rest/api/2/serverInfo` returns `"deploymentType":"Cloud"`.

## Body rendering: Atlassian Document Format (ADF)
JIRA Cloud does NOT accept markdown or wiki markup. Comments must be ADF JSON:
```
{"type":"doc","version":1,"content":[
  {"type":"heading","attrs":{"level":2},"content":[{"type":"text","text":"Progress"}]},
  {"type":"bulletList","content":[
    {"type":"listItem","content":[{"type":"paragraph","content":[{"type":"text","text":"did the thing"}]}]}
  ]}
]}
```
Mapping: `## X` -> heading level 2; `- item` -> bulletList/listItem/paragraph;
plain line -> paragraph; `code` -> text with `marks:[{"type":"code"}]`;
`**bold**` -> mark `strong`; link -> text `type:"text"` with
`marks:[{"type":"link","attrs":{"href":...}}]`.

## State map (cache resolved IDs in .tracker.yml)
Cloud workflows are per-project; never hardcode. Fetch transitions, match by
`to.status.name` case-insensitively:
- in-progress -> "In Progress"
- in-review   -> "In Review" (fallback: "Review", or ask)
- done        -> "Done" (fallback: "Closed", "Resolved")

## Capabilities
rich_body: adf | blocking_links: yes | reactions: no | work_log: yes
