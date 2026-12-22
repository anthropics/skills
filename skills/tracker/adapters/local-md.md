# Adapter: Local markdown (`.tracker/issues/`)

For repos with no hosted tracker. Tickets are files; no network, no token.

## Layout
- Ticket: `.tracker/issues/<KEY>.md` — frontmatter (`status`, `assignee`) + body.
- Comments: appended under a `## Comments` heading with `### <date> <author>`.
- Work log: `.tracker/<KEY>.md` (same as every backend).

## Operations
- Read: cat the ticket file.
- Comment: append to `## Comments`.
- Transition: edit the `status:` frontmatter field. Show the diff line before
  writing.

## Body rendering
Plain markdown, as-is.

## State map
Free-form; default vocabulary: `todo`, `in-progress`, `in-review`, `done`.
Match the human's words to these.

## Capabilities
rich_body: markdown | blocking_links: text refs only | reactions: no | work_log: yes
