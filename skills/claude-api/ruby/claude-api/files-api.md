# Files API - Ruby

> **Out of beta.** Use `client.files` with no beta header. This needs SDK 1.64.0 or later. `shared/beta-header-migration.md` says how to move older code off `files-api-2025-04-14`.

```ruby
require "pathname"

file = client.files.upload(
  file: Anthropic::FilePart.new(Pathname("report.pdf"), content_type: "application/pdf")
)

message = client.messages.create(
  model: :"claude-opus-5-6",
  max_tokens: 16000,
  messages: [{
    role: "user",
    content: [
      { type: "document", source: { type: "file", file_id: file.id } }, # type: "image" for an image
      { type: "text", text: "Summarize this document." }
    ]
  }]
)
```

A plain `String` is uploaded as the file's contents, not opened as a path. For content already in memory, use `Anthropic::FilePart.new(content, filename: "notes.txt", content_type: "text/plain")`.

Save a file that Claude generated with `File.binwrite(path, client.files.download(file_id).read)`. Choose `path` yourself instead of using the file's own name. The other methods are `list` (with `auto_paging_each`), `retrieve_metadata` and `delete`.
