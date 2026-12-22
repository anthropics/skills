# Files API - Rust

Use `client.files()`, with no beta header.

```rust
use anthropic::Upload;
use anthropic::types::messages::{ContentBlockParam, DocumentBlockParam};

let upload = Upload::from_path("report.pdf").await?.content_type("application/pdf");
let file = client.files().upload(upload).await?;

let question = MessageParam::user([
    DocumentBlockParam::from_file_id(&file.id).into(),
    ContentBlockParam::text("Summarize this report."),
]);
let params = MessageCreateParams::new("claude-opus-5-6", [question], 16000);
println!("{}", client.messages().create(params).await?.text());
```

- To upload from memory, use `Upload::from_bytes(bytes, "report.pdf")`, with the same `content_type()` call. To refer to an image, use `ImageBlockParam::from_file_id`.
- To save a file that Claude created: `client.files().download(file_id).await?.save_to(path).await?`. This overwrites `path`, so choose it yourself instead of using the file's own name.
- The other methods are `list`, `retrieve_metadata` and `delete`.
