# Streaming - Rust

Call `accumulate()` before `.await` so that the stream also builds the final message.

```rust
use std::io::Write;

let params = params.max_tokens(64000);
let mut stream = client.messages().create_stream(params).accumulate().await?;
while let Some(event) = stream.try_next().await? {
    if let Some(text) = event.text_delta() {
        print!("{text}");
        std::io::stdout().flush()?;
    }
}
let message = stream.final_message().await?;
println!("\n{} output tokens", message.usage.output_tokens);
```

- If you only need the complete message, skip the loop and call `final_message()`.
- Stream when `max_tokens` is above 21,333: with the default timeout, `create()` fails before sending.
- The SDK doesn't retry a stream after it starts. An API error in the middle of one is `anthropic::StreamError::Event`, which has `kind()`.
