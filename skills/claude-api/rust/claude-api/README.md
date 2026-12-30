# Claude API - Rust

> **Note:** The Rust SDK is in beta, so a minor release (0.1 to 0.2) can change its interface. For anything not shown in these Rust pages, such as timeouts, fetch `https://platform.claude.com/docs/en/cli-sdks-libraries/sdks/rust.md`. Once the crate is installed, its source is under `~/.cargo/registry/src/`: `api.md` lists every method, and `examples/` has complete programs.

The SDK lacks some helpers that the rest of this skill recommends:

| Not in the Rust SDK | Use instead |
|---|---|
| Tool runner | The manual loop in `rust/claude-api/tool-use.md` |
| Refusal fallback middleware | Server-side `fallbacks` (below). On a platform without it, retry on the fallback model yourself |
| MCP helpers | The MCP connector, or declare the server's tools as your own |

## Installation

Requires Rust 1.94.1 or later and a C compiler. The SDK is async only.

```bash
cargo add anthropic
cargo add tokio --features macros,rt-multi-thread
```

For the Admin API, also run `cargo add anthropic --features admin`.

The official SDK starts at `anthropic` 0.1.0. Versions 0.0.x are a community crate with a different interface. If `cargo add` picks 0.0.x, the toolchain or the project's `rust-version` is too old: run `cargo remove anthropic`, and add it again once that is updated.

---

## Basic Message Request

```rust
use anthropic::Client;
use anthropic::types::messages::{MessageCreateParams, MessageParam};

#[tokio::main]
async fn main() -> anthropic::Result<()> {
    let client = Client::from_env()?;

    let params = MessageCreateParams::new(
        "claude-opus-5-6",
        [MessageParam::user("What is the capital of France?")],
        16000, // max_tokens
    );
    let message = client.messages().create(&params).await?;
    println!("{}", message.text());
    Ok(())
}
```

The other Rust examples use `client`, `params`, `message` and the imports from this program.

- Where this skill says to use a zero-argument client, use `Client::from_env()`. `Client::new(key)` takes an explicit key. Build one client and clone it.
- Each optional field has a setter of the same name, such as `params.system("Be brief.")`. Types with several required fields have `builder()` and `build()`. Struct literals don't compile.
- To pass an `Option` to the setter of a nullable field, import `anthropic::OptionExt` and call `.or_unset()` (`None` leaves the field out) or `.or_null()` (`None` sends `null`, which often clears a stored value).
- To continue a conversation: `params.add_message(message).add_message(MessageParam::user("..."))`. Don't add a reply that is empty, refused or cut off in a tool call.
- To count tokens: `client.messages().count_tokens(MessageCountTokensParams::from(&params))`.
- The SDK base64-encodes images and PDFs: `MessageParam::user([ImageBlockParam::from_bytes(bytes, Base64ImageSourceMediaType::Png).into(), ContentBlockParam::text("...")])`. For a PDF, use `DocumentBlockParam::from_pdf_bytes(bytes)`.
- Awaiting a `list()` call gives one page. To have the SDK fetch them all, call `.auto_pager()` instead of `.await`, and loop on `try_next().await?`.
- For tests, the SDK has a mock (`cargo add --dev anthropic --features test-util`). Create `let api = anthropic::transport::mock::MockHttpClient::new()`, queue a reply with `api.push_message(Message::mock("Hi"))`, and pass `api.client()` to your code.
- If your key isn't scoped to one workspace, set `.workspace_id("wrkspc_...")` on each request's params, or build the client with `anthropic::ClientBuilder::from_env().default_header("anthropic-workspace-id", id).build()?` (the Admin API refuses that header).

---

## Extended Thinking

For the settings each model accepts, see Thinking & Effort in `SKILL.md`.

```rust
use anthropic::types::messages::{
    ContentBlock, EffortLevel, OutputConfig, ThinkingConfigAdaptive, ThinkingDisplayMode,
};

let params = params
    .thinking(ThinkingConfigAdaptive::new().display(ThinkingDisplayMode::Summarized))
    .output_config(OutputConfig::new().effort(EffortLevel::High));
let message = client.messages().create(params).await?;

for block in &message.content {
    match block {
        ContentBlock::Thinking(block) => println!("Thinking: {}", block.thinking),
        ContentBlock::Text(block) => println!("Response: {}", block.text),
        _ => {} // always required: the API can add variants
    }
}
```

---

## Prompt Caching

For where to place breakpoints, see `shared/prompt-caching.md`.

```rust
use anthropic::types::messages::{CacheControl, TextBlockParam};

let system = TextBlockParam::new(long_system_prompt).cache_control(CacheControl::ephemeral());
let message = client.messages().create(params.system([system])).await?;
println!("Read from cache: {:?}", message.usage.cache_read_input_tokens);
```

`params.cache_control(CacheControl::ephemeral())` caches up to the last cacheable block. For a 1-hour TTL, pass `CacheControlEphemeral::new().ttl(CacheControlEphemeralTtl::OneHour)`.

---

## Stop Details

```rust
use anthropic::types::messages::StopReason;

match message.stop_reason {
    Some(StopReason::Refusal) => eprintln!("Refused: {:?}", message.stop_details),
    Some(StopReason::MaxTokens) => eprintln!("Cut off: raise max_tokens"),
    _ => println!("{}", message.text()),
}
```

---

## Beta Features

`client.beta().messages()` takes the types in `anthropic::types::beta::messages`. Most have a `Beta` prefix, but `MessageCreateParams` doesn't, so import it from there instead of `types::messages`. Setting a beta field doesn't add its header: call `add_beta()`.

### Refusal Fallbacks

```rust
use anthropic::types::beta::messages::{BetaFallbacksParam, BetaMessageParam, MessageCreateParams};

let params = MessageCreateParams::new("claude-opus-5-6", [BetaMessageParam::user("Hello")], 16000)
    .add_beta("server-side-fallback-2026-07-01")
    .fallbacks(BetaFallbacksParam::Default);
let message = client.beta().messages().create(params).await?;
```

Thinking and tool calls before a `fallback` block (`block.kind() == "fallback"`) came from the model that refused. Remove them from `message.content` before you call `tool_uses()` or `add_message()`, and keep the `fallback` block (`shared/model-migration.md` -> Echoing fallback turns back).

### Compaction

```rust
use anthropic::types::beta::messages::{
    BetaCompact20260112Edit, BetaContextManagementConfig, BetaMessageParam, MessageCreateParams,
};

let mut params = MessageCreateParams::new("claude-opus-5-6", [BetaMessageParam::user("Hello")], 16000)
    .add_beta("compact-2026-01-12")
    .context_management(BetaContextManagementConfig::new().add_edit(BetaCompact20260112Edit::new()));
let message = client.beta().messages().create(&params).await?;
params = params.add_message(message); // keeps compaction blocks, unlike message.text()
```

---

## Error Handling

The SDK retries failed requests itself. Match on the variant and `kind()`, never on the message text.

```rust
use anthropic::{ApiErrorKind, CallError};

match client.messages().create(params).await {
    Ok(message) => println!("{}", message.text()),
    Err(CallError::Api(error)) if error.kind() == ApiErrorKind::RateLimit => {
        eprintln!("Rate limited: {error}");
    }
    Err(CallError::Timeout(error)) => eprintln!("Timed out: {error}"),
    Err(error) => return Err(error.into()),
}
```

For a specific failure, check an API error's code, such as `error.error_code() == Some(&anthropic::error::ErrorCode::EnforcedSpendLimitReached)`.

---

## Cloud Platforms

Each supported platform has a Cargo feature and its own client in `anthropic::platforms`. The docs page above lists them, and the crate's `src/platforms/<module>/mod.rs` shows each one's setup. For example, after `cargo add anthropic --features bedrock`, use `anthropic::platforms::bedrock_mantle::ClientBuilder::from_env().region("us-east-1").build()?`. Models on `bedrock-runtime` only, such as Claude Opus 5.6, need the `bedrock` module instead.

- Start from the platform's `Client::from_env()` or `ClientBuilder::from_env()`, which find the default AWS or Google credentials. `Client::builder()` doesn't look for any.
- For Claude 4.6 and earlier on Amazon Bedrock, there is no older Rust release to pin. Add `.header("anthropic-version", "bedrock-2023-05-31")` to the call (`"2023-06-01"` with `bedrock_mantle`).
