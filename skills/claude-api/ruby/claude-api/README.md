# Claude API - Ruby

> **Note:** The Ruby SDK supports the Claude API. A tool runner is available in beta via `client.beta.messages.tool_runner()`. Agent SDK is not yet available for Ruby.

## Installation

```bash
gem install anthropic
```

## Client Initialization

> **Sign-in, through at least gem 2.22.0:** the client reads an `ant auth login` sign-in but never renews it. Once the `expires` time in `ant auth status` has passed, calls fail with a 401. The sign-in is still good, so don't switch to a key: `ant models list` renews it. In Claude Code, ask the user to type `! ant models list` at the prompt: with the Bash sandbox on, your own run can't save the new token, and the user may then have to sign in again. If that command fails, the user signs in again with `! ant auth login`. If the 401 continues, check whether `ant` and the gem read different folders (`XDG_CONFIG_HOME`, in `shared/anthropic-cli.md`).

```ruby
require "anthropic"

# Default - resolves credentials from the environment:
# ANTHROPIC_API_KEY, or ANTHROPIC_AUTH_TOKEN, or an `ant auth login` profile.
# Prefer this for local dev; don't hardcode a key.
client = Anthropic::Client.new

# Explicit API key (only when you must inject a specific key)
client = Anthropic::Client.new(api_key: "your-api-key")
```

A key that isn't scoped to one workspace must name one: pass `workspace_id: "wrkspc_..."` on each `create`.

---

## Basic Message Request

```ruby
message = client.messages.create(
  model: :"claude-opus-5-6",
  max_tokens: 16000,
  messages: [
    { role: "user", content: "What is the capital of France?" }
  ]
)
# content is an array of polymorphic block objects (TextBlock, ThinkingBlock,
# ToolUseBlock, ...). .type is a Symbol - compare with :text, not "text".
# .text raises NoMethodError on non-TextBlock entries.
message.content.each do |block|
  puts block.text if block.type == :text
end
```

---

## Extended Thinking

> **Fable / Mythos 5/5.1/5.2, Opus 4.6+, and Sonnet 4.6+:** Use adaptive thinking. `budget_tokens` is removed on Fable / Mythos 5/5.1/5.2, Opus 4.7+, and Sonnet 5+ (400 if sent); deprecated on Opus 4.6 and Sonnet 4.6.
> **Claude Opus 5.6, Claude Sonnet 5.6, Claude Opus 5.5:** thinking is always on - omit `thinking` (or send `{ type: "adaptive" }`, which is equivalent); `{ type: "disabled" }` returns a 400 at every effort, as does a thinking budget. Control depth with `output_config.effort` instead - the default is `medium` on these, where Claude Opus 5 defaults to `high`.
> **Claude Opus 5:** thinking is on by default - omitting `thinking:` runs adaptive (`{ type: "adaptive" }` is equivalent), unlike Opus 4.8/4.7 where omitting it meant no thinking. `{ type: "disabled" }` is accepted only at effort `high` or lower; pairing it with `xhigh`/`max` returns a 400.
> **Older models:** Use `thinking: { type: "enabled", budget_tokens: N }` (must be < `max_tokens`, min 1024).

```ruby
message = client.messages.create(
  model: :"claude-opus-5-6",
  max_tokens: 16000,
  thinking: { type: "adaptive" },
  messages: [{ role: "user", content: "Solve: 27 * 453" }]
)

message.content.each do |block|
  case block.type
  when :thinking then puts "Thinking: #{block.thinking}"
  when :text then puts "Response: #{block.text}"
  end
end
```

---

## Prompt Caching

`system_:` (trailing underscore - avoids shadowing `Kernel#system`) takes an array of text blocks; set `cache_control` on the last block. Plain hashes work via the `OrHash` type alias. For placement patterns and the silent-invalidator audit checklist, see `shared/prompt-caching.md`.

```ruby
message = client.messages.create(
  model: :"claude-opus-5-6",
  max_tokens: 16000,
  system_: [
    { type: "text", text: long_system_prompt, cache_control: { type: "ephemeral" } }
  ],
  messages: [{ role: "user", content: "Summarize the key points" }]
)
```

For 1-hour TTL: `cache_control: { type: "ephemeral", ttl: "1h" }`. There's also a top-level `cache_control:` on `messages.create` that auto-places on the last cacheable block.

Verify hits via `message.usage.cache_creation_input_tokens` / `message.usage.cache_read_input_tokens`.

---

## Stop Details

When `stop_reason` is `:refusal`, the response includes structured `stop_details`:

```ruby
if message.stop_reason == :refusal && message.stop_details
  puts "Category: #{message.stop_details.category}"     # e.g. :cyber, :bio, :reasoning_extraction, :frontier_llm, or nil - see docs for the full set
  puts "Explanation: #{message.stop_details.explanation}"
end
```

**Refusal fallbacks (Claude Fable 5.2) - opt in by default.** Fallbacks are opt-in: without them a refused request simply stops. New `claude-fable-5-2` code should include the server-side `fallbacks` parameter (beta header `server-side-fallback-2026-07-01`, `fallbacks: [{model: "claude-opus-4-8"}]` on the beta messages call) by default. On providers without server-side support, the SDK retries for you: leave out `fallbacks`, create the client with `middleware: [Anthropic::BetaRefusalFallbackMiddleware.new([{model: ...}])]` (that provider's model ID), and pass one `Anthropic::BetaFallbackState.new` per conversation as `request_options: {fallback_state: state}` on each `client.beta.messages` call. Full semantics in `shared/model-migration.md` -> Migrating to Claude Fable 5.1 -> `refusal` stop reason.

---

## Beta Features

`betas:` is only valid on `client.beta` methods, not the non-beta path.

### Task budgets

```ruby
response = client.beta.messages.create(
  model: :"claude-opus-5-6",
  max_tokens: 16000,
  output_config: { task_budget: { type: :tokens, total: 64_000 } },
  tools: [...],
  messages: [...],
  betas: ["task-budgets-2026-03-13"]
)
```

---

## Error Type

`APIStatusError` exposes a `.type` field for programmatic error classification:

```ruby
begin
  client.messages.create(...)
rescue Anthropic::Errors::APIStatusError => e
  puts e.type  # :rate_limit_error, :overloaded_error, etc.
end
```
