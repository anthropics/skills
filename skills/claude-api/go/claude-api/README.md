# Claude API - Go

> **Note:** The Go SDK supports the Claude API and beta tool use with `BetaToolRunner`. Agent SDK is not yet available for Go.

## Installation

```bash
go get github.com/anthropics/anthropic-sdk-go/v2
```

Other task pages: `batches.md` has message batches. `tool-use.md` has code execution results and generated files, Agent Skills, container reuse, programmatic tool calling, input examples and the MCP connector.

## Client Initialization

```go
import (
    "github.com/anthropics/anthropic-sdk-go/v2"
    "github.com/anthropics/anthropic-sdk-go/v2/option"
)

// Default - resolves credentials from the environment:
// ANTHROPIC_API_KEY, or ANTHROPIC_AUTH_TOKEN, or an `ant auth login` profile.
// Prefer this for local dev; don't hardcode a key.
client := anthropic.NewClient()

// Explicit API key (only when you must inject a specific key)
client := anthropic.NewClient(
    option.WithAPIKey("your-api-key"),
)

// Key not scoped to one workspace
client := anthropic.NewClient(option.WithHeader("anthropic-workspace-id", "wrkspc_..."))
```

---

## Model IDs

`anthropic.Model` is an alias for `string`, so pass the model as its plain id: `Model: "claude-opus-5-6"`. Default to Claude Opus 5.6 unless the user specifies otherwise; if they ask for Fable or the most powerful model, use `"claude-fable-5-2"`; if they ask for a cheaper tier, use the current generation - `"claude-sonnet-5-6"` or `"claude-haiku-5-5"` (see `shared/models.md` for the full resolution table).

The SDK also ships typed `anthropic.ModelClaude*` constants, but they lag model launches - a given SDK release may have constants only for previous-generation models. Do not pick a model because it has a typed constant; the string id works for every model on every SDK version. Check the SDK release notes before assuming a typed constant exists for a current model.

---

## Basic Message Request

```go
response, err := client.Messages.New(context.Background(), anthropic.MessageNewParams{
    Model:     "claude-opus-5-6",
    MaxTokens: 16000,
    Messages: []anthropic.MessageParam{
        anthropic.NewUserMessage(anthropic.NewTextBlock("What is the capital of France?")),
    },
})
if err != nil {
    log.Fatal(err)
}
for _, block := range response.Content {
    switch variant := block.AsAny().(type) {
    case anthropic.TextBlock:
        fmt.Println(variant.Text)
    }
}
```

---

## Thinking

Enable Claude's internal reasoning by setting `Thinking` in `MessageNewParams`. The response will contain `ThinkingBlock` content before the final `TextBlock`.

**Adaptive thinking is the recommended mode for Claude 4.6+ models.** Claude decides dynamically when and how much to think. Combine with the `effort` parameter for cost-quality control.

Derived from `anthropic-sdk-go/message.go` (`ThinkingConfigParamUnion`, `ThinkingConfigAdaptiveParam`).

```go
// There is no ThinkingConfigParamOfAdaptive helper - construct the union
// struct-literal directly and take the address of the variant.
// display opt-in: default is omitted (empty thinking text) on Fable 5/5.1/5.2, Mythos 5/5.1/5.2, Opus 4.7+, and Sonnet 5+
adaptive := anthropic.ThinkingConfigAdaptiveParam{Display: anthropic.ThinkingConfigAdaptiveDisplaySummarized}
params := anthropic.MessageNewParams{
    Model:     "claude-opus-5-6",
    MaxTokens: 16000,
    Thinking:  anthropic.ThinkingConfigParamUnion{OfAdaptive: &adaptive},
    Messages: []anthropic.MessageParam{
        anthropic.NewUserMessage(anthropic.NewTextBlock("How many r's in strawberry?")),
    },
}

resp, err := client.Messages.New(context.Background(), params)
if err != nil {
    log.Fatal(err)
}

// ThinkingBlock(s) precede TextBlock in content
for _, block := range resp.Content {
    switch b := block.AsAny().(type) {
    case anthropic.ThinkingBlock:
        fmt.Println("[thinking]", b.Thinking)
    case anthropic.TextBlock:
        fmt.Println(b.Text)
    }
}
```

> **Fable / Mythos 5/5.1/5.2, Opus 4.6+, and Sonnet 4.6+:** Use adaptive thinking (above). `ThinkingConfigParamOfEnabled(budgetTokens)` is removed on Fable / Mythos 5/5.1/5.2, Opus 4.7+, and Sonnet 5+ (400 if sent); deprecated on Opus 4.6 and Sonnet 4.6.
> **Claude Opus 5.6, Claude Sonnet 5.6, Claude Opus 5.5:** thinking is always on - leave `Thinking` unset (or send the adaptive union, which is equivalent); `OfDisabled` returns a 400 at every effort, as does `ThinkingConfigParamOfEnabled`. Control depth with `Effort` under `OutputConfig` instead - the default is `medium` on these, where Claude Opus 5 defaults to `high`.
> **Claude Opus 5:** thinking is on by default - leaving `Thinking` unset runs adaptive (the adaptive union is equivalent), unlike Opus 4.8/4.7 where leaving it unset meant no thinking.
> **Older models:** Use `anthropic.ThinkingConfigParamOfEnabled(N)` (budget must be < `MaxTokens`, min 1024).

To disable: `anthropic.ThinkingConfigParamUnion{OfDisabled: &anthropic.ThinkingConfigDisabledParam{}}`. On Claude Opus 5 that is accepted only at effort `high` or lower - pairing it with `xhigh`/`max` returns a 400; on Claude Opus 5.6, Claude Sonnet 5.6, and Claude Opus 5.5 it returns a 400 at every effort (lower `Effort` instead).

---

## Prompt Caching

`System` is `[]TextBlockParam`; set `CacheControl` on the last block to cache tools + system together. For placement patterns and the silent-invalidator audit checklist, see `shared/prompt-caching.md`.

```go
System: []anthropic.TextBlockParam{{
    Text:         longSystemPrompt,
    CacheControl: anthropic.NewCacheControlEphemeralParam(), // default 5m TTL
}},
```

For 1-hour TTL: `anthropic.CacheControlEphemeralParam{TTL: anthropic.CacheControlEphemeralTTLTTL1h}`. There's also a top-level `CacheControl` on `MessageNewParams` that auto-places on the last cacheable block.

Verify hits via `resp.Usage.CacheCreationInputTokens` / `resp.Usage.CacheReadInputTokens`.

**Cache diagnostics:** send `Diagnostics` on every turn. `DiagnosticsParam{}` sends nothing, so the first turn needs an explicit null:

```go
Diagnostics: anthropic.DiagnosticsParam{PreviousMessageID: param.Null[string]()},          // first turn; param is .../v2/packages/param
Diagnostics: anthropic.DiagnosticsParam{PreviousMessageID: anthropic.String(previous.ID)}, // later turns
```

---

## Stop Details

When `StopReason` is `anthropic.StopReasonRefusal`, the response includes structured `StopDetails`:

```go
if resp.StopReason == anthropic.StopReasonRefusal {
    fmt.Println("Category:", resp.StopDetails.Category)     // e.g. "cyber", "bio", "reasoning_extraction", "frontier_llm", or "" - see docs for the full set
    fmt.Println("Explanation:", resp.StopDetails.Explanation)
}
```

**Refusal fallbacks (Claude Fable 5.2) - opt in by default.** Fallbacks are opt-in: without them a refused request simply stops. In `claude-fable-5-2` code, include `Fallbacks: anthropic.BetaFallbacksParamUnion{OfBetaFallbackArray: []anthropic.BetaFallbackParam{{Model: anthropic.ModelClaudeOpus4_8}}}` plus the `anthropic.AnthropicBetaServerSideFallback2026_07_01` beta on `client.Beta.Messages.New` by default - a policy decline is re-served by the fallback model inside the same call. Documented only for the Claude API and Claude Models on Google Cloud (Anthropic managed). Elsewhere, register the client-side middleware: `option.WithMiddleware(betafallback.BetaRefusalFallbackMiddleware(...))` from `lib/betafallback`, with per-conversation state via `betafallback.WithBetaFallbackState(&betafallback.BetaFallbackState{})`. Full semantics (billing, sticky routing, streaming) and a runnable example: `shared/model-migration.md` -> Migrating to Claude Fable 5.1 -> `refusal` stop reason, and the Go SDK repo's `examples/` (fetch it from `shared/live-sources.md`).

With a `bedrock.With...` or `vertex.With...` option, pass the middleware to `anthropic.NewClient` **before** that option. After it, or on a single call, the middleware silently does nothing.

---

## PDF / Document Input

`NewDocumentBlock` generic helper accepts any source type. `MediaType`/`Type` are auto-set.

```go
b64 := base64.StdEncoding.EncodeToString(pdfBytes)

msg := anthropic.NewUserMessage(
    anthropic.NewDocumentBlock(anthropic.Base64PDFSourceParam{Data: b64}),
    anthropic.NewTextBlock("Summarize this document"),
)
```

Other sources: `URLPDFSourceParam{URL: "https://..."}`, `PlainTextSourceParam{Data: "..."}`.

---

## Context Editing / Compaction (Beta)

Use `Beta.Messages.New` with `ContextManagement` on `BetaMessageNewParams`. There is no `NewBetaAssistantMessage` - use `.ToParam()` for the round-trip.

```go
params := anthropic.BetaMessageNewParams{
    Model:     "claude-opus-5-6",
    MaxTokens: 16000,
    Betas:     []anthropic.AnthropicBeta{"compact-2026-01-12"},
    ContextManagement: anthropic.BetaContextManagementConfigParam{
        Edits: []anthropic.BetaContextManagementConfigEditUnionParam{
            {OfCompact20260112: &anthropic.BetaCompact20260112EditParam{}},
        },
    },
    Messages: []anthropic.BetaMessageParam{ /* ... */ },
}

resp, err := client.Beta.Messages.New(ctx, params)
if err != nil {
    log.Fatal(err)
}

// Round-trip: append response to history via .ToParam()
params.Messages = append(params.Messages, resp.ToParam())

// Don't show or log the summary: it can hold secrets
for _, block := range resp.Content {
    if _, ok := block.AsAny().(anthropic.BetaCompactionBlock); ok {
        fmt.Println("compaction block")
    }
}
```

Other edit types: `BetaClearToolUses20250919EditParam`, `BetaClearThinking20251015EditParam` - these need `Betas: []anthropic.AnthropicBeta{"context-management-2025-06-27"}`, not `compact-2026-01-12`.

**Clearing old tool results** (beta `anthropic.AnthropicBetaContextManagement2025_06_27`). `Keep` and `ClearAtLeast` are plain structs; `Trigger` is a union:

```go
ContextManagement: anthropic.BetaContextManagementConfigParam{
    Edits: []anthropic.BetaContextManagementConfigEditUnionParam{
        {OfClearToolUses20250919: &anthropic.BetaClearToolUses20250919EditParam{
            Trigger:      anthropic.BetaClearToolUses20250919EditTriggerUnionParam{OfInputTokens: &anthropic.BetaInputTokensTriggerParam{Value: 30000}},
            Keep:         anthropic.BetaToolUsesKeepParam{Value: 3},
            ClearAtLeast: anthropic.BetaInputTokensClearAtLeastParam{Value: 5000},
        }},
    },
},
```

---

## Search Results (RAG with Citations)

Pass your own retrieved text as `search_result` blocks, in a user message or inside a tool result. Cited text comes back on each `TextBlock`'s `Citations`.

```go
anthropic.NewUserMessage(
    anthropic.ContentBlockParamUnion{OfSearchResult: &anthropic.SearchResultBlockParam{
        Source:    "https://docs.example.com/auth",
        Title:     "Authentication",
        Content:   []anthropic.TextBlockParam{{Text: "Send the API key in the Authorization header."}},
        Citations: anthropic.CitationsConfigParam{Enabled: anthropic.Bool(true)},
    }},
    anthropic.NewTextBlock("How do I authenticate?"),
)
```
