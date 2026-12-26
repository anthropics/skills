# Message Batches API - Go

The Batches API (`POST /v1/messages/batches`) processes Messages API requests asynchronously at 50% of standard prices.

## Key Facts

- Up to 100,000 requests or 256 MB per batch
- Most batches complete within 1 hour; maximum 24 hours
- Results available for 29 days after creation
- Most Messages API features work (vision, tools, caching, etc.); a batch request can't set `stream`, `speed`, `fallbacks` or `max_tokens: 0`, or use async tools (the wait tool, or `status` on a `tool_result`)
- Every service method takes a params struct after the batch ID, even when it is empty: `Get(ctx, id, anthropic.MessageBatchGetParams{})`
- Results arrive in any order: key by `CustomID`, never by position

---

## Create a Batch

Each request's `Params` is a `MessageBatchNewParamsRequestParams`, not a `MessageNewParams`; most of its fields are the same.

```go
batch, err := client.Messages.Batches.New(ctx, anthropic.MessageBatchNewParams{
    Requests: []anthropic.MessageBatchNewParamsRequest{
        {
            CustomID: "request-1",
            Params: anthropic.MessageBatchNewParamsRequestParams{
                Model:     "claude-opus-5-6",
                MaxTokens: 16000,
                Messages: []anthropic.MessageParam{
                    anthropic.NewUserMessage(anthropic.NewTextBlock("Summarize climate change impacts")),
                },
            },
        },
    },
})
if err != nil {
    log.Fatal(err)
}
fmt.Println(batch.ID, batch.ProcessingStatus)
```

---

## Poll for Completion

```go
for {
    batch, err = client.Messages.Batches.Get(ctx, batch.ID, anthropic.MessageBatchGetParams{})
    if err != nil {
        log.Fatal(err)
    }
    if batch.ProcessingStatus == anthropic.MessageBatchProcessingStatusEnded {
        break
    }
    fmt.Println("processing:", batch.RequestCounts.Processing)
    time.Sleep(60 * time.Second)
}
```

---

## Retrieve Results

```go
stream := client.Messages.Batches.ResultsStreaming(ctx, batch.ID, anthropic.MessageBatchResultsParams{})
defer stream.Close()
for stream.Next() {
    result := stream.Current()
    switch r := result.Result.AsAny().(type) {
    case anthropic.MessageBatchSucceededResult:
        for _, block := range r.Message.Content {
            if text, ok := block.AsAny().(anthropic.TextBlock); ok {
                fmt.Printf("[%s] %s\n", result.CustomID, text.Text)
            }
        }
    case anthropic.MessageBatchErroredResult:
        // r.Error.Error is the API error; "invalid_request_error" means fix the request before resubmitting.
        fmt.Printf("[%s] %s: %s\n", result.CustomID, r.Error.Error.Type, r.Error.Error.Message)
    case anthropic.MessageBatchCanceledResult:
        fmt.Printf("[%s] canceled\n", result.CustomID)
    case anthropic.MessageBatchExpiredResult:
        fmt.Printf("[%s] expired - resubmit\n", result.CustomID)
    }
}
if err := stream.Err(); err != nil {
    log.Fatal(err)
}
```

---

## Cancel and List

```go
canceled, err := client.Messages.Batches.Cancel(ctx, batch.ID, anthropic.MessageBatchCancelParams{})
if err != nil {
    log.Fatal(err)
}
fmt.Println(canceled.ProcessingStatus) // "canceling"

iter := client.Messages.Batches.ListAutoPaging(ctx, anthropic.MessageBatchListParams{Limit: anthropic.Int(20)})
for iter.Next() {
    fmt.Println(iter.Current().ID)
}
if err := iter.Err(); err != nil {
    log.Fatal(err)
}
```

---

## Beta Features in a Batch

A batch that needs a beta feature goes through `client.Beta.Messages.Batches`, with the `Beta` twin of every type above: `BetaMessageBatchNewParams` (which carries `Betas`), `BetaMessageBatchNewParamsRequest`, `BetaMessageBatchNewParamsRequestParams` (its `Messages` are `BetaMessageParam`), `BetaMessageBatchGetParams`, `BetaMessageBatchResultsParams` and `BetaMessageBatchSucceededResult`. For example, `Betas: []anthropic.AnthropicBeta{"output-300k-2026-03-24"}` raises the `max_tokens` cap to 300,000 for batches on supported models (not Claude Opus 5.6 or Claude Sonnet 5.6).
