# Streaming - Go

## Streaming

```go
stream := client.Messages.NewStreaming(context.Background(), anthropic.MessageNewParams{
    Model:     "claude-opus-5-6",
    MaxTokens: 64000,
    Messages: []anthropic.MessageParam{
        anthropic.NewUserMessage(anthropic.NewTextBlock("Write a haiku")),
    },
})
defer stream.Close()

for stream.Next() {
    event := stream.Current()
    switch eventVariant := event.AsAny().(type) {
    case anthropic.ContentBlockDeltaEvent:
        switch deltaVariant := eventVariant.Delta.AsAny().(type) {
        case anthropic.TextDelta:
            fmt.Print(deltaVariant.Text)
        }
    }
}
if err := stream.Err(); err != nil {
    log.Fatal(err)
}
```

**Accumulating the final message** (there is no `GetFinalMessage()` on the stream):

```go
stream := client.Messages.NewStreaming(ctx, params)
defer stream.Close()
message := anthropic.Message{}
for stream.Next() {
    if err := message.Accumulate(stream.Current()); err != nil { log.Fatal(err) }
}
if err := stream.Err(); err != nil { log.Fatal(err) }
// message.Content now has the complete response
```

**Streaming with tools (beta):** the streaming tool runner builds each message and runs its tool calls for you. `tools` is a `[]anthropic.BetaTool` (see `tool-use.md`), and `params` is a `BetaMessageNewParams`.

```go
runner := client.Beta.Messages.NewToolRunnerStreaming(tools, anthropic.BetaToolRunnerParams{BetaMessageNewParams: params, MaxIterations: 5})
for events, err := range runner.AllStreaming(ctx) {
    if err != nil { log.Fatal(err) }
    for event, err := range events {
        if err != nil { log.Fatal(err) }
        fmt.Print(event.Delta.Text) // empty unless the event is a text delta
    }
}
message := runner.LastMessage()
```

To set `EagerInputStreaming` on a runner's tool, also put a `BetaToolParam` in `params.Tools` with that field and the tool's `Name()`, `Description()` and `InputSchema()`. Check the input in the handler, because the runner doesn't validate it against the schema.

---

