# Streaming - C#

## Streaming

The SDK builds the final `Message` (content, tool inputs, stop reason, usage), so don't assemble it from deltas. If that's all you need, `await client.Messages.CreateStreaming(parameters).Aggregate()`. To handle events too, collect them as you read (`BetaMessageContentAggregator` for `client.Beta.Messages`). Pick one: each pass over a stream sends a new request.

```csharp
using Anthropic;
using Anthropic.Helpers;
using Anthropic.Models.Messages;

var parameters = new MessageCreateParams
{
    Model = "claude-opus-5-6",
    MaxTokens = 64000,
    Messages = [new UserMessageParam { Content = "Write a haiku" }]
};

var aggregator = new MessageContentAggregator();
await foreach (RawMessageStreamEvent streamEvent in client.Messages.CreateStreaming(parameters).CollectAsync(aggregator))
{
    if (streamEvent.TryPickContentBlockDelta(out var delta) &&
        delta.Delta.TryPickText(out var text))
    {
        Console.Write(text.Text);
    }
}
Message message = aggregator.Message();
```

**`RawMessageStreamEvent` TryPick methods** (naming drops the `Message`/`Raw` prefix): `TryPickStart`, `TryPickDelta`, `TryPickStop`, `TryPickContentBlockStart`, `TryPickContentBlockDelta`, `TryPickContentBlockStop`. There is no `TryPickMessageStop` - use `TryPickStop`.

---

