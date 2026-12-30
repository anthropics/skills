# Streaming - Java

## Streaming

`MessageAccumulator` builds the final message (content, tool calls, stop reason and usage) from the events, so don't join the deltas yourself. With `client.beta().messages()`, use `BetaMessageAccumulator`.

```java
import com.anthropic.core.http.StreamResponse;
import com.anthropic.helpers.MessageAccumulator;
import com.anthropic.models.messages.Message;
import com.anthropic.models.messages.RawMessageStreamEvent;

MessageCreateParams params = MessageCreateParams.builder()
    .model("claude-opus-5-6")
    .maxTokens(64000L)
    .addUserMessage("Write a haiku")
    .build();

MessageAccumulator accumulator = MessageAccumulator.create();
try (StreamResponse<RawMessageStreamEvent> streamResponse = client.messages().createStreaming(params)) {
    streamResponse.stream()
        .peek(accumulator::accumulate)
        .flatMap(event -> event.contentBlockDelta().stream())
        .flatMap(deltaEvent -> deltaEvent.delta().text().stream())
        .forEach(textDelta -> System.out.print(textDelta.text()));
}
Message message = accumulator.message(); // throws unless the stream was read to its end
```

- Tool input that is cut off or isn't valid JSON comes back as `{}`, so check `stopReason()` and the input before running a tool.
- For structured output, `accumulator.message(BookList.class)` gives the typed message.
- The tool runner streams too: `toolRunner.streaming()` yields one `StreamResponse` per turn and still runs the tools. It skips a call that `max_tokens` cut off but runs one with invalid JSON, so check the input inside the tool.

---

