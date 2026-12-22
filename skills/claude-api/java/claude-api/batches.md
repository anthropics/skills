# Message Batches API - Java

The Batches API (`POST /v1/messages/batches`) processes Messages API requests asynchronously at 50% of standard prices.

## Key Facts

- Up to 100,000 requests or 256 MB per batch
- Most batches complete within 1 hour; maximum 24 hours
- Results available for 29 days after creation
- Most Messages API features work (vision, tools, caching, etc.); a batch request can't set `stream`, `speed`, `fallbacks` or `max_tokens: 0`, even where the builder has the method, and can't use async tools (the wait tool, or `status` on a `tool_result`)
- Results arrive in any order: key by `customId()`, never by position

---

## Create a Batch

`Request.Builder.params(...)` takes only `BatchCreateParams.Request.Params`, not a `MessageCreateParams`. Its builder has the same methods (`.model()`, `.maxTokens()`, `.addUserMessage()`, `.addTool()`).

```java
import com.anthropic.models.messages.batches.BatchCreateParams;
import com.anthropic.models.messages.batches.MessageBatch;

MessageBatch batch = client.messages().batches().create(BatchCreateParams.builder()
    .addRequest(BatchCreateParams.Request.builder()
        .customId("request-1")
        .params(BatchCreateParams.Request.Params.builder()
            .model("claude-opus-5-6")
            .maxTokens(16000L)
            .addUserMessage("Summarize climate change impacts")
            .build())
        .build())
    .build());

System.out.println(batch.id() + " " + batch.processingStatus());
```

---

## Poll for Completion

`processingStatus()` returns a class, not a Java enum, so compare with `equals`.

```java
while (!batch.processingStatus().equals(MessageBatch.ProcessingStatus.ENDED)) {
    Thread.sleep(60_000);
    batch = client.messages().batches().retrieve(batch.id());
}
System.out.println("Succeeded: " + batch.requestCounts().succeeded());
```

---

## Retrieve Results

```java
import com.anthropic.core.http.StreamResponse;
import com.anthropic.models.messages.batches.MessageBatchIndividualResponse;

try (StreamResponse<MessageBatchIndividualResponse> results =
        client.messages().batches().resultsStreaming(batch.id())) {
    results.stream().forEach(response -> {
        String id = response.customId();
        response.result().succeeded().ifPresent(ok ->
            ok.message().content().forEach(block ->
                block.text().ifPresent(text -> System.out.println(id + ": " + text.text()))));
        response.result().errored().ifPresent(failed ->
            System.out.println(id + ": " + failed.error().error()));
        response.result().canceled().ifPresent(canceled -> System.out.println(id + ": canceled"));
        response.result().expired().ifPresent(expired -> System.out.println(id + ": expired - resubmit"));
    });
}
```

---

## Cancel and List

```java
MessageBatch canceled = client.messages().batches().cancel(batch.id());
System.out.println(canceled.processingStatus()); // canceling

client.messages().batches().list().autoPager().forEach(b -> System.out.println(b.id()));
```

---

## Beta Features in a Batch

A batch that needs a beta feature goes through `client.beta().messages().batches()`. The params classes keep their names in `com.anthropic.models.beta.messages.batches` (`BatchCreateParams`, `BatchResultsParams`), so import the one matching the client path, and the result classes gain a `Beta` prefix (`BetaMessageBatch`, `BetaMessageBatchIndividualResponse`). `.addBeta(...)` goes on the outer `BatchCreateParams` builder, not on `Request.Params`. For example, `.addBeta("output-300k-2026-03-24")` raises the `max_tokens` cap to 300,000 for batches on supported models (not Claude Opus 5.6 or Claude Sonnet 5.6).
