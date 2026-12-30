# Message Batches API - Rust

Run `cargo add tokio --features time` for the wait. Each request takes a `BatchCreateRequestParams`, not a `MessageCreateParams`.

```rust
use anthropic::types::messages::StopReason;
use anthropic::types::messages::batches::{
    BatchCreateRequest, BatchCreateRequestParams, MessageBatchProcessingStatus, MessageBatchResult,
};

let requests = [("request-1", "Summarize Hamlet"), ("request-2", "Summarize Macbeth")].map(|(id, prompt)| {
    let params = BatchCreateRequestParams::builder()
        .model("claude-opus-5-6")
        .messages([MessageParam::user(prompt)])
        .max_tokens(16000)
        .build();
    BatchCreateRequest::builder().custom_id(id).params(params).build()
});
let batches = client.messages().batches();
let mut batch = batches.create(requests).await?;
println!("Created {}", batch.id); // store it: a batch can take up to 24 hours

while batch.processing_status != MessageBatchProcessingStatus::Ended {
    tokio::time::sleep(std::time::Duration::from_secs(60)).await;
    batch = batches.retrieve(&batch.id).await?;
}

// Results arrive in any order, so match them by custom_id.
let mut results = batches.results(&batch.id).await?;
while let Some(line) = results.try_next().await? {
    let id = line.custom_id;
    match line.result {
        MessageBatchResult::Succeeded(result) => match &result.message.stop_reason {
            Some(StopReason::EndTurn) => println!("[{id}] {}", result.message.text()),
            other => eprintln!("[{id}] Stopped: {other:?}"), // such as refused or cut off
        },
        MessageBatchResult::Errored(result) => {
            eprintln!("[{id}] {:?}", anthropic::ErrorEvent::from(&result.error).kind());
        }
        other => eprintln!("[{id}] {}", other.kind()), // canceled or expired
    }
}
```

To cancel a batch, call `batches.cancel(&batch.id).await?`.
