# Message Batches - PHP

## Message Batches API

```php
$batch = $client->messages->batches->create(requests: [
    ['customID' => 'req-1', 'params' => ['model' => 'claude-opus-5-5', 'maxTokens' => 1024, 'messages' => [...]]],
    ['customID' => 'req-2', 'params' => [...]],
]);
// Poll $client->messages->batches->retrieve($batch->id) until processingStatus === 'ended'.

foreach ($client->messages->batches->resultsStream($batch->id) as $entry) {
    if ($entry->result->type === 'succeeded') {  // or 'errored', 'canceled', 'expired'
        echo $entry->customID, ': ', $entry->result->message->stopReason, "\n";
    }
}
```

Write the key as `customID` or `custom_id`. `customId` goes out as written, so the request has no `custom_id`. The property on a result is `customID`. Results arrive in any order, so match them on `$entry->customID`. `resultsStream()` is the only results method; `results()` doesn't exist. `->beta->messages->batches` has the same names, and takes `betas:` on both `create()` and `resultsStream()`.

---

