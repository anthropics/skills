# Streaming - PHP

## Streaming

> **Requires SDK v0.5.0+.** v0.4.0 and earlier used a single `$params` array; calling with named parameters throws `Unknown named parameter $model`. Upgrade: `composer require "anthropic-ai/sdk"`

```php
use Anthropic\Messages\RawContentBlockDeltaEvent;
use Anthropic\Messages\TextDelta;

$stream = $client->messages->createStream(
    model: 'claude-opus-5-6',
    maxTokens: 64000,
    messages: [
        ['role' => 'user', 'content' => 'Write a haiku'],
    ],
);

foreach ($stream as $event) {
    if ($event instanceof RawContentBlockDeltaEvent && $event->delta instanceof TextDelta) {
        echo $event->delta->text;
    }
}
```

### The final message

`MessageAccumulator` builds the complete message, with parsed tool input, the stop reason and usage, so don't join deltas yourself:

```php
use Anthropic\Lib\Streaming\MessageAccumulator;

$stream = $client->messages->createStream(
    model: 'claude-opus-5-6',
    maxTokens: 64000,
    tools: $tools,
    messages: [['role' => 'user', 'content' => 'Check the stock level of item A-100']],
);

$accumulator = MessageAccumulator::forMessages();  // for ->beta->messages: forBetaMessages()
foreach ($stream as $event) {
    $accumulator->accumulate($event);
}
if (!$accumulator->isComplete()) {
    throw new RuntimeException('The stream ended early');
}

$message = $accumulator->message();
echo $message->usage->outputTokens, "\n";
```

Tool input that isn't valid JSON comes back empty, so validate it before running the tool. To show it as it arrives, read `$event->delta->partialJSON` (`JSON` in capitals) on an `InputJSONDelta`. On `->beta->messages`, the event and delta classes are the `Beta`-prefixed ones in `Anthropic\Beta\Messages`.

`parsedOutput()` is `null` on an accumulated message. For a `StructuredOutputModel`, call `Person::fromArray(json_decode($block->text, true))` on the text block.

---

