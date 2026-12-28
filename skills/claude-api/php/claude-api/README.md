# Claude API - PHP

> **Note:** The PHP SDK is the official Anthropic SDK for PHP. A beta tool runner is available via `$client->beta->messages->toolRunner()`. Structured output helpers are supported via `StructuredOutputModel` classes. Agent SDK is not available. Bedrock, Vertex AI, and Foundry clients are supported. Through at least 1.22.0, `MantleClient` and `Foundry\Client` have no `->beta` and don't take `StructuredOutputModel` classes, so use the manual tool loop and a raw schema with them.

## Installation

```bash
composer require "anthropic-ai/sdk" "guzzlehttp/guzzle"
```

## Client Initialization

```php
use Anthropic\Client;

// Reads ANTHROPIC_API_KEY from the environment, or another configured credential such as an `ant auth login` profile
$client = new Client();
```

Timeouts, retries, raw responses and headers, list paging: `php/claude-api/client-options.md`.

### Amazon Bedrock

```php
use Anthropic\Bedrock\MantleClient;

// Messages-API Bedrock endpoint. Reads AWS credentials from env, which needs `composer require aws/aws-sdk-php`.
$client = new MantleClient(awsRegion: 'us-east-1');
```

Model IDs on Bedrock take an `anthropic.` prefix - e.g. `model: 'anthropic.claude-opus-5-5'`. Claude Opus 5.6, Claude Sonnet 5.6, Claude Fable 5.2 and Claude Mythos 5.2 aren't on this client (SKILL.md -> Amazon Bedrock).

For a model older than Claude 4.7, pin `anthropic-ai/sdk` to 0.x (`composer require "anthropic-ai/sdk:^0.61"`): 1.0.0 and later send API version `2026-10-21`, which Bedrock accepts only for Claude 4.7 and later (SKILL.md -> Amazon Bedrock).

### Google Vertex AI

```php
use Anthropic\Vertex;

// Needs `composer require google/auth`. Constructor is private.
$client = Vertex\Client::fromEnvironment(
    region: 'global',
    projectId: 'my-project-id',
);
```

### Microsoft Foundry

```php
use Anthropic\Foundry;

// Constructor is private. baseUrl or resource is required.
// Reads the key from ANTHROPIC_FOUNDRY_API_KEY.
$client = Foundry\Client::fromEnvironment(
    baseUrl: 'https://<resource>.services.ai.azure.com/anthropic/v1',
);
```

---

## Basic Message Request

```php
$message = $client->messages->create(
    model: 'claude-opus-5-6',
    maxTokens: 16000,
    messages: [
        ['role' => 'user', 'content' => 'What is the capital of France?'],
    ],
);

// content is an array of polymorphic blocks (TextBlock, ToolUseBlock,
// ThinkingBlock). Accessing ->text on content[0] without checking the block
// type will throw if the first block is not a TextBlock (e.g., when extended
// thinking is enabled and a ThinkingBlock comes first). Always guard:
foreach ($message->content as $block) {
    if ($block->type === 'text') {
        echo $block->text;
    }
}
```

If you only want the first text block:

```php
foreach ($message->content as $block) {
    if ($block->type === 'text') {
        echo $block->text;
        break;
    }
}
```

---

## Extended Thinking

**Adaptive thinking is the recommended mode for Claude 4.6+ models.** Claude decides dynamically when and how much to think.

```php
use Anthropic\Messages\ThinkingBlock;

$message = $client->messages->create(
    model: 'claude-opus-5-6',
    maxTokens: 16000,
    thinking: ['type' => 'adaptive', 'display' => 'summarized'], // display opt-in: default is omitted (empty thinking text) on Fable 5/5.1/5.2, Mythos 5/5.1/5.2, Opus 4.7+, and Sonnet 5+
    messages: [
        ['role' => 'user', 'content' => 'Solve: 27 * 453'],
    ],
);

// ThinkingBlock(s) precede TextBlock in content
foreach ($message->content as $block) {
    if ($block instanceof ThinkingBlock) {
        echo "Thinking:\n{$block->thinking}\n\n";
        // $block->signature is an opaque string - preserve verbatim if
        // passing thinking blocks back in multi-turn conversations
    } elseif ($block->type === 'text') {
        echo "Answer: {$block->text}\n";
    }
}
```

> **Fable / Mythos 5/5.1/5.2, Opus 4.6+, and Sonnet 4.6+:** Use adaptive thinking (above). `['type' => 'enabled', 'budgetTokens' => N]` is removed on Fable / Mythos 5/5.1/5.2, Opus 4.7+, and Sonnet 5+ (400 if sent); deprecated on Opus 4.6 and Sonnet 4.6.
> **Claude Opus 5.6, Claude Sonnet 5.6, Claude Opus 5.5:** thinking is always on - omit `thinking:` (or send `['type' => 'adaptive']`, which is equivalent); `['type' => 'disabled']` returns a 400 at every effort, as does a thinking budget. Control depth with the `outputConfig:` effort instead - the default is `medium` on these, where Claude Opus 5 defaults to `high`.
> **Claude Opus 5:** thinking is on by default - omitting `thinking:` runs adaptive (`['type' => 'adaptive']` is equivalent), unlike Opus 4.8/4.7 where omitting it meant no thinking. `['type' => 'disabled']` is accepted only at effort `high` or lower; pairing it with `xhigh`/`max` returns a 400.
> **Older models:** Use `thinking: ['type' => 'enabled', 'budgetTokens' => N]` (budget must be < `maxTokens`, min 1024).

`$block->type === 'thinking'` also works for the check; `instanceof` narrows for PHPStan.

---

## Prompt Caching

`system:` takes an array of text blocks; set `cacheControl` on the last block. Array-shape syntax (camelCase keys) is idiomatic. For placement patterns and the silent-invalidator audit checklist, see `shared/prompt-caching.md`.

```php
$message = $client->messages->create(
    model: 'claude-opus-5-6',
    maxTokens: 16000,
    system: [
        ['type' => 'text', 'text' => $longSystemPrompt, 'cacheControl' => ['type' => 'ephemeral']],
    ],
    messages: [['role' => 'user', 'content' => 'Summarize the key points']],
);
```

For 1-hour TTL: `'cacheControl' => ['type' => 'ephemeral', 'ttl' => '1h']`. There's also a top-level `cacheControl:` on `messages->create(...)` that auto-places on the last cacheable block.

Verify hits via `$message->usage->cacheCreationInputTokens` / `$message->usage->cacheReadInputTokens`.

---

## Stop Details

When `stopReason` is `'refusal'`, the response includes structured `stopDetails`:

```php
if ($message->stopReason === 'refusal' && $message->stopDetails !== null) {
    echo "Category: " . $message->stopDetails->category . "\n";     // e.g. "cyber", "bio", "reasoning_extraction", "frontier_llm", or null - see docs for the full set
    echo "Explanation: " . $message->stopDetails->explanation . "\n";
}
```

**Refusal fallbacks (Claude Fable 5.2) - opt in by default.** Fallbacks are opt-in: without them a refused request simply stops. New `claude-fable-5-2` code should include the server-side `fallbacks` parameter (beta header `server-side-fallback-2026-07-01`, fallback model `claude-opus-4-8`, on the beta messages call) by default. Pass `fallbacks: [['model' => 'claude-opus-4-8']], betas: ['server-side-fallback-2026-07-01']` to `$client->beta->messages->create()`. For providers without server-side support, the SDK retries `->beta->messages` calls for you: give the client `requestOptions: ['middleware' => [new RefusalFallbackMiddleware([['model' => 'claude-opus-4-8']])]]`, using that provider's model ID, and pass one `new BetaFallbackState()` per conversation as `requestOptions: ['fallbackState' => $state]` (both in `Anthropic\Lib\Middleware`; on `MantleClient` and `Foundry\Client`, write the retry yourself). Full semantics in `shared/model-migration.md` -> Migrating to Claude Fable 5.1 -> `refusal` stop reason.

---

## Error Type

`APIStatusException` exposes a `->type` property for programmatic error classification:

```php
try {
    $client->messages->create(...);
} catch (\Anthropic\Core\Exceptions\APIStatusException $e) {
    echo $e->type?->value;  // "rate_limit_error", "overloaded_error", etc.
}
```
