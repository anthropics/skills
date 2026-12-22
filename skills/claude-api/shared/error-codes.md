# API Errors Reference

This file documents the HTTP status codes, error types (`error.type`) and error codes (`error.details.error_code`) returned by the Claude API, their common causes, and how to handle them. For language-specific error handling examples, see the `python/` or `typescript/` folders.

## Status Code and Error Type Summary

| Status | Error Type              | Common Cause                         |
| ------ | ----------------------- | ------------------------------------ |
| 400  | `invalid_request_error` | Invalid request format or parameters |
| 401  | `authentication_error`  | Invalid or missing API key           |
| 402  | `billing_error`         | Billing or payment problem           |
| 403  | `permission_error`      | Not allowed for this credential      |
| 404  | `not_found_error`       | Unknown endpoint, or model not found or not available to your org |
| 409  | `conflict_error` | Conflicts with a resource's current state |
| 413  | `request_too_large`     | Request exceeds size limits          |
| 429  | `rate_limit_error`      | Too many requests, or a monthly spend cap |
| 500  | `api_error`             | Anthropic service issue              |
| 504  | `timeout_error`         | Request timed out while processing   |
| 529  | `overloaded_error`      | API is temporarily overloaded        |

The SDKs retry errors when retrying can help, so your code doesn't need a retry loop. An error that reaches your code is one the SDK didn't retry or gave up on.

## Detailed Error Information

The messages this skill quotes are for a person to read. They can change, so never match or parse them in code: branch on the status, `error.type` or `error.details.error_code`.

### 400 Bad Request

**Causes:**

- Malformed JSON in request body
- Missing required parameters (`model`, `max_tokens`, `messages`)
- Invalid parameter types (e.g., string where integer expected)
- Empty messages array
- An `anthropic-beta` value that does not exist or is not enabled for your organization. Both cases return the same message: ``Unexpected value(s) `<value>` for the `anthropic-beta` header.``

**Example error:**

```json
{
  "type": "error",
  "error": {
    "type": "invalid_request_error",
    "message": "max_tokens: Field required"
  },
  "request_id": "req_011CSHoEeqs5C35K2UUqR7Fy"
}
```

**Fix:** Validate request structure before sending. Check that:

- `model` is a valid model ID
- `max_tokens` is a positive integer
- `messages` array is non-empty

---

### 401 Unauthorized

**Causes:**

- Missing `x-api-key` or `Authorization` header. With no credential, the Python and TypeScript SDKs fail before sending, so there is no 401 to catch
- Invalid API key format
- Revoked or deleted API key
- A proxy or gateway that reads only `X-Api-Key`: SDK and `ant` releases that send API version `2026-10-21` by default send the key as `Authorization: Bearer` (Microsoft Foundry clients don't). Change the gateway to read `Authorization`, or if you can't, see `shared/api-version-migration.md`, change 5
- OAuth bearer token sent via `x-api-key` instead of `Authorization: Bearer`
- Both `ANTHROPIC_API_KEY` and `ANTHROPIC_AUTH_TOKEN` set - the API key wins over the token (some older SDK majors send both headers), so a stale key fails even when the token is valid; unset the one you don't mean to use

**Fix:** Set `ANTHROPIC_API_KEY`, or run `ant auth login` and leave the client constructor empty. For raw HTTP with an OAuth token, use `Authorization: Bearer <token>` (not `x-api-key:`).

---

### 403 Forbidden

**Causes:**

- The credential's organization or workspace is not allowed to perform this operation.
- The request was blocked by an access requirement, such as a region restriction or identity verification, for a model your organization can otherwise use. The message says what to do.
- Rarely, the model server denies a request that passed the API's access check. The message is `Access to this model requires an access grant your request does not have.`

A model your organization cannot use is normally a 404, not a 403 (see below). A beta header your organization is not enabled for is a 400.

**Fix:** Check your organization's access and workspace settings in the Console.

---

### 404 Not Found

**Causes:**

- Typo in model ID (e.g., `claude-sonnet-4.6` instead of `claude-sonnet-4-6`)
- Using a retired model ID (see `shared/models.md`)
- A model ID that exists but is not available to your organization
- Invalid API endpoint

A model that does not exist and a model your organization cannot use return the same response, `not_found_error` with a message that names the model. The API does not reveal whether a model exists to callers who cannot use it.

**Fix:** Use exact model IDs from the models documentation. You can use aliases (e.g., `claude-opus-5-6`). To see which models your organization can use, call `GET /v1/models`.

---

### 413 Request Too Large

**Causes:**

- Request body exceeds maximum size
- Image data too large

**Fix:** Reduce input size - truncate conversation history, compress/resize images, or split large documents into chunks.

Input over the model's context window is a different error: a 400 `invalid_request_error` whose message says `prompt is too long`. Don't match that message or parse its token counts: call `count_tokens` before sending.

---

### 400 Validation Errors

Some 400 errors are specifically related to parameter validation:

- `max_tokens` exceeds model's limit
- On API version `2023-06-01`: an invalid `temperature` value (must be 0.0-1.0)
- On API version `2026-10-21`: any `temperature`, `top_p` or `top_k` (every model), a `document` block directly in an `assistant` message, or a `text` block with non-empty `citations` in a `user` message - see `shared/api-version-migration.md`
- `budget_tokens` >= `max_tokens` in extended thinking
- Invalid tool definition schema

**Model-specific 400s on Claude Opus 5.6 / Claude Sonnet 5.6 / Claude Opus 5.5 / Claude Opus 5 / Fable 5/5.1/5.2 / Opus 4.8 / 4.7:**

- `temperature`, `top_p`, `top_k` are removed - sending any of them returns 400 (Claude Sonnet 5.6 can accept a default value before API version `2026-10-21`). Delete the parameter; see `shared/model-migration.md` -> Per-SDK Syntax Reference.
- `thinking: {type: "enabled", budget_tokens: N}` is removed - sending it returns 400. Use `thinking: {type: "adaptive"}` instead.
- **Claude Opus 5:** `thinking: {type: "disabled"}` returns 400 when `effort` is `xhigh` or `max` - it is accepted at `high` or below. Thinking is on by default, so omitting the param runs adaptive rather than disabling it.
- **Fable 5/5.1/5.2, Mythos 5/5.1/5.2:** an explicit `thinking: {type: "disabled"}` returns 400 at any effort (it is accepted on Opus 4.8/4.7). Omit the `thinking` param entirely instead.
- **Fable 5/5.1/5.2, Mythos 5/5.1/5.2:** if the organization or workspace is set to zero data retention (ZDR) - or any retention below the required 30 days - then **all** requests to these models return `400 invalid_request_error` ("In order to access this model, your organization or workspace must have data retention enabled."), even with a perfectly valid payload; ZDR only if expressly authorized by Anthropic. Check the retention configuration before debugging the request body.
- **Claude Opus 5.6:** the same 400, unless Anthropic has authorized the organization to use this model with ZDR. On a cloud platform, 30-day retention may need turning on. Claude Opus 5.5 and Claude Sonnet 5.6 have no such requirement.
- **Claude Opus 5.6 / Claude Sonnet 5.6:** the `thinking` and `computer_20251124` 400s in the next bullet apply (on Amazon Bedrock too), and `thinking: {type: "between_tools"}` is a 400 too. So is `speed: "fast"` (unless the Fast Mode page lists it for the platform), and so is a structured-output or strict-tool schema with a keyword that isn't part of JSON Schema, such as `nullable`. Output that never matches its schema is a 200 with `stop_reason: "schema_enforcement_failed"`, but a 400 on Amazon Bedrock (`shared/tool-use-concepts.md` -> When output doesn't match the schema).
- **Claude Opus 5.5:** `thinking: {type: "disabled"}` or `{type: "enabled", budget_tokens: N}` returns 400 `"thinking.type.disabled" is not supported for this model. ...` (`"thinking.type.enabled"` for the budget form) at every effort level - omit `thinking` and lower `output_config.effort` instead. On the Claude API, a `tools` entry of type `computer_20251124` returns 400 `'claude-opus-5-5' does not support tool types: computer_20251124.` followed by `Did you mean one of` and the accepted types - declare `{type: "computer_toolset_20260801"}` instead (no beta header, no `name` / display size). See `shared/model-migration.md` -> Migrating to Claude Opus 5.5.
- **Claude Haiku 5.5:** `thinking: {type: "enabled", budget_tokens: N}`, a non-default `temperature` / `top_p` (and any `top_k`; on API version `2026-10-21`, any value of any of the three), and an assistant prefill each return 400 (Claude Haiku 4.5 accepts `budget_tokens` and prefill on every API version, and the sampling parameters only on `2023-06-01`); a `fallbacks` list returns 400 (no server-side fallback); `thinking: {type: "disabled"}` returns 400 when `effort` is `xhigh` or `max` - it is accepted at `high` or below - and a per-message effort change with thinking off returns 400; on the Claude API and Google Cloud a `tools` entry of type `computer_20250124` returns 400 - send `computer_toolset_20260801`. See `shared/model-migration.md` -> Migrating to Claude Haiku 5.5.
- **Claude Fable 5.2 / Claude Mythos 5.2 / Claude Fable 5.1 / Claude Mythos 5.1 / Claude Opus 5.6 / Claude Opus 5.5 / Claude Sonnet 5.6 / Claude Sonnet 5.5:** `tool_choice: {type: "any"}` or `{type: "tool", name: ...}` returns 400 `tool_choice: type "tool" and "any" are not supported for this model.` - also on `count_tokens` and Batches. Use `{type: "auto"}` plus a prompt instruction (`strict: true` for schema-valid arguments), or structured outputs.
- **Claude Sonnet 5.5:** `thinking: {type: "disabled"}` returns 400 `To turn thinking off on this model, send "thinking": {"type": "between_tools"} instead of {"type": "disabled"}. The model does not think before responding. The short updates it writes between tool calls come back as thinking blocks.` - send `{type: "between_tools"}` to turn thinking off, or leave thinking on at a lower effort. `between_tools` has its own 400s: at effort `xhigh` / `max` (`output_config.effort 'xhigh' is not supported when thinking is disabled on this model. Use effort 'high' or below, or enable thinking.`), with `display`, `budget_tokens`, or `block_binding` beside it, on a per-message effort change (`messages.N: output_config.effort 'low' differs from the 'high' in effect before it; ...`), and on any other model (`"thinking.type.between_tools" is not supported for this model.`). On the Claude API and Google Cloud a `computer_20251124` tool returns 400 `'claude-sonnet-5-5' does not support tool types: computer_20251124.` - declare `{type: "computer_toolset_20260801"}` (Amazon Bedrock still accepts the earlier tool). An advisor tool `model` of Claude Opus 4.8, Claude Opus 4.7, Claude Opus 4.6, Claude Sonnet 5, or Sonnet 4.6 returns 400 with a Claude Sonnet 5.5 executor. The history-editing check in the next bullet also applies to Claude Sonnet 5.5 thinking blocks (with `prefix_mismatch_behavior` unset, a request that fails it might or might not get the 400), and `block_binding` is accepted only with thinking on. See `shared/model-migration.md` -> Migrating to Claude Sonnet 5.5.
- **Claude Fable 5.2 / Claude Mythos 5.2 / Claude Fable 5.1 / Claude Mythos 5.1 / Claude Opus 5.6 / Claude Sonnet 5.6 / Claude Opus 5.5 - preserved thinking / history-editing check (every account on Claude Fable 5.2, Claude Mythos 5.2, Claude Opus 5.6 and Claude Sonnet 5.6, and on Claude Mythos 5.1 on the Claude API, Vertex and Foundry, though not by default on Amazon Bedrock; on the others, always when `prefix_mismatch_behavior` is `"error"`, and possibly when it is unset; on Bedrock and Vertex, the 400 applies to accounts and projects that first used Claude there on or after August 31, 2026; earlier ones might or might not get it):** ``messages.N.content.M: Invalid `signature` in `thinking` block. The block is bound to a different conversation. Remove the block, or set `thinking.block_binding.prefix_mismatch_behavior` to "drop_block".`` (plus a sentence naming the beta header when it wasn't sent, and optionally one naming the first message that changed) means the system prompt, tool list, or an earlier message changed since that thinking block was produced. Account age doesn't rule this out, and the fix is the same work on every account. Retrying the same body never clears it; `count_tokens` can return the same 400. (In the Message Batches API the *unset* default drops the failing blocks or, on some models, can let them through, instead of failing the item - a Batches item fails as `errored` only with `prefix_mismatch_behavior: "error"` set.) Strip the named block and every thinking block after it (every thinking block, if the history holds `role: "system"` messages or two same-role messages in a row) and retry once, or resend with `thinking.block_binding.prefix_mismatch_behavior: "drop_block"` under beta `thinking-binding-controls-2026-08-01` (the beta is available on the Claude API, Claude Platform on AWS, Bedrock, and Vertex; Foundry unconfirmed - `shared/platform-availability.md`; without the header that field is a 400 ending `block_binding: Extra inputs are not permitted`); then fix the harness so it stops editing history (see `shared/model-migration.md` -> Migrating to Claude Fable 5.1 from Claude Fable 5). The same leading clause with *no* "bound to a different conversation" sentence is a tampered signature - always a 400, regardless of the setting.

**Common mistake with extended thinking on older models (Opus 4.6 and earlier):**

```
# Wrong: budget_tokens must be < max_tokens
thinking: budget_tokens=10000, max_tokens=1000  -> Error!

# Correct
thinking: budget_tokens=10000, max_tokens=16000
```

---

### 429 Rate Limited

**Causes:**

- Exceeded requests per minute (RPM)
- Exceeded input tokens per minute (ITPM) or output tokens per minute (OTPM)
- Reached the usage tier's monthly spend cap (requests fail until access resumes; on the Messages API, `error.details.error_code` is `enforced_spend_limit_reached`)
- On Claude Opus 5.6 and Claude Sonnet 5.6, used up the organization's share of time to compile JSON output schemas (error code `schema_compilation_rate_limit_exceeded`; a 529 on Amazon Bedrock and Vertex AI) - retry later, or send fewer different schemas. On those two platforms, and with HIPAA readiness or a customer-managed encryption key, it is more likely even with one schema, so send more slowly

**Rate limit headers:**

- `anthropic-ratelimit-requests-limit`, `-remaining`, `-reset`: Your request limit, what is left of it, and when it refills (RFC 3339). The same three exist for `tokens`, `input-tokens` and `output-tokens`

**Fix:** The SDKs already retry. If 429s still reach your code, send fewer requests or tokens per minute, or raise your limits. For the tier's spend cap, move to a higher tier or wait until access resumes.

---

### 500 Internal Server Error

**Causes:**

- Temporary Anthropic service issue
- Bug in API processing

**Fix:** If persistent, check [status.anthropic.com](https://status.anthropic.com).

---

### 529 Overloaded

**Causes:**

- High API demand
- Service capacity reached

**Fix:** The SDKs already retry. If it persists, consider using a different model (Haiku is often less loaded), spreading requests over time, or implementing request queuing.

---

## Common Mistakes and Fixes

| Mistake                         | Error            | Fix                                                     |
| ------------------------------- | ---------------- | ------------------------------------------------------- |
| `temperature`/`top_p`/`top_k` on Claude Opus 5.6 / Claude Sonnet 5.6 / Claude Opus 5.5 / Claude Opus 5 / Fable 5/5.1/5.2 / Opus 4.8 / 4.7 | 400 | Remove the parameter (see `shared/model-migration.md`)  |
| `budget_tokens` on Claude Opus 5.6 / Claude Sonnet 5.6 / Claude Opus 5.5 / Claude Opus 5 / Fable 5/5.1/5.2 / Opus 4.8 / 4.7 | 400  | Use `thinking: {type: "adaptive"}`                      |
| `thinking: {type: "disabled"}` on Fable 5/5.1/5.2 | 400    | Omit the `thinking` param entirely (accepted on Opus 4.8/4.7) |
| Org set to ZDR / retention below 30 days (Claude Opus 5.6 unless authorized, Fable 5/5.1/5.2, Mythos 5/5.1/5.2) | 400 on every request | The payload isn't the problem. Use a model without the requirement, such as `claude-opus-5-5`, unless the user chooses to turn retention on |
| `thinking: {type: "disabled"}` or `budget_tokens` on Claude Opus 5.6 / Claude Sonnet 5.6 / Claude Opus 5.5 | 400 `"thinking.type.disabled" is not supported for this model` | Omit `thinking`; control depth with `output_config.effort` (default `medium`) |
| `computer_20251124` tool on Claude Opus 5.6 / Claude Sonnet 5.6, or on Claude Opus 5.5 on the Claude API | 400 `does not support tool types: computer_20251124` | `{type: "computer_toolset_20260801"}` - no beta header, no `name` / display size; update the agent loop for member tool calls |
| `computer_20251124` tool on Claude Fable 5.2 / Claude Mythos 5.2, anywhere except Amazon Bedrock | 400 `does not support tool types: computer_20251124` | `{type: "computer_toolset_20260801"}` - no beta header, no `name` / display size; update the agent loop for member tool calls |
| `thinking: {type: "disabled"}` on Claude Sonnet 5.5 | 400 `To turn thinking off on this model, send "thinking": {"type": "between_tools"} ...` | `{type: "between_tools"}` at effort `high` or below (no other `thinking` field, no per-message effort change), or thinking on at a lower effort |
| `budget_tokens`, non-default sampling parameters, or assistant prefill on Claude Haiku 5.5 (code carried over from Haiku 4.5) | 400 | `thinking: {type: "adaptive"}` + `output_config.effort`; remove the sampling parameters; end `messages` with a user turn and use structured outputs |
| `thinking: {type: "between_tools"}` on any other model, or at `xhigh` / `max` | 400 | Send it only to Claude Sonnet 5.5 at effort `high` or below; otherwise omit `thinking` |
| `tool_choice` `any` / `tool` on Claude Fable 5.2 / Claude Mythos 5.2 / Claude Fable 5.1 / Claude Mythos 5.1 / Claude Opus 5.6 / Claude Opus 5.5 / Claude Sonnet 5.6 / Claude Sonnet 5.5 | 400 | `{type: "auto"}` + name the tool in the prompt (`strict: true` for schema-valid args), or structured outputs |
| Edited history replayed with thinking blocks (Claude Fable 5.2 / Claude Mythos 5.2 / Claude Opus 5.6 / Claude Sonnet 5.6 on every account; Claude Fable 5.1 / Claude Mythos 5.1 / Claude Opus 5.5 / Claude Sonnet 5.5 / Claude Haiku 5.5, preserved thinking) | 400 `Invalid signature in thinking block ... bound to a different conversation` | Stop editing history - keep the transcript append-only, using mid-conversation `role: "system"` / tool-change messages, turn-scoped `clear_at` reminders that are never deleted, server-side context editing, and summary-only compaction instead of edits; recover once by stripping the named block and every thinking block after it (every thinking block, if the history holds `role: "system"` messages or two same-role messages in a row; text and tool calls stay), or `prefix_mismatch_behavior: "drop_block"` (thinking on only - not with Claude Sonnet 5.5's `between_tools`) |
| `thinking.block_binding` without `thinking-binding-controls-2026-08-01` | 400 `block_binding: Extra inputs are not permitted` | Send the beta header where the controls beta is offered (`shared/platform-availability.md`); elsewhere remove `block_binding` and use strip-and-retry |
| `budget_tokens` >= `max_tokens` (older models) | 400 | Ensure `budget_tokens` < `max_tokens`                  |
| Typo in model ID                | 404              | Use valid model ID like `claude-opus-5-6`               |
| First message is `assistant`    | 400              | First message must be `user`                            |
| API key in code                 | 401 (leaked key) | Use environment variable                                |
| Custom retry loop around the SDK | Many more requests than intended | Remove the loop; the SDK already retries. Change the count with `max_retries` |

## Typed Exceptions in SDKs

**Always use the SDK's typed exception classes** instead of checking error messages with string matching. Each HTTP status code maps to a specific exception class per SDK. For Rust, see `rust/claude-api/README.md` -> Error Handling.

### Exception class names by language

| HTTP | Python (`anthropic.*`) / TypeScript (`Anthropic.*`) | Ruby (`Anthropic::Errors::*`) | Java (`com.anthropic.errors.*`) | C# | PHP (`Anthropic\Core\Exceptions\*`) |
|---|---|---|---|---|---|
| 400 | `BadRequestError` | `BadRequestError` | `BadRequestException` | `AnthropicBadRequestException` | `BadRequestException` |
| 401 | `AuthenticationError` | `AuthenticationError` | `UnauthorizedException` | `AnthropicUnauthorizedException` | `AuthenticationException` |
| 403 | `PermissionDeniedError` | `PermissionDeniedError` | `PermissionDeniedException` | `AnthropicForbiddenException` | `PermissionDeniedException` |
| 404 | `NotFoundError` | `NotFoundError` | `NotFoundException` | `AnthropicNotFoundException` | `NotFoundException` |
| 409 | `ConflictError` | `ConflictError` | `ConflictException` | `AnthropicConflictException` | `ConflictException` |
| 413 | `ContentTooLargeError` | `ContentTooLargeError` | `ContentTooLargeException` | `AnthropicContentTooLargeException` | `ContentTooLargeException` |
| 422 | `UnprocessableEntityError` | `UnprocessableEntityError` | `UnprocessableEntityException` | `AnthropicUnprocessableEntityException` | `UnprocessableEntityException` |
| 429 | `RateLimitError` | `RateLimitError` | `RateLimitException` | `AnthropicRateLimitException` | `RateLimitException` |
| 504 | `GatewayTimeoutError` | `GatewayTimeoutError` | `GatewayTimeoutException` | `AnthropicGatewayTimeoutException` | `GatewayTimeoutException` |
| 529 | `OverloadedError` | `OverloadedError` | `OverloadedException` | `AnthropicOverloadedException` | `OverloadedException` |
| >=500 | `InternalServerError` | `InternalServerError` | `InternalServerException` | `Anthropic5xxException` | `InternalServerException` |
| net | `APIConnectionError` | `APIConnectionError` | `AnthropicIoException` | `AnthropicIOException`; a timeout is .NET's `TaskCanceledException` | `APIConnectionException` |
| base | `APIError` (both); `APIStatusError` (Python only) | `APIStatusError` / `APIError` | `AnthropicServiceException` | `AnthropicServiceException`; `StatusCode` is on `AnthropicApiException`, which misses stream errors | `APIStatusException` / `APIException` |

The Ruby and PHP classes live in a dedicated errors namespace - write `Anthropic::Errors::RateLimitError` and `Anthropic\Core\Exceptions\RateLimitException` (not bare `Anthropic::RateLimitError`). All 4xx C# exceptions also inherit from `Anthropic4xxException`. All of these classes exist from the SDK versions in the table under Error codes, below. The >=500 class also catches a 504 or 529, so catch those first.

### Catch most-specific first, in a chain

Order `catch`/`except`/`rescue` clauses from the most specific subclass to the base class, with a separate clause for each category you handle differently. The SDK defines a distinct class per status for exactly this reason; a single broad catch-all discards that information.

```python
try:
    msg = client.messages.create(...)
except anthropic.NotFoundError as e:          # 404 - e.g. bad model ID
    ...
except anthropic.RateLimitError as e:         # 429 - still rate limited after the SDK's retries
    ...
except anthropic.APIStatusError as e:         # any other non-2xx HTTP response
    print(e.status_code, e.message)
except anthropic.APIConnectionError as e:     # network failure before a response
    ...
```

The same chain shape applies in every SDK except Go and Rust: TypeScript `instanceof Anthropic.NotFoundError` -> `RateLimitError` -> `APIConnectionError` -> `APIError` (check `APIConnectionError` before `APIError` - it's a subclass of `APIError`, and in Python a sibling of `APIStatusError`); Ruby `rescue Anthropic::Errors::NotFoundError` -> `...::RateLimitError` -> `...::APIStatusError`; Java `catch (NotFoundException) ... catch (RateLimitException) ... catch (AnthropicServiceException)`; C# `catch (AnthropicNotFoundException) ... catch (AnthropicRateLimitException) ... catch (AnthropicServiceException)`; PHP `catch (NotFoundException) ... catch (RateLimitException) ... catch (APIStatusException)`.

### Go - `errors.As` then branch on status

The Go SDK returns a single `*anthropic.Error` for all non-2xx responses. Unwrap it with `errors.As`, then branch on `StatusCode`, or on `ErrorCode()` for one error code:

```go
_, err := client.Messages.New(ctx, params)
if err != nil {
    var apierr *anthropic.Error
    if errors.As(err, &apierr) {
        switch apierr.StatusCode {
        case 404:
            // bad model ID / resource
        case 429:
            // still rate limited after the SDK's retries
        default:
            // other API error - apierr.StatusCode, apierr.RequestID
        }
    } else {
        // transport-level error (*url.Error wrapping *net.OpError, etc.)
    }
}
```

### Error `.type` Field

All `APIStatusError` subclasses expose the type (Python: `.type`, TypeScript: `.type`, Java 3.5.0+: `.type()`, Go: `.Type()`, Ruby: `.type` (a Symbol), PHP 1.5.0+: `getType()`, C# 13.5.0+: `.Type?.Raw()`): the API error type string (e.g., `"invalid_request_error"`, `"authentication_error"`, `"rate_limit_error"`, `"overloaded_error"`). Java's `.errorType()`, PHP's `->type` and C#'s `.ErrorType` are deprecated. Classify errors by this type or the status code. `"billing_error"` is a 402 and `"permission_error"` is a 403.

```python
except anthropic.APIStatusError as e:
    if e.type == "rate_limit_error":
        # handle rate limiting
    elif e.type == "overloaded_error":
        # handle overload
```

### Error codes

Some errors also carry `error.details.error_code`, a stable string naming one cause inside an `error.type`. On the Messages API, a 429 `rate_limit_error` with `enforced_spend_limit_reached` is the monthly spend cap, not a rate limit, so requests fail until access resumes. Not every error has a code and the set grows, so fall back to `type` on a missing or unknown code. `https://platform.claude.com/docs/en/api/$shared.md` lists the public codes under `ErrorDetails`. This isn't the `error_code` in a server tool's result block.

| SDK (first version) | Example class (Go: constant) | Read the code | `error.details` |
|---|---|---|---|
| Python (2.5.0) | `anthropic.EnforcedSpendLimitReachedError` | `e.error_code` | `e.details` |
| TypeScript (1.5.0) | `Anthropic.EnforcedSpendLimitReachedError` | `err.errorCode` | `err.details` |
| Go (2.6.0) | `anthropic.ErrorCodeEnforcedSpendLimitReached` | `apierr.ErrorCode()` | `apierr.Details` |
| Java (3.5.0) | `com.anthropic.models.EnforcedSpendLimitReachedException` | `e.errorCode()` | `e.errorDetails()` |
| C# (13.5.0) | `Anthropic.Models.AnthropicEnforcedSpendLimitReachedException` | `e.ErrorCode` | `e.Details` |
| Ruby (2.5.0) | `Anthropic::EnforcedSpendLimitReachedError` | `e.error_code` (a Symbol) | `e.details` |
| PHP (1.5.0) | `Anthropic\EnforcedSpendLimitReachedException` | `$e->getErrorCode()` | `$e->getDetails()` |

- A code's class subclasses its status class, so catch it first. The import path differs by code (in Python, from the package root to modules under `anthropic.types`). A method's doc comment lists the code classes it declares.
- An unknown code gets the status class with the code still set. Branch on the code or the class, never on the type of `details`.
- A beta-only code's class has a `Beta` prefix (in PHP, often only a `Beta` namespace). The plan is to rename it at GA, which will break code that names it.
- With no code, fall back to the type or status, never to the message.

### Errors in a stream

An error event in a stream isn't retried, so handle it yourself. It raises a general class, even for a rate limit: Python and Ruby `APIStatusError`, PHP `APIStatusException`, Java `SseException`, TypeScript `APIError`, C# `AnthropicSseException`, and Go returns `*anthropic.Error` from `stream.Err()`. Its status is 200 or unset, so branch on its type or code.
