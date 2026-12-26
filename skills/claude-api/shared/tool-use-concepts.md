# Tool Use Concepts

This file covers the conceptual foundations of tool use with the Claude API. For language-specific code examples, see the `python/`, `typescript/`, or other language folders. For decision heuristics on which tools to expose, how to manage context in long-running agents, and caching strategy, see `agent-design.md`.

## User-Defined Tools

### Tool Definition Structure

> **Note:** When using the Tool Runner (beta), tool schemas are generated automatically from your function signatures (Python), Zod schemas (TypeScript), annotated classes (Java), `jsonschema` struct tags (Go), or `BaseTool` subclasses (Ruby). The raw JSON schema format below is for the manual approach - including PHP's `BetaRunnableTool`, which wraps a run closure around a hand-written schema - or SDKs without tool runner support.

Each tool requires a name, description, and JSON Schema for its inputs:

```json
{
  "name": "get_weather",
  "description": "Get current weather for a location",
  "input_schema": {
    "type": "object",
    "properties": {
      "location": {
        "type": "string",
        "description": "City and state, e.g., San Francisco, CA"
      },
      "unit": {
        "type": "string",
        "enum": ["celsius", "fahrenheit"],
        "description": "Temperature unit"
      }
    },
    "required": ["location"]
  }
}
```

**Best practices for tool definitions:**

- Use clear, descriptive names (e.g., `get_weather`, `search_database`, `send_email`)
- Write detailed descriptions - Claude uses these to decide when to use the tool. Be **prescriptive about *when* to call it**, not just what it does (e.g. "Call this when the user asks about current prices or recent events"). On recent Opus models, which reach for tools more conservatively, trigger conditions in the description give measurable lift in should-call rate.
- Include descriptions for each property
- Use `enum` for parameters with a fixed set of values
- Mark truly required parameters in `required`; make others optional with defaults

---

### Eager input streaming (default for streaming requests with client tools)

By default the API **buffers and validates each tool-input parameter** before it emits any `input_json_delta` for it. For a small `{"location": "Paris"}` that is invisible; for a tool that takes a file body, a code block, or a document, nothing arrives until the whole parameter is generated (a 20K-token parameter is a multi-minute silent gap on the stream). Setting `eager_input_streaming: true` on the tool turns off that buffering for that tool: fragments stream as they are generated, the first fragment arrives immediately, and the fragments are longer. The events are the same (`content_block_start` -> `input_json_delta` × N -> `content_block_stop`) - only the timing and the validation guarantee change. On Claude Opus 5.6 and Claude Sonnet 5.6, a tool that also sets `strict: true` is still checked, and its input can arrive all at once at the end.

**Default rule:** when a request is streamed (`client.messages.stream(...)`, `stream=True`, tool runner with streaming on) and defines user-defined tools, set `eager_input_streaming: true` on each of those tools. Do not set it on non-streaming requests (it is ignored), on server tools (`web_search`, `code_execution`, `mcp_toolset`, etc. - it is not a valid field there), or when the client has no way to handle invalid JSON.

```json
{
  "name": "write_file",
  "description": "Write text to a file",
  "eager_input_streaming": true,
  "input_schema": {
    "type": "object",
    "properties": {
      "path": {"type": "string"},
      "contents": {"type": "string", "description": "Full file contents"}
    },
    "required": ["path", "contents"]
  }
}
```

Tool runner: Python `@beta_tool(eager_input_streaming=True)` passes it through. TypeScript `betaZodTool()` and `betaTool()` take it as an option in `@anthropic-ai/sdk` 0.136.0 and later; on older versions use `const tool = { ...betaZodTool({...}), eager_input_streaming: true }`. Go/Java/Ruby/C#/PHP: the field is on the tool param type (`EagerInputStreaming`, `.eagerInputStreaming(true)`, `'eagerInputStreaming' => true`, `eager_input_streaming:`; in a Ruby `BaseTool`, `tool_options eager_input_streaming: true`).

**What you give up, and how to handle it.** Without buffering the API does not validate or coerce the parameter, so the accumulated `partial_json` can be (a) cut off at `max_tokens` mid-parameter or (b) invalid JSON the model emitted. Both SDKs accumulate it with a *tolerant* partial-JSON parser, so malformed input often comes back as a silently truncated object (an unescaped inner quote ends the string early; trailing garbage is dropped) rather than an exception. Do not rely on an exception. Always:

1. **Validate the parsed input against the tool's schema before running the tool.** TS `betaZodTool` (Zod) and Python `@beta_tool` on a function with typed parameters do this for you and never call `run` on input that fails. Java's annotated classes, Go's struct tags and Ruby's `BaseTool` let a missing required field through, and TS `betaTool()` and PHP's `BetaRunnableTool` hand `run` whatever was parsed - so with those, validate inside `run` (or leave `eager_input_streaming` off for that tool). In a manual loop, validate yourself (`schema.safeParse(block.input)` in TS, a pydantic model or explicit type checks in Python) and treat a failure exactly like invalid JSON. A raw SSE / cURL client should `JSON.parse` the accumulated fragments strictly and then validate.
2. Run tools only when `stop_reason == "tool_use"`. Any other stop can cut a `tool_use` off mid-input, and a truncated input usually parses as a valid partial object, so this is what catches it. On `max_tokens`, retry with a higher `max_tokens`; on `model_context_window_exceeded`, shorten the conversation; on `refusal`, stop. The same goes for `schema_enforcement_failed` (When output doesn't match the schema, below). On `pause_turn`, continue the turn without running any tools.
3. Still guard the exceptions the SDKs do raise for JSON they cannot parse at all: **Python** raises `ValueError` from the stream iterator (wrap the `with client.messages.stream(...)` block); **TypeScript** materializes the input at `content_block_stop`, so the error rejects whatever you are awaiting at that moment - the `for await (const event of stream)` loop if you iterate events, otherwise `await stream.finalMessage()` - so wrap the whole consumption of the stream (iteration and final read together), as the Python guidance wraps the whole `with` block; the **tool runners** surface the same error from their iteration (wrap the loop). Catch only that error - rethrow the SDK's typed API errors (`RateLimitError`, `AuthenticationError`, ...) so an auth or rate-limit failure is not mistaken for bad JSON - and cap retries.
4. When validation fails and you still hold the `tool_use` block (manual loop after `finalMessage()` / `get_final_message()`, raw SSE), do not run the tool; return the raw text to Claude as an error result so it can retry:

```json
{
  "type": "tool_result",
  "tool_use_id": "toolu_01...",
  "is_error": true,
  "content": "{\"INVALID_JSON\": \"<the unparseable input you received>\"}"
}
```

When the SDK raised before the block completed (Python stream, either tool runner), there is no `tool_use_id` to answer, so re-issue the request instead.

Build that wrapper with the JSON library (not string concatenation) so quotes in the bad input are escaped. With the buffered default the server would have delivered the same broken parameter as a single string value instead; eager mode moves that failure to the client, it does not create it.

**Availability:** Claude API, Claude Platform on AWS, Claude Models on Google Cloud (Anthropic managed), Amazon Bedrock, Vertex AI, and Microsoft Foundry for all models (`shared/platform-availability.md`). Older Amazon Bedrock deployments (Opus 4.5 / 4.6, Sonnet 4.0 / 4.5, Haiku 4.5) have returned 400 on the field - drop it there if they do. Any proxy or gateway in front of the API may likewise reject it; if the user's code points at a custom `base_url`, leave it off unless they confirm the upstream is the real API.

---

### Tool Choice Options

Control when Claude uses tools:

| Value                             | Behavior                                      |
| --------------------------------- | --------------------------------------------- |
| `{"type": "auto"}`                | Claude decides whether to use tools (default) |
| `{"type": "any"}`                 | Claude must use at least one tool             |
| `{"type": "tool", "name": "..."}` | Claude must use the specified tool            |
| `{"type": "none"}`                | Claude cannot use tools                       |

Any `tool_choice` value can also include `"disable_parallel_tool_use": true` to force Claude to use at most one tool per response. By default, Claude may request multiple tool calls in a single response.

**Claude Fable 5.2, Claude Mythos 5.2, Claude Fable 5.1, Claude Mythos 5.1, Claude Opus 5.6, Claude Opus 5.5, Claude Sonnet 5.6, and Claude Sonnet 5.5 reject forced tool use:** `{"type": "any"}` and `{"type": "tool", "name": ...}` return a 400 there (`tool_choice: type "tool" and "any" are not supported for this model.` - on `count_tokens` and Batches too). It is a model-specific restriction (Claude Fable 5 and Claude Opus 5 accept them). Because `auto` does not guarantee a call, check that one was made and retry if it wasn't. Use `{"type": "auto"}` and state the expectation in the prompt ("Use the get_weather tool to answer") - `strict: true` on the tool keeps the arguments schema-valid when `stop_reason` is `tool_use` - or structured outputs (`output_config.format`) when the forced call only existed to extract JSON. `auto` and `none` are unaffected; `disable_parallel_tool_use` with `auto` still means at most one call (the "exactly one" combination with `any`/`tool` is gone). Combining `tool_choice` `any` with `strict: true` applies only on models that support forced tool use. See `shared/model-migration.md` -> Migrating to Claude Fable 5.1 from Claude Fable 5.

---

### Tool Runner vs Manual Loop

**Tool Runner (Recommended over the manual loop):** The SDK's tool runner handles the agentic loop automatically - it calls the API, detects tool use requests, executes your tool functions, feeds results back to Claude, and repeats until Claude stops calling tools. Available in Python, TypeScript, Java, Go, Ruby, PHP, and C# SDKs (beta); in Rust, use the manual loop. Those seven SDKs also turn an MCP server's tools into runner tools, so don't write that bridge - see `{lang}/claude-api/tool-use.md`. **Default to the tool runner** for any custom-tool agent on the Messages API, unless it needs human-in-the-loop approval, custom logging or conditional execution (Manual Agentic Loop, below). Async tools (a slow tool call answered right away with `status: "running"`) are another exception: the tool runner doesn't support them, so write the loop yourself from `shared/async-tools.md`.

**The tool runner is not a black box.** Each iteration yields the assistant message *before* the tools run and lets you intervene, so many control needs are covered without hand-writing the loop:

- **Error interception** - inspect the tool result before it returns to Claude (`generate_tool_call_response()` / `generateToolResponse()`); stop early or handle it yourself.
- **Result modification** - mutate the tool result before it goes back (e.g. add `cache_control` for prompt caching, or transform the output).
- **Per-turn retries / param changes** - e.g. bump `max_tokens` and re-run a truncated turn; bound the whole loop with `max_iterations`.
- **Streaming and compaction** are both supported. For compaction, use server-side compaction (beta `compact-2026-01-12`, a `compact_20260112` edit in `context_management`), or compact when you choose with `compact_before_next_turn()` (`anthropic` 1.7.0 and later) / `compactBeforeNextTurn()` (`@anthropic-ai/sdk` 0.127.0 and later); these two need the beta `compact-2026-09-04` instead, and the Availability section of `https://platform.claude.com/docs/en/build-with-claude/compaction-on-demand` names its models and platforms. The runner's old client-side compaction option is gone from Python 1.0.0 and from the TypeScript and Ruby releases that send API version `2026-10-21`.
- **Human-in-the-loop approval / gating** - the exception: use the manual loop (below). If you stay on the runner, gate inside the tool's run function (return a "user declined" result instead of executing), which works in every SDK. In some SDKs you can also deny a call from the loop (a take-over): inspect the tool call in the yielded message, then send the assistant message and a `tool_result` for every call yourself. Limit the number of turns. **In Python and C# the function still runs after a take-over, and Go has no take-over**, so gate inside the function there (table below).

These hooks are SDK helper features, not separate API parameters. Each `{lang}/claude-api/tool-use.md` shows that SDK's approval gate; other helper names are in the per-language SDK repo listed in `shared/live-sources.md` -> *Anthropic SDK Repositories*.

| SDK | Take over from the loop | Does that stop the function? |
|---|---|---|
| TypeScript | `runner.pushMessages({ role: "assistant", content: message.content }, { role: "user", content: toolResults })` | Yes, if you push a `tool_result` for every call. If you push only the assistant turn, the tools still run |
| Java | `runner.setNextParams(...)` | Yes |
| PHP | `$runner->pushMessages(['role' => 'assistant', 'content' => $message->content], ['role' => 'user', 'content' => $toolResults])` | Yes, if you push a `tool_result` for every call. If you push only the assistant turn, the tools still run |
| Ruby | `runner.feed_messages({ role: "assistant", content: message.content }, { role: "user", content: tool_results })` inside `each_message` | Yes, but `max_iterations` doesn't count those turns, so count them yourself |
| Python | `runner.append_messages(message, tool_results)` | No: the function runs; leaving the loop (`break`) stops it, but the call stays pending, so call `runner.close()` before you leave |
| C# | `runner.PushMessages(...)` | No: gate in `Run` and return a "user declined" result |
| Go | None: `AppendMessages` doesn't take over | No: gate in the tool's handler |

**Don't drop to a manual loop because of these misconceptions:**

- The tool runner does not require Zod/Pydantic - `betaTool()` (TS) and `@beta_tool` (Python) accept raw JSON Schema; other SDKs use plain structs/maps/classes.
- The runner makes detecting the final turn *easier*, not harder - iteration ends when Claude stops calling tools, and the last yielded message is the final response. Most SDKs also offer a one-shot variant (`runner.until_done()` / `runner.runUntilDone()` / `RunToCompletion()`).

**Manual Agentic Loop:** Use this for human-in-the-loop approval, custom logging, or conditional execution, as the tool runner page recommends (`https://platform.claude.com/docs/en/agents-and-tools/tool-use/tool-runner.md`). Also reach for it when you want to own the *entire* loop - you need control the runner does not expose (e.g., a custom transport, request shapes the SDK cannot build, per-token streaming on SDKs whose runner does not support it), you'd rather not take the beta dependency, or your control flow doesn't fit the runner's per-turn hooks (e.g. interleaving unrelated work mid-loop). Error interception and result modification don't require it - the tool runner covers those (above). Loop while `stop_reason` is `tool_use` or `pause_turn` (or `compaction`, if you set `pause_after_compaction`), run tools only at `tool_use`, append those turns' full `response.content` to preserve tool_use blocks, and ensure each `tool_result` includes the matching `tool_use_id`.

**Async tools need the manual loop**, and their loop doesn't stop at `end_turn` while a call is running, so that it can send the call's result. See `shared/async-tools.md`.

**Async tools and preserved thinking:** Running results and late results pass the prefix check. Some edits can fail it, such as these: adding the wait tool entry or editing it; editing a result that comes before a response with a thinking block; after a compaction summary, dropping or editing a call that was still running at that point or the call's latest result before it. The outcome of a failed prefix check depends on the model (`shared/preserved-thinking-migration.md`).

**Stop reasons for server-side tools:** When using server-side tools (code execution, web search, etc.), the API runs a server-side sampling loop. If this loop reaches its iteration limit, the response will have `stop_reason: "pause_turn"`. To continue, append the response to `messages` as a new assistant message, unchanged, and make another API request - the server will resume where it left off. Keep every paused response: a later response can open with the result of a tool call from an earlier one, and the API returns a 400 if that tool call is missing. Do NOT add an extra user message like "Continue." - the API detects the trailing `server_tool_use` block and knows to resume automatically.

```python
# Put this block right after every request, before other stop_reason checks
for _ in range(5):  # cap the resumes to prevent infinite loops
    if response.stop_reason != "pause_turn":
        break
    messages.append({"role": "assistant", "content": response.content})
    # Make another API request - server resumes automatically
    # (once a response has a container, also pass container=<last container.id>)
    response = client.messages.create(
        model="claude-opus-5-6", max_tokens=16000, messages=messages, tools=tools
    )
if response.stop_reason == "pause_turn":
    raise RuntimeError("giving up: turn still paused after 5 resumes")
```

**Note:** the Python and TypeScript tool runners resume `pause_turn` by themselves from `anthropic` 1.1.0 and `@anthropic-ai/sdk` 0.121.0, and each resume counts toward `max_iterations`. Earlier releases end the runner on a paused turn and return it as the final message, with no error; handle `pause_turn` in a manual loop there. See each language's `tool-use.md`.

If your loop already handles `pause_turn` by appending the response and sending the request again, as the Python, TypeScript, C#, Go and PHP loops in `{lang}/claude-api/tool-use.md` do, you don't need the block above, but still cap its resumes. In a manual loop, once a response has a `container` (code execution, including the web tools' dynamic filtering), send the last `container.id` you received as `container` on every later request. A later response may have no `container`: keep the ID you have. Without it, the resumed turn runs in a new container and files written before the pause are gone. With Skills, send `container={"id": <id>, "skills": [...]}`. For the full guide, see: `https://platform.claude.com/docs/en/build-with-claude/handling-stop-reasons`

> **Security:** The tool runner executes your tool functions automatically whenever Claude requests them. For tools with side effects (sending emails, modifying databases, financial transactions), validate inputs and gate destructive operations behind human approval. Use the manual loop for this, and gate inline before calling the function. If you already use the tool runner, gate as described under Tool Runner vs Manual Loop.

---

### Handling Tool Results

When Claude uses a tool, the response contains a `tool_use` block. You must:

1. Execute the tool with the provided input
2. Send the result back in a `tool_result` message
3. Continue the conversation

**Error handling in tool results:** When a tool execution fails, set `"is_error": true` and provide an informative error message. Claude will typically acknowledge the error and either try a different approach or ask for clarification.

**Multiple tool calls:** Claude can request multiple tools in a single response. Handle them all before continuing - send all results back in a single `user` message. With async tools, a slow call's result in that message is a running result, and its outcome follows in a later message (`shared/async-tools.md`).

---

## Server-Side Tools: Code Execution

The code execution tool lets Claude run code in a secure, sandboxed container. Unlike user-defined tools, server-side tools run on Anthropic's infrastructure - you don't execute anything client-side. Just include the tool definition and Claude handles the rest.

### Key Facts

- Runs in an isolated container (1 CPU, 5 GiB RAM, 5 GiB disk)
- No internet access (fully sandboxed)
- Python 3.11 with data science libraries pre-installed
- Containers persist for 30 days and can be reused across requests
- Free when used with web search/web fetch tools; otherwise $0.05/hour after 1,550 free hours/month per organization

### Tool Definition

The tool requires no schema - just declare it in the `tools` array:

```json
{
  "type": "code_execution_20260120",
  "name": "code_execution"
}
```

Claude automatically gains access to `bash_code_execution` (run shell commands) and `text_editor_code_execution` (create/view/edit files).

### Pre-installed Python Libraries

- **Data science**: pandas, numpy, scipy, scikit-learn, statsmodels
- **Visualization**: matplotlib, seaborn
- **File processing**: openpyxl, xlsxwriter, pillow, pypdf, pdfplumber, python-docx, python-pptx
- **Math**: sympy, mpmath
- **Utilities**: tqdm, python-dateutil, pytz, sqlite3

No other packages can be installed at runtime: the container has no internet access.

### Supported File Types for Upload

| Type   | Extensions                         |
| ------ | ---------------------------------- |
| Data   | CSV, Excel (.xlsx/.xls), JSON, XML |
| Images | JPEG, PNG, GIF, WebP               |
| Text   | .txt, .md, .py, .js, etc.          |

### Container Reuse

Reuse containers across requests to maintain state (files, and Python variables with programmatic tool calling). Extract `container.id` from a response and pass it to subsequent requests.

### Response Structure

The response contains interleaved text and tool result blocks:

- `text` - Claude's explanation
- `server_tool_use` - What Claude is doing
- `bash_code_execution_tool_result` - Code execution output (check `return_code` for success/failure)
- `code_execution_tool_result` - Code execution output, possible when another tool in the request lists code execution in its `allowed_callers` (as `web_search_20260209` and later do by default). An `encrypted_code_execution_result` inside it has `encrypted_stdout` instead of `stdout`
- `text_editor_code_execution_tool_result` - File operation results

> **Security:** Always sanitize filenames with `os.path.basename()` / `path.basename()` before writing downloaded files to disk to prevent path traversal attacks. Write files to a dedicated output directory.

---

## Server-Side Tools: Web Search and Web Fetch

Web search and web fetch let Claude search the web and retrieve page content. They run server-side - just include the tool definitions and Claude handles queries, fetching, and result processing automatically.

### Tool Definitions

```json
[
  { "type": "web_search_20260318", "name": "web_search" },
  { "type": "web_fetch_20260318", "name": "web_fetch" }
]
```

### Dynamic Filtering (Claude 4.6 and later models, Fable and Mythos included)

`web_search_20260209`, `web_fetch_20260209` and later versions support **dynamic filtering** - Claude writes and executes code to filter search results before they reach the context window, improving accuracy and token efficiency. Dynamic filtering is built into these tool versions and activates automatically; you do not need to separately declare the `code_execution` tool or pass any beta header. `web_fetch_20260309` and later also accept `use_cache: false` to bypass the fetch cache - use it only when the user asks for fresh content or the page changes quickly.

```json
{
  "tools": [
    { "type": "web_search_20260318", "name": "web_search" },
    { "type": "web_fetch_20260318", "name": "web_fetch" }
  ]
}
```

Without dynamic filtering, the previous `web_search_20250305` version is also available.

> **Note:** When your application also needs code execution for its own purposes (data analysis, file processing, visualization), include `code_execution_20260120` or later alongside web tools dated `_20260209` or later; the API rejects older code execution versions alongside them.

---

## Server-Side Tools: Programmatic Tool Calling

With standard tool use, each tool call is a round trip: Claude calls, the result enters Claude's context, Claude reasons, then calls the next tool. Chained calls accumulate latency and tokens - most of that intermediate data is never needed again.

Programmatic tool calling lets Claude compose those calls into a script. The script runs in the code execution container; when it invokes a tool, the container pauses, the call executes, and the result returns to the running code (not to Claude's context). The script processes it with normal control flow. Only the final output returns to Claude. Use it when chaining many tool calls or when intermediate results are large and should be filtered before reaching the context window.

For full documentation, fetch:

- URL: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/programmatic-tool-calling`

---

## Server-Side Tools: Tool Search

The tool search tool lets Claude dynamically discover tools from large libraries without loading all definitions into the context window. Use it when you have many tools but only a few are relevant to any given request. Discovered tool schemas are appended to the request, not swapped in - this preserves the prompt cache (see `agent-design.md` §Caching for Agents).

For full documentation, fetch:

- URL: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/tool-search-tool`

---

## Mid-conversation tool changes (Beta)

**Beta header `inline-tools-2026-09-15` (by value or by reference) or `mid-conversation-tool-changes-2026-07-01` (by reference; the only one on Bedrock Mantle and Vertex); Claude Opus 5, Claude Opus 5.6, Claude Opus 5.5, Claude Opus 4.8, Claude Fable 5, Claude Fable 5.1, Claude Fable 5.2, Claude Mythos 5, Claude Mythos 5.1, Claude Mythos 5.2, Claude Sonnet 5.6, Claude Sonnet 5.5, and Claude Haiku 5.5 - not Claude Sonnet 5; availability: `shared/platform-availability.md`.** Normally `tools` is fixed for a conversation's lifetime - editing it changes the very front of the prompt prefix and invalidates the entire cache (see `prompt-caching.md` § Invalidation hierarchy). This feature lets you add and remove tools between turns while the cached prefix survives.

Both operations are content blocks on a `{"role": "system", ...}` message appended to `messages[]`. On the Claude API, Claude Platform on AWS, Claude Models on Google Cloud (Anthropic managed) and Microsoft Foundry, `inline-tools-2026-09-15` covers these changes too, and a `tool_addition` can carry a full definition instead (below). These examples name a tool with a `tool_reference`:

```python
# Removal - must sit immediately before an assistant message, or last in messages.
{"role": "system", "content": [
    {"type": "tool_removal", "tool": {"type": "tool_reference", "name": "get_weather"}},
]}

# Addition - surfaces a tool declared up front with defer_loading.
{"role": "system", "content": [
    {"type": "tool_addition", "tool": {"type": "tool_reference", "name": "get_forecast"}},
]}
```

**A tool you add by reference must already be declared in `tools[]`, with `"defer_loading": True` if it starts hidden.** Deferred tools are known to the request but not loaded into the model's context until a `tool_addition` surfaces them:

```python
tools = [
    {"name": "get_weather", "description": "Get weather",
     "input_schema": {"type": "object", "properties": {"city": {"type": "string"}}}},
    {"name": "get_forecast", "description": "Get 5-day forecast",
     "input_schema": {"type": "object", "properties": {"city": {"type": "string"}}},
     "defer_loading": True},
]
```

**To change a tool's definition**, under `inline-tools-2026-09-15` (Claude API, Claude Platform on AWS, Claude Models on Google Cloud (Anthropic managed), Microsoft Foundry) send a `tool_addition` whose `tool` is `{"type": "tool_definition", "definition": {...}}`: it replaces the earlier definition of that name from there on, and `tools[]` stays as first sent (`shared/preserved-thinking-migration/causes.md`). During the beta, the computer use and browser use tools can't be defined this way: declare those in `tools` and add them by reference. Without that beta, no block can change a tool under the same name: keep each tool's text frozen for the conversation and roll new text out in a new conversation. Editing the entry in `tools[]` restarts the cache and invalidates earlier thinking blocks: sending them back returns a 400 on every account on Claude Opus 5.6, Claude Sonnet 5.6, Claude Fable 5.2 and Claude Mythos 5.2, and possibly on other models that run the check (`shared/error-codes.md`).

> Warning: Earlier previews used a different beta header and different block shapes; both are deprecated. Use `inline-tools-2026-09-15` or `mid-conversation-tool-changes-2026-07-01` with `tool_addition` / `tool_removal`.

The SDKs type these blocks on `client.beta.messages`.

**Choosing between this and tool search:** tool search is for *discovery* - Claude finds what it needs from a large library on its own. Mid-conversation tool changes are for *control* - your application decides the tool set has changed (a mode switch, a resource that became available, a capability you want to revoke) and says so explicitly.

---

## Agent Skills (Messages API)

Agent Skills package task-specific instructions and files that Claude loads when relevant (e.g., the Anthropic pre-built `pptx`, `xlsx`, `pdf`, `docx` skills). On the **Messages API**, skills are enabled via the `container` parameter alongside the code-execution tool - this is **not** the Managed Agents surface and does **not** use `client.beta.agents` / `sessions` / `environments`. Availability: see `shared/platform-availability.md`.

Required on each request:

1. `client.messages.create(...)` - no beta header.
2. `container={"skills": [{"type": "anthropic", "skill_id": "<id>", "version": "latest"}]}` - the skills list selects which skills are available inside the execution container.
3. `tools=[{"type": "code_execution_20260521", "name": "code_execution"}]` - skills execute via code execution in the container.

```python
response = client.messages.create(
    model="claude-opus-5-6", max_tokens=16000,
    container={"skills": [{"type": "anthropic", "skill_id": "pptx", "version": "latest"}]},
    tools=[{"type": "code_execution_20260521", "name": "code_execution"}],
    messages=[{"role": "user", "content": "Create a 3-slide presentation on X"}],
)
```

Generated files (`.pptx`, `.xlsx`, ...) are written inside the container; the response carries a file ID for each. Download by passing that ID to the Files API (`client.files.download(file_id)` / `GET /v1/files/{id}/content`).

List available skills via `GET /v1/skills` (no beta header).

---

## MCP Connector (Beta)

The MCP connector lets Claude call tools hosted on a remote MCP server directly from the Messages API - Anthropic makes the MCP connection server-side. Requires beta flag `mcp-client-2025-11-20` on `client.beta.messages.create(...)`. Availability: see `shared/platform-availability.md`.

**Two parameters are required together:**

- `mcp_servers` - array of server connection definitions: `[{"type": "url", "url": "<server URL>", "name": "<server-name>", "authorization_token": "<optional>"}]`
- `tools` - must include an `mcp_toolset` entry that references the server by name: `[{"type": "mcp_toolset", "mcp_server_name": "<server-name>"}]`

The `mcp_server_name` in the toolset must match a `name` in `mcp_servers`. Keep names short, with only ASCII letters, digits, hyphens and underscores: others can return a 400 on Claude Opus 5.6 and Claude Sonnet 5.6. Omitting the `mcp_toolset` entry is rejected as a validation error - every server in `mcp_servers` must be referenced by exactly one toolset.

```python
client.beta.messages.create(
    model="claude-opus-5-6", max_tokens=1024,
    betas=["mcp-client-2025-11-20"],
    mcp_servers=[{"type": "url", "url": "https://example/sse", "name": "example-mcp"}],
    tools=[{"type": "mcp_toolset", "mcp_server_name": "example-mcp"}],
    messages=[...],
)
```

**In multi-turn code, pin the tool list.** On Claude Opus 5.6, Claude Sonnet 5.6, Claude Fable 5.2 and Claude Mythos 5.2, a change to a server's tools counts as a history edit, so the next request can return a 400. Send beta `mcp-client-2026-09-15` instead, on every request, and pass each assistant message back unchanged, its `mcp_tool_listing` blocks included; code that reads `content[0]` must skip them. That beta is on the Claude API and Claude Models on Google Cloud (Anthropic managed). Elsewhere, set `thinking.block_binding.prefix_mismatch_behavior: "drop_block"` (beta `thinking-binding-controls-2026-08-01`, where the platform offers it), which drops the affected thinking blocks.

Go uses the typed constant `anthropic.AnthropicBetaMCPClient2025_11_20`; the older `...2025_04_04` constant is deprecated.

Optional toolset fields: `default_config` (defaults for all tools, e.g. `{"enabled": false}` for allowlist mode) and `configs` (per-tool overrides keyed by tool name).

---

## Tool Use Examples

Add `input_examples` to a tool definition to show Claude how to call it: when to include optional parameters, which formats to use, how to structure nested inputs. It is a plain field on the normal `tools` entry, so it needs no beta header and no beta namespace.

```json
{
  "name": "get_weather",
  "description": "Get the current weather for a location",
  "input_schema": {
    "type": "object",
    "properties": {"location": {"type": "string"}, "unit": {"type": "string", "enum": ["celsius", "fahrenheit"]}},
    "required": ["location"]
  },
  "input_examples": [{"location": "San Francisco, CA", "unit": "fahrenheit"}, {"location": "New York, NY"}]
}
```

Validate each example against `input_schema` yourself: the API usually returns a 400 for an invalid one, but not always (for example, it may not check when the schema uses `pattern`). Examples work on user-defined tools and Anthropic-defined client tools, but not on server tools or the computer use and browser use toolsets. They add to prompt tokens: about 100 for an example with a few flat values, about 200 for one with nested objects.

For full documentation, fetch:

- URL: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/define-tools.md`

---

## Client-Side Tools: Computer Use

Computer use lets Claude interact with a desktop environment (screenshots, mouse, keyboard). It is a client-side tool - your application provides the environment and executes the actions Claude requests; Anthropic processes the screenshots and action requests in real time but does not host the environment or retain the data.

Computer use requires a sandboxed computing environment, such as a dedicated virtual machine or container with minimal privileges (`https://platform.claude.com/docs/en/agents-and-tools/tool-use/computer-use-tool#security-considerations`).

In Python and TypeScript, start with the SDK's computer toolset class (beta), which parses each action and builds its result: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/browser-use-sdk.md`.

**Two request shapes.** The current one is the **computer toolset** - GA, no beta header (models and platforms: the Computer Use row in `shared/live-sources.md`): one `tools` entry `{"type": "computer_toolset_20260801"}` with **no `name`** and no display dimensions, plus an optional `configs` map to turn member tools off (`{"zoom": {"enabled": false}}`; all 17 members, `zoom` included, are on by default). Claude's calls are `tool_use` blocks whose `name` is the member (`screenshot`, `left_click`, `type`, `zoom`, ...) carrying `"toolset_name": "computer"`, often several per turn; return one `tool_result` per call in the next `user` message, **each echoing `"toolset_name": "computer"`** (only `screenshot` / `zoom` need an image; `OK` suffices for the rest). Coordinates are in the pixel space of the full screenshots you return, also after a `zoom`, and screenshots must already fit the model's image limits. The earlier `computer_20251124` tool (beta `computer-use-2025-11-24`, a `name: "computer"` entry with `display_width_px` / `display_height_px`, actions in `input.action`) keeps working on the models and platforms that offer it, and the two forms can't share a request. **Claude Opus 5.5 accepts only the toolset on the Claude API and Google Cloud**: `computer_20251124` returns a 400 there, and Amazon Bedrock still accepts it (`shared/model-migration.md` -> Migrating to Claude Opus 5.5 -> Breaking change 4 has the request and agent-loop changes; test them on Claude Opus 5, which accepts both). **Claude Sonnet 5.5 accepts only the toolset on the Claude API and Google Cloud** (`computer_20251124` returns a 400 there; Amazon Bedrock still accepts it, and no platform accepts `computer_20250124`) - see `shared/model-migration.md` -> Migrating to Claude Sonnet 5.5 -> Breaking change 4. **Use the toolset on Claude Opus 5.6 and Claude Sonnet 5.6 too**: the earlier tools return a 400, on Amazon Bedrock as well.

**Claude Fable 5.2 and Claude Mythos 5.2 reject `computer_20251124` everywhere except Amazon Bedrock, and `computer_20250124` everywhere.** Wherever computer use is offered, including Claude Platform on AWS for Claude Fable 5.2, they take the toolset.

For full documentation (member reference, batch actions, scaling, the `computer_20251124` migration steps), fetch:

- URL: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/computer-use-tool.md`

---

## Client-Side Tools: Browser Use

The browser use tool lets Claude drive a browser your application runs. In Python and TypeScript, start with the SDK's browser toolset class (beta), which the tool runner can drive: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/browser-use-sdk.md`. The rest of this section is for handling the calls yourself. The tool runs on Claude Opus 4.8 and later, Sonnet 5 and later, Haiku 5.5, and Fable and Mythos models, and isn't available in Managed Agents. It is one `tools` entry, `{"type": "browser_toolset_20260801"}`, with **no `name`** and no beta header. Claude calls the toolset's member tools (`navigate`, `read_page`, `left_click`, `type`, `screenshot`, ...), often several per turn. Each call is a `tool_use` block whose `name` is the member tool, with `"toolset_name": "browser"` and only that tool's parameters in `input`. Run them in order and return one `tool_result` per call in the next `user` message, **each echoing `"toolset_name": "browser"`**; answer every call, or the next request is rejected. If a call fails, return `is_error: true` with a description for that block, stop there, and answer every later call in the turn with `is_error: true` and the exact text `Not executed: an earlier action in this turn failed.`

`javascript_exec`, `file_upload`, `read_console` and `read_network` are off by default. Turn one on with `configs`, as in `{"type": "browser_toolset_20260801", "configs": {"javascript_exec": {"enabled": true}}}`, only when your executor implements it and the task needs it. `javascript_exec` runs with the page's full privileges, so use it only in sessions that hold no credentials.

For full documentation (member reference, batch actions, targets and coordinates, tab state), fetch:

- URL: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/browser-use-tool.md`

---

## Context Editing

Context editing clears stale tool results and thinking blocks from the transcript as a long-running agent accumulates turns. Unlike compaction (which summarizes), context editing prunes - the cleared content is removed, not replaced. Use it when old tool outputs are no longer relevant and you want to keep the transcript lean without losing the conversation structure.

**Beta.** Use `client.beta.messages.*` with beta `context-management-2025-06-27`. Configure via `context_management.edits` with a strategy type of `clear_tool_uses_20250919` (clear old tool results; optional `clear_tool_inputs: true` also clears the tool_use params) or `clear_thinking_20251015` (clear thinking blocks). Claude Opus 5.6 and Claude Sonnet 5.6 get no warning before tool results are cleared, so test that they save what they need to memory in time, or list the tool in `exclude_tools`. The two strategies are **not** the compaction types - `compact_20260112` with beta `compact-2026-01-12` is the separate compaction feature.

For full documentation, fetch:

- URL: `https://platform.claude.com/docs/en/build-with-claude/context-editing`

---

## Server-Side Tools: Advisor (Beta)

The advisor tool pairs a faster, lower-cost **executor** model (the top-level `model` on the request) with a higher-intelligence **advisor** model (the `model` field inside the tool definition) that provides strategic guidance mid-generation. The executor does most of the token generation; the advisor is consulted for planning. Availability: see `shared/platform-availability.md`.

### Tool Definition

```json
{
  "type": "advisor_20260301",
  "name": "advisor",
  "model": "claude-opus-5-6"
}
```

Optional fields on the tool definition:

- `max_uses` - cap on advisor consultations per request. Exceeding it makes the `advisor_tool_result` block's `content` the error object `{"type": "advisor_tool_result_error", "error_code": "max_uses_exceeded"}` - the third member of the content union in the payload-shape table below.
- `max_tokens` - bounds the advisor's total output (thinking + text) per call. At the cap the result block carries `stop_reason: "max_tokens"` and a truncation note is appended to the advice the executor sees; the server also emits a remaining-tokens budget block in the advisor's prompt so it self-shapes toward the cap.
- `caching` - cache-control for the advisor's own prompt, same shape as a cache breakpoint: `"caching": {"type": "ephemeral", "ttl": "5m"}` (`ttl` is `"5m"` or `"1h"`, default `"5m"`). Each call writes a cache entry at that TTL so later calls in the conversation read the stable prefix. Omitted = advisor prompt not cached.

**The advisor model must be at least as capable as the executor.** An invalid pairing returns `400 invalid_request_error`. So does an advisor that requires data retention, such as Claude Opus 5.6, when the organization doesn't meet that requirement: use `claude-opus-5-5` there. Valid pairs:

| Executor (request `model`) | Valid advisor (tool `model`) |
|---|---|
| `claude-haiku-4-5` / `claude-sonnet-4-6` | `claude-mythos-5-2`, `claude-fable-5-2`, `claude-mythos-5-1`, `claude-fable-5-1`, `claude-mythos-5`, `claude-fable-5`, `claude-opus-5-6`, `claude-sonnet-5-6`, `claude-opus-5-5`, `claude-opus-5`, `claude-opus-4-8`, `claude-opus-4-7`, `claude-opus-4-6`, `claude-sonnet-5-5`, `claude-sonnet-5`, `claude-haiku-5-5`, or `claude-sonnet-4-6` |
| `claude-sonnet-5` / `claude-haiku-5-5` | `claude-mythos-5-2`, `claude-fable-5-2`, `claude-mythos-5-1`, `claude-fable-5-1`, `claude-mythos-5`, `claude-fable-5`, `claude-opus-5-6`, `claude-sonnet-5-6`, `claude-opus-5-5`, `claude-opus-5`, `claude-opus-4-8`, `claude-opus-4-7`, `claude-sonnet-5-5`, `claude-sonnet-5`, or `claude-haiku-5-5` |
| `claude-opus-4-6` | `claude-mythos-5-2`, `claude-fable-5-2`, `claude-mythos-5-1`, `claude-fable-5-1`, `claude-mythos-5`, `claude-fable-5`, `claude-opus-5-6`, `claude-sonnet-5-6`, `claude-opus-5-5`, `claude-opus-5`, `claude-opus-4-8`, `claude-opus-4-7`, `claude-opus-4-6`, `claude-sonnet-5-5`, `claude-sonnet-5`, or `claude-haiku-5-5` |
| `claude-opus-4-7` / `claude-opus-4-8` | `claude-mythos-5-2`, `claude-fable-5-2`, `claude-mythos-5-1`, `claude-fable-5-1`, `claude-mythos-5`, `claude-fable-5`, `claude-opus-5-6`, `claude-sonnet-5-6`, `claude-opus-5-5`, `claude-opus-5`, `claude-opus-4-8`, `claude-opus-4-7`, or `claude-sonnet-5-5` |
| `claude-opus-5-6` / `claude-sonnet-5-6` / `claude-opus-5-5` / `claude-opus-5` / `claude-fable-5` / `claude-mythos-5` | `claude-mythos-5-2`, `claude-fable-5-2`, `claude-mythos-5-1`, `claude-fable-5-1`, `claude-mythos-5`, `claude-fable-5`, `claude-opus-5-6`, `claude-opus-5-5`, or `claude-opus-5`; a `claude-sonnet-5-6` executor also accepts itself |
| `claude-fable-5-1` / `claude-mythos-5-1` | `claude-mythos-5-2`, `claude-fable-5-2`, `claude-mythos-5-1`, or `claude-fable-5-1` - and these executors (like `claude-opus-5-6`, `claude-sonnet-5-6` and `claude-opus-5-5`) reject forced `tool_choice`, so nudge the advisor call from the prompt |
| `claude-fable-5-2` / `claude-mythos-5-2` | `claude-mythos-5-2` or `claude-fable-5-2` only - any other advisor, `claude-fable-5-1` and `claude-mythos-5-1` included, returns a 400; these executors reject forced `tool_choice` too |
| `claude-sonnet-5-5` | `claude-mythos-5-2`, `claude-fable-5-2`, `claude-mythos-5-1`, `claude-fable-5-1`, `claude-mythos-5`, `claude-fable-5`, `claude-opus-5-6`, `claude-sonnet-5-6`, `claude-opus-5-5`, `claude-opus-5`, or `claude-sonnet-5-5` - Claude Opus 4.8 / 4.7 / 4.6, Claude Sonnet 5, and Sonnet 4.6 advisors return a 400; every accepted advisor returns the encrypted `advisor_redacted_result`, and this executor rejects forced `tool_choice`, so nudge the advisor call from the prompt |

> Warning: **The advisor's payload shape differs by advisor model.** The response block is always `advisor_tool_result`; what varies is its **`content`**, a discriminated union:
>
> | `content` type | Fields | When |
> |---|---|---|
> | `advisor_result` | `text`, `stop_reason` | Advisor returns plaintext (e.g. Opus 4.8) |
> | `advisor_redacted_result` | `encrypted_content`, `stop_reason` | Advisor returns encrypted output - Claude Opus 5.6, Claude Opus 5.5, Claude Opus 5, Claude Fable 5.2, Claude Mythos 5.2, Claude Fable 5.1, Claude Mythos 5.1, Claude Fable 5, Claude Mythos 5, Claude Sonnet 5.6, Claude Sonnet 5.5, Claude Haiku 5.5 |
> | `advisor_tool_result_error` | `error_code` | Consultation failed - `max_uses_exceeded`, `prompt_too_long`, `too_many_requests`, `overloaded`, `unavailable`, `execution_time_exceeded`, or `model_not_found` |
>
> So switch on `advisor_tool_result.content` type, not on the block type. Code that reads `.text` unconditionally gets nothing back from an advisor such as Claude Opus 5.6, because the payload is under `encrypted_content` instead - and you cannot read it, only replay it.

Call via `client.beta.messages.create(...)` with `betas=["advisor-tool-2026-03-01"]` (or the `anthropic-beta: advisor-tool-2026-03-01` header). In multi-turn conversations, append the full `response.content` - including any `advisor_tool_result` blocks - back to `messages` on the next turn. You can remove the advisor tool from `tools` on a later turn while the history still contains `advisor_tool_result` blocks: those blocks cause no error (keep sending the `advisor-tool-2026-03-01` beta header so they are accepted), and the model cannot call the advisor on that turn. Two things can still return a 400. While an advisor call is pending (after `pause_turn`, or `tool_use` in the same turn), a request without the tool returns a 400. And removing the tool, or changing its `model` or `caching`, is an edit to `tools` that invalidates the thinking blocks already in the history: where the history-editing check is enforced (on Claude Opus 5.6, Claude Sonnet 5.6, Claude Fable 5.2 and Claude Mythos 5.2, every account), that request returns a 400 unless `thinking.block_binding.prefix_mismatch_behavior` is `"drop_block"` (beta `thinking-binding-controls-2026-08-01`) on it and on every later request. So set `caching` once, and change or remove the advisor only in new conversations.

> **Advisor on Managed Agents:** CMA sessions support an advisor too, configured as the `advisor` member of the agent's `multiagent` block (`{"type": "enabled", "model": ...}`) rather than as a tool definition - no `max_uses`/`max_tokens`/`caching` options, and advice is delivered as thread events on the session's event stream rather than `advisor_tool_result` blocks. See `shared/managed-agents-multiagent.md` -> Advisor.

---

## Client-Side Tools: Memory

The memory tool enables Claude to store and retrieve information across conversations through a memory file directory. Claude can create, read, update, and delete files that persist between sessions.

### Key Facts

- Client-side tool - you control storage via your implementation
- Supports commands: `view`, `create`, `str_replace`, `insert`, `delete`, `rename`
- Operates on files in a `/memories` directory
- The Python, TypeScript, Java, and C# SDKs provide helper classes/functions for implementing the memory backend

> **Security:** Never store API keys, passwords, tokens, or other secrets in memory files. Be cautious with personally identifiable information (PII) - check data privacy regulations (GDPR, CCPA) before persisting user data. The reference implementations have no built-in access control; in multi-user systems, implement per-user memory directories and authentication in your tool handlers.

For full implementation examples, fetch:

- Docs: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/memory-tool.md`

---

## Client-Side Tools: Bash and Text Editor

The bash and text editor tools are **Anthropic-defined, schema-less** tools. Declare them by `type` and `name` only - the input schema is built into the model and cannot be modified. **Do not pass an `input_schema`**, and do not define a custom tool that happens to be named `"bash"` - that creates a user-defined tool without the built-in behavior.

Both are **client-executed**: Claude returns a `tool_use` block, your code performs the action locally, and you send back a `tool_result`. The API is stateless; your application maintains the shell session or filesystem between turns.

Anthropic hosts no sandbox for client-side tools. Any sandbox is yours to host, such as a container or a virtual machine for the bash tool (`https://platform.claude.com/docs/en/agents-and-tools/tool-use/bash-tool#security`).

### Bash tool declaration

```json
{"type": "bash_20250124", "name": "bash"}
```

| Language | Declaration |
|---|---|
| Python / TypeScript / Ruby / cURL | plain object `{"type": "bash_20250124", "name": "bash"}` |
| Go | `anthropic.ToolUnionParam{OfBashTool20250124: &anthropic.ToolBash20250124Param{}}` |
| Java | `.addTool(ToolBash20250124.builder().build())` from `com.anthropic.models.messages` |
| C# | `Tools = [new ToolBash20250124()]` from `Anthropic.Models.Messages` |
| PHP | `tools: [new \Anthropic\Messages\ToolBash20250124()]` |

Claude's `tool_use.input` contains either `{"command": "<string>"}` or `{"restart": true}`. Check for `restart` first (reset the session, return a confirmation string); otherwise run `command` and return combined stdout + stderr.

> **Security - commands are untrusted model output.** Run in an isolated environment (container, VM, or restricted user); apply an **allowlist** of permitted executables and reject shell operators (`&&`, `|`, `;`, `` ` ``, `$()`); set timeouts and resource limits; log every command. A blocklist is not sufficient.

### Text editor tool declaration

```json
{"type": "text_editor_20250728", "name": "str_replace_based_edit_tool"}
```

Optional field: `max_characters` to cap `view` output. Java exposes a typed `ToolTextEditor20250728` builder (`com.anthropic.models.messages`); other statically-typed SDKs follow the same naming pattern - see the Anthropic-Defined Tools section in `{lang}/claude-api/tool-use.md` for the exact class.

> **Security - `path` is untrusted model output. Confine every file operation to a fixed project root.** Before executing any command, resolve the model-supplied `path` to its canonical form and verify it remains within your project root; reject the request if it escapes (`..`, symlinks, absolute paths outside the root, URL-encoded traversal like `%2e%2e%2f`). Use your language's built-in path utilities (e.g., Python `pathlib.Path.resolve()` then check `.is_relative_to(root)`). Never call `open()` / `writeFile` / `unlink` directly on the raw `path` value.

`tool_use.input.command` is one of:

| `command` | Other inputs | Action |
|---|---|---|
| `view` | `path`, optional `view_range` | Return file contents or directory listing |
| `create` | `path`, `file_text` | Create/overwrite file with `file_text`. Create a backup if the file already exists. |
| `str_replace` | `path`, `old_str`, `new_str` | Replace exactly one occurrence; error if 0 or >1 matches |
| `insert` | `path`, `insert_line`, `insert_text` | Insert `insert_text` after line `insert_line` (0 = beginning of file) |

For both tools, on error return `{"type": "tool_result", "tool_use_id": "...", "content": "<error text>", "is_error": true}` so Claude can recover.

---

## Structured Outputs

Structured outputs hold Claude's responses to a specific JSON schema, so a response that finishes normally is valid and parseable. This is not a separate tool - it enhances the Messages API response format and/or tool parameter validation.

Two features are available:

- **JSON outputs** (`output_config.format`): Control Claude's response format
- **Strict tool use** (`strict: true`): Hold tool inputs to their schemas

**Supported models:** Claude Fable 5, Claude Mythos 5, Claude Fable 5.1, Claude Mythos 5.1, Claude Fable 5.2, Claude Mythos 5.2, Claude Opus 5.6, Claude Opus 5.5, Claude Opus 5, Claude Opus 4.8, Claude Sonnet 5.6, Claude Sonnet 5.5, Claude Sonnet 5, Claude Haiku 5.5, and Claude Haiku 4.5. Earlier models (Claude Opus 4.7, Claude Opus 4.6, Claude Sonnet 4.6, and Claude Opus 4.5) also support structured outputs. In a CMEK organization, structured outputs (strict tool use and JSON outputs) are not available for Claude Fable or Claude Mythos models: leave out `strict` and `output_config.format` there and validate the output in code.

> **Recommended:** Use `client.messages.parse()` which automatically validates responses against your schema. When using `messages.create()` directly, use `output_config: {format: {...}}`. The `output_format` convenience parameter is also accepted by some SDK methods (e.g., `.parse()`), but `output_config.format` is the canonical API-level parameter.

### JSON Schema Limitations

**Supported:**

- Basic types: object, array, string, integer, number, boolean, null
- `enum`, `const`, `anyOf`, `allOf`, `$ref`/`$defs`
- String formats: `date-time`, `time`, `date`, `duration`, `email`, `hostname`, `uri`, `ipv4`, `ipv6`, `uuid`
- `additionalProperties: false` (required for all objects)

**Not supported:**

- Recursive schemas
- Numerical constraints (`minimum`, `maximum`, `multipleOf`)
- String constraints (`minLength`, `maxLength`)
- Complex array constraints
- `additionalProperties` set to anything other than `false`

The Python and TypeScript SDKs automatically handle unsupported constraints by removing them from the schema sent to the API and validating them client-side. This applies to Pydantic models and Zod schemas; a raw schema in `output_config` is sent unchanged. The SDKs send a dictionary field (`dict[str, float]`, `z.record()`) as an object with no keys, so it **comes back as `{}` with no error**. List its keys, or use an array of `{key, value}` items.

On Claude Opus 5.6 and Claude Sonnet 5.6, a keyword that isn't part of JSON Schema, such as OpenAPI's `nullable` or a custom `x-order`, returns a 400. Write `"type": ["string", "null"]` in place of `nullable` (`anyOf` with `{"type": "null"}` next to `enum`, `const` or `allOf`). Such keywords can also come from Pydantic's `json_schema_extra`, Zod's `.meta()` or an MCP server's schema, and the SDKs leave them in strict tools and raw schemas. A request to these models can have up to 256 strict tools.

### Important Notes

- **First request latency**: New schemas incur a one-time compilation cost. Subsequent requests with the same schema use a 24-hour cache. Claude Opus 5.6 and Claude Sonnet 5.6 can compile the same JSON output schema again on a later request, and compiling often can return a 429 or 529 (`shared/error-codes.md`).
- **Refusals**: If Claude refuses for safety reasons (`stop_reason: "refusal"`), the output may not match your schema.
- **Token limits**: If `stop_reason: "max_tokens"`, output may be incomplete. Increase `max_tokens`.
- **Incompatible with**: Citations (returns 400 error), message prefilling. On Claude Opus 5.6 and Claude Sonnet 5.6, web search works, but the JSON carries no citations.
- **Works with**: Batches API, streaming, token counting, extended thinking.

### When output doesn't match the schema

On Claude Opus 5.6 and Claude Sonnet 5.6, if the output never matches the schema, the response is a billed **200 with `stop_reason: "schema_enforcement_failed"`** (`succeeded` in a batch), and the SDKs don't retry it or raise an API error.

- **Discard that response.** `content` can be empty, the JSON can be cut short, and tool calls in it must not run. Sending the request again (on a message thread, as a new thread) can succeed, though server tools can then run again. If it fails again, check that the prompt and the schema ask for the same keys and values.
- **On Amazon Bedrock it is a 400 instead,** or an `error` event on a stream. On a message thread, a stream that has already sent part of the tool call also ends with that event. The request is valid, so discard the output and treat it like the stop reason.
- **Check `stop_reason` before parsing.** At `end_turn`, read the JSON from the **last** `text` block, and read values by key, since their order can vary. In Python and TypeScript, `messages.parse()` raises an error on cut-short JSON, and `parsed_output` is null when `content` is empty. It reads the first `text` block, so with server tools call `messages.create()` instead.
- **Run tools only when `stop_reason` is `tool_use`,** and on a stream only after `message_stop`. A stream helper's final message can end with a `tool_use` block whose input is incomplete. Older SDK tool runners can run that call, so update the SDK; `generate_tool_call_response()` / `generateToolResponse()` runs it in current releases too, as does adding the turn with `pushMessages()` or `setMessagesParams()`. With `run_tools_eagerly` / `runToolsEagerly`, a complete call can run before the stop. A successful response can also hold fewer calls than Claude made.
- **Leave room in `max_tokens` and idle timeouts.** Output that isn't returned can count toward the limit, so allow about twice the expected output. Structured outputs stream in larger pieces, and during a long pause pings can be 30 seconds apart.
- **Give every reply a place in the schema.** Allow `null` wherever the prompt allows a missing value. Resending rarely helps when the input lacks a required value or is a case the schema can't express, so log such a request or pass it to a person.

---

## Tips for Effective Tool Use

1. **Provide detailed descriptions**: Claude relies heavily on descriptions to understand when and how to use tools
2. **Use specific tool names**: `get_current_weather` is better than `weather`
3. **Validate inputs**: Always validate tool inputs before execution
4. **Handle errors gracefully**: Return informative error messages so Claude can adapt
5. **Limit tool count**: Too many tools can confuse the model - keep the set focused
6. **Test tool interactions**: Verify Claude uses tools correctly in various scenarios

For detailed tool use documentation, fetch:

- URL: `https://platform.claude.com/docs/en/agents-and-tools/tool-use/overview`
