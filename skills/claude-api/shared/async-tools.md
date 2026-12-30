# Async Tools

With async tools on the Messages API, your application answers a slow tool call right away, and Claude keeps working. You send the tool's result when it's ready. Use them for custom tools that take minutes, such as a test run, a build, or a job on another system. While the tool runs, Claude can call your other tools, tell the user what's happening, and answer the user's next message ("Show Claude's text to the user" below). Without async tools, Claude gets none of a turn's tool results until the slowest call returns. For a tool that returns in seconds, an ordinary result is simpler because sending the result later usually costs another request and a response.

To make a call async, answer it with a `tool_result` block whose `status` is `"running"` and send another `tool_result` block for the same call later. Nothing in the tool's definition changes. You also have to declare the wait tool in `tools` ("Declare the wait tool" below). Claude calls it when it has nothing else to do or say until a result arrives. Your application answers that call, so the waiting happens on your side.

Async tools need no beta header of their own. Availability: `shared/platform-availability.md`. The feature is unrelated to async functions in your code, such as Python's `@beta_async_tool` and `AsyncAnthropic`.

## How async tools work

In this example, a coding agent has a `run_tests` tool that takes 4 minutes. The conversation needs three requests:

| Request | What your application adds to `messages` | How Claude responds |
| --- | --- | --- |
| 1 | The user's task | Calls `run_tests` |
| 2 | Right away, a result for `run_tests` with `status: "running"` | Says that the tests are running and then calls `wait` |
| 3 | When the tests finish 4 minutes later, a result for `wait` and a second result for `run_tests` that has the outcome | Reports which test failed |

Between requests 2 and 3, no request is open. Your application leaves the `wait` call unanswered until the tests finish.

The response to request 2 can take two other forms:

- **Claude has other work.** It calls other tools instead of `wait`, and you answer those calls as usual. Once the tests finish, their result goes in the next message that you send.
- **Claude ends its turn.** It has something to tell the user, so it says it and calls no tool. That's normal, and it doesn't end the work. When the tests finish, you send their result in a new `user` message: see "Continue after Claude ends its turn" below.

The API keeps no connection open during a wait, measures no timeout, and doesn't report which calls are running. It reads a call's state only from the conversation. Your application runs the work, keeps track of the running calls, does the waiting, and sends each result when it's ready.

This is the body of request 3. Request 2 has the same `tools` and the first three messages:

```json
{
  "model": "claude-opus-5-6",
  "max_tokens": 16000,
  "tools": [
    {
      "name": "run_tests",
      "description": "Run the test suite of one package. A run takes minutes.",
      "input_schema": { "type": "object", "properties": { "package": { "type": "string" } }, "required": ["package"] }
    },
    { "type": "wait_20261101", "name": "wait" }
  ],
  "messages": [
    { "role": "user", "content": "Run the tests of the api package and tell me what failed." },
    { "role": "assistant", "content": [
      { "type": "tool_use", "id": "toolu_01", "name": "run_tests", "input": { "package": "api" } }
    ] },
    { "role": "user", "content": [
      { "type": "tool_result", "tool_use_id": "toolu_01", "content": "Started job 12. The tests are still running.", "status": "running" }
    ] },
    { "role": "assistant", "content": [
      { "type": "text", "text": "The tests are running." },
      { "type": "tool_use", "id": "toolu_02", "name": "wait", "input": {} }
    ] },
    { "role": "user", "content": [
      { "type": "tool_result", "tool_use_id": "toolu_02", "content": "A result arrived." },
      { "type": "tool_result", "tool_use_id": "toolu_01", "content": "227 passed, 1 failed: test_login" }
    ] }
  ]
}
```

Results differ in two ways: when you send them and whether they end the call. This file uses these terms:

- The **first result** of a call is the one in the `user` message right after the call. A **late result** is any later result for the same call.
- A **running result** is a `tool_result` block with `status: "running"`, and it leaves the call open. A **final result** is any other `tool_result` block, and it ends the call.
- An **async call** is a call whose first result is a running result. It's **running** until its final result is in `messages`.
- A **progress update** is a late result that is a running result.

## Before you write code

- Write the tool loop yourself and call the Messages API directly. The SDK's tool runner doesn't support async tools: it answers a wait call with its error for an unknown tool, such as `Error: Tool 'wait' not found`. A tool function also can't return a running result.
- Don't end the loop when Claude ends its turn while a call is running, whether the loop tests for `end_turn` or runs `while stop_reason == "tool_use"`. Wait for the result and send it ("Continue after Claude ends its turn" below).
- Raise the client's retries, as the loop below does with `max_retries=10` (the SDK table under it has the other SDKs). With the SDK's default of 2, a short API overload can end the loop within seconds, and the loop's `finally` block then stops the work that's still running.
- The model must support async tools. Claude Opus 4.8 and newer models do: `claude-fable-5-2`, `claude-mythos-5-2`, `claude-fable-5-1`, `claude-mythos-5-1`, `claude-fable-5`, `claude-mythos-5`, `claude-opus-5-6`, `claude-opus-5-5`, `claude-opus-5`, `claude-opus-4-8`, `claude-sonnet-5-6`, `claude-sonnet-5-5`, `claude-sonnet-5`, `claude-haiku-5-5`. On an older model, a request with the wait tool, a running result, or a late result returns a 400 error. On the Claude API, to check a model in code before you send a request, read its `capabilities.async_tools.supported` value from the Models API. Do that for a model that's newer than this list.
- Use the latest version of the SDK, which has the types for `status` and the wait tool. If the installed SDK lacks the types, ask the user before upgrading it (an upgrade across a major version or to a new API version goes through this skill's `upgrade` or `api-version` subcommand).
- A call can be async only if its tool is a custom tool that the request defines. These calls can't be async: a call to a server tool or to a tool of the MCP connector; a call to an Anthropic-schema client tool, such as the bash, text editor, memory, or computer use tool; a call to the wait tool; a call that Claude's code made (programmatic tool calling); a call whose tool the request no longer defines; a call whose result has `tool_reference` blocks, as in custom tool search (once the tool has finished, answer it with one final result that has only those blocks). If your agent runs slow commands through an Anthropic-schema client tool, such as the bash tool, give it a custom tool for them.
- Async tools aren't available with batch processing or compaction on demand. The `thread` field, server tools, the MCP connector, programmatic tool calling and server-side fallback have limits. See "Use with other features" below.
- Read "Handle tool output safely" below before you build. That matters most if a tool takes a risky step, such as a deploy or a payment.
- Async tools aren't available to an organization with HIPAA readiness enabled: a request with the wait tool, a running result, or a late result returns a 400 error. For Zero Data Retention, see the feature eligibility table on the API and data retention docs page (URL under "Docs" below).

## Declare the wait tool

The wait tool gives Claude a way to wait when it has nothing else to do or say until a result arrives. Without it, Claude could only check on the work again and again or end its turn with nothing to say. When Claude has something to say, such as a report or an answer to the user, it can say it and end its turn. See "Continue after Claude ends its turn" below.

Add the wait tool to `tools` on the first request of the conversation and keep it on every later request that sends `tools`:

```json
{ "type": "wait_20261101", "name": "wait", "max_wait_seconds": 600 }
```

A request whose `messages` contain a running result or a late result must have an entry for the wait tool. This applies even after every call has ended. Adding the entry later changes `tools`, which invalidates the prompt cache and can affect earlier thinking blocks ("Use with other features" below).

`type` is always `wait_20261101`, and `name` is always `wait`. `max_wait_seconds` is optional: the longest that one wait can last, as an integer number of seconds from `1` to `86400`. The API tells Claude the value of `max_wait_seconds` and doesn't enforce it, so your application applies the limit. `cache_control` is optional, as on any tool. Of the other optional tool properties, such as `strict`, `defer_loading`, `allowed_callers` and `eager_input_streaming`, the wait tool accepts none, and the API returns a 400 error for any of them.

With the wait tool in `tools`, Claude can call `wait` in any response even when no call is running. Your application has to answer wait calls.

A custom tool named `wait` doesn't count as the wait tool, and `tools` can't have both. Give such a tool another name.

## Answer a call with a running result

Claude keeps working while a call runs. It can call a risky tool, such as a deploy or a payment, before an approval or a check has passed. If a step needs one of those first, enforce that in your own code and don't rely on Claude's reading of a tool result. See "Handle tool output safely" below.

To make a call async, send a running result as its first result, as in the third message of request 3 above. As usual, answer the response's other calls in the same message.

| `status` | Meaning |
| --- | --- |
| `running` | The call is still running and accepts more results. |
| `completed` | The call has ended. A block with neither `status` nor `is_error` means the same. |
| `failed` | The call has ended with an error. It means the same as `is_error: true`. |

- Whatever their values, a block can't have both `status` and `is_error` (`is_error: false` counts). As with `is_error: true`, the `content` of a `failed` result must be text and can't be empty.
- Of the three `status` values, only `running` makes a call async. Whatever its `content` says, a first result with no `status` is a final result, so the call accepts no late results. The first result of any tool that your application runs can carry `completed` or `failed`, and such a call doesn't need the wait tool. In batch processing, a `tool_result` block can't have a `status` field at all.
- In a running result's `content`, say that the work is still running. Include what identifies the work, such as a job ID. Claude needs that ID if another of your tools accepts one. For example, a tool might use it to cancel the work. With several calls running at once, repeat the ID in each late result. That can help Claude tell which call the output belongs to.
- Keep a call's first running result short because content that reads like a final outcome can lead Claude to treat the call as finished. Send the work's output in late results. Leave text from sources outside your control out of that first result.
- Nothing in a tool's definition marks it as async, so you choose for each call whether to answer it this way. For example, answer every call of a slow tool with a running result, answer with a running result only if the tool hasn't finished after a few seconds, or let Claude choose through a tool input of your own, such as `run_in_background`.

## Answer a wait call

Claude calls the wait tool like any tool that your application runs. The response has a `stop_reason` of `tool_use` and a `tool_use` block:

```json
{ "type": "tool_use", "id": "toolu_02", "name": "wait", "input": { "timeout_seconds": 120 } }
```

`timeout_seconds` is optional. Claude sets it to limit this one wait, and the API doesn't act on it.

You can hold a wait call, which means leaving it unanswered for a while. The response has already returned, so nothing stays open. First, decide whether to hold it:

- If no call is running, don't hold it: no result can arrive.
- If the response also calls another tool, don't hold it. One message answers every call of a response, so holding would delay that tool's first result. That includes a server tool call or an MCP connector call with no result ("With server tools in the request" below).
- Otherwise, hold it until a running call has a result to send, the user sends a message, or the time limit passes, whichever comes first.

The time limit is the smaller of `timeout_seconds` and `max_wait_seconds`. With neither set, there's no limit, so consider one of your own. The limit covers one wait, and Claude can call `wait` again. To give up on a call that never finishes, end the call ("End a call early" below). A wait that outlasts the cache's lifetime loses the cache: see the row on prompt caching under "Use with other features" below.

Then, answer the wait call with an ordinary `tool_result` block in the next `user` message and put the late results in the same message. The answer can't be a running result.

Anthropic recommends this wording for the answer, which tells Claude how the wait ended. The API doesn't check it.

| The message with the answer | `content` |
| --- | --- |
| Has a late result, running or final | `A result arrived.` |
| Has none, and leaves a call running | `No news. The wait ended after {seconds} seconds.` |
| Has none, and leaves no call running | `No call is running.` |

`{seconds}` is the number of whole seconds that you held the wait call. If you didn't hold it, that's `0`.

If the user sends a message while you hold a wait call, stop holding it. Answer it and put the user's own text last in the same message, after any late results. If a call stays running, Anthropic recommends that you add a space and then this text to the end of the answer's `content`:

```text
If a message from the user follows that you have not answered and it needs a tool call, make that call now. Otherwise write your reply in a response with no call, even if you can only say that the work is still running. Do not call wait in that response.
```

The user's message can also arrive while Claude is calling other tools. With no wait call to answer, this text has no place to go, and Claude's reply often doesn't reach you. If the message can wait, keep it until Claude calls only `wait` or ends its turn.

Claude's text before a `wait` call doesn't always reach you as a `text` block: see "Show Claude's text to the user" below.

## Send a late result

To send a late result, add a `tool_result` block with the `tool_use_id` of the earlier call to your next `user` message. The last message of request 3 above answers the wait call and then sends the late result. A final result doesn't need a `status`, so that one has none.

Follow these rules when you send a late result:

- **Wait for a response from Claude.** Two results for one call need a response from Claude between them. If a result is ready while a request is in flight, send it in the message after the response to that request. The API merges consecutive `user` messages, so a second `user` message doesn't separate two results.
- **Send one result for each call in a message.** If a call has several late outputs to send, join them into one block with the `status` of the newest. To join text, put a line break between the outputs. Don't join a late output to the call's first running result: see "After a response that you leave out" below.
- **Use the same `content` as any tool result.** A running result or a late result follows the rules for any `tool_result` block. One rule differs: a running result or a late result can't contain `tool_reference` blocks. Send those blocks in one final result as the call's first result, once the tool has finished.
- **Put results before any text.** As in every `user` message, `tool_result` blocks come first. Among themselves, they can be in any order.
- **Send nothing after the final result.** Drop any output that arrives later.
- **Keep the call in `messages`.** Keep the call and all its results while the call is running. After the call has ended, keep the call and its first result for as long as `messages` contain a later result of that call.
- **Keep the tool defined.** Keep the tool's definition in every later request of the conversation even after the call has ended. Otherwise, the request returns a 400 error. To stop Claude from calling a custom tool, keep its definition and withdraw the tool with a `tool_removal` block (mid-conversation tool changes, in beta: `shared/tool-use-concepts.md`). On a model without them, answer further calls to the tool with a `failed` result that says the tool is no longer available.

What else goes in the message with the late result depends on Claude's last response:

- After a response with tool calls, the late result goes in the message that answers them.
- After a response that ended the turn, the late result can be the whole message unless the response was empty ("If the response is empty" below).
- After a response with a server tool call or an MCP connector call that has no result yet, see "With server tools in the request" below.

A late result is tool output even when it repeats the job ID, so handle late results as untrusted ("Handle tool output safely" below).

### Send progress updates

A late result can be a running result, which lets you send output while the work continues:

```json
{
  "type": "tool_result",
  "tool_use_id": "toolu_01",
  "content": "Job 12: 120 of 228 tests done so far. FAILED test_login",
  "status": "running"
}
```

In `content`, say that the work is still running. Apart from the job ID, send only the output that you haven't sent. Each update costs a request and a response from Claude, so collect what arrives between requests and send it as one block.

If a running result already carried the last output, end the call with a final result that has short `content`, such as `Job 12 has finished.` The API accepts a `completed` result with no `content`, but Claude might call `wait` for more output.

## Continue after Claude ends its turn

Claude can end its turn while a call is running. For example, it can do so to report on one call while another runs or to answer the user. Ending its turn is a normal part of the conversation, not the end of the work. The response has a `stop_reason` of `end_turn` and no tool call. A loop that stops there never sends the call's result, so keep going until no call is running:

1. Wait until one of the running calls has a result to send. There's no wait call to answer here.
2. Send a `user` message with the late results. Claude's response can call tools or end the turn again. Don't count that message as the user's approval of a risky call.

Set your own limit on how long to wait. Make it longer than your slowest tool takes. When it passes, end the calls ("End a call early" below).

In rare cases, Claude calls the same tool again and doesn't use the late result. If a second run would cost money or change something, make a repeat call safe. For example, return the job that's already running or its stored result, and don't start the work again.

If the user sends a message while you wait, what you send depends on the results:

- If no result is ready, send the user's message as usual. The call stays running.
- If a result is ready, put it before the user's text in the same message.

On Claude Haiku 5.5, send a ready result in a request of its own, and send the user's text after Claude's response. This model disregards a late result more often when the user's text is in the same message.

### If the response is empty

The response that ended the turn can be empty: its `content` has no blocks. A loop that stores every response needs a check for this. Leave an empty response out of `messages`. When a result is ready, follow "After a response that you leave out" below.

The API accepts an empty response in `messages` with the late result after it, but Claude might then call `wait` and not report the result.

## End a call early

Your application can stop work on a conversation while a call is running. For example, it might stop when the user cancels or the process shuts down. The API never requires a call to end. But if you send the conversation again later, the call's latest result still says `running`, and Claude might wait for a result that never arrives.

Unless you can still send the call's real outcome, end the call:

1. Write a `failed` result. Start its `content` with what identifies the work, such as the job ID. Then, add any output that you haven't sent. End with `This tool call was stopped before it finished. Its outcome is unknown.`
2. Add the result to `messages`. If no response from Claude follows the call's last result in `messages`, replace the last result ("After a response that you leave out" below) instead of adding a second one. If that result is a progress update, keep its output in the new result, or it's lost.
3. If the last response in `messages` has a `tool_use` block with no result, such as a held wait call, answer it in the same message. As "Answer a wait call" above recommends, answer a wait call with `A result arrived.`

A `failed` result only tells Claude that the call has ended. It doesn't stop the work itself, so stop that in your own code.

If you've stopped work on the conversation, you don't need to send a request for this. The result takes effect the next time you send the conversation. To end one call while the conversation continues, send the result in your next request. If the last response has a server tool call or an MCP connector call with no result, follow "With server tools in the request" below.

## A complete loop (Python)

This loop is based on the program in the docs tutorial, "Build an async tool loop" (URL under "Docs" below). It keeps going when Claude ends its turn while a call runs. To wait for a result, Claude calls `wait` or ends its turn, and the loop handles both. What it does after each response depends on the response:

| Claude's response | What the loop does |
| --- | --- |
| Calls `run_tests` | Starts the tests and answers right away with a running result. |
| Calls a quick tool | Answers right away with a final result even while the tests are running. |
| Calls only `wait` with no call running | Answers right away. |
| Calls only `wait` while a call is running | Leaves the wait call unanswered (holds it) until a running call finishes or the time limit passes. Then, it answers the wait call and sends the late results in the same message. |
| Calls `wait` and another tool | Answers every call right away. Holding the wait call would delay the other tool's first result. |
| Ends its turn while a call is running | Waits up to 30 minutes for a running call to finish and then sends the late results. If none finishes in that time, it ends. |
| Ends its turn with no call running | Ends. |
| Stops for another reason, such as `max_tokens` | Ends and leaves the response out of `messages`. |

The client retries a failed request up to 10 times, where the SDK's default is 2. That way, a short API overload doesn't end the loop while a call is running.

When the loop answers calls, late results that are ready go in the same message. When the loop stops, even after a failed request or an error during a wait, the `finally` block adds to `messages` the final results that the loop didn't send. It also stops the work of each running call and ends the call with a `failed` result in `messages`. The loop stores a response only once each of its calls has a result, so an error during a hold can't leave a call unanswered. A held wait call isn't in `messages` when the loop stops, so it needs no answer.

To stay short, the program leaves these things out:

- **Progress updates.** To send them, change the code that waits for and collects results (`take_finished`). It handles only calls that finish, so make it handle new output too, and collect that output as "Send progress updates" says. Then, change `add_results`: follow "After a response that you leave out". `add_results` has to tell a call's first running result from a progress update, and `status` is the same in both. If it skips an update, keep the update's output and send no request. Decide whether to skip an update only after `add_response`: during a hold, the response isn't stored yet, so `last_results` still has the results before it.
- **The user's messages.** The program sends one message from the user at the start. `add_results` expects only results in the last message, and it rebuilds that message. To accept more messages, store the user's text apart from the results. Have `add_results` build each `user` message and put the text after the results. Also, stop waiting when the user sends a message. Do this both in a hold and after Claude ends its turn. "Answer a wait call" and "Continue after Claude ends its turn" say what to send, and the first has text to add to the wait call's answer if a call stays running.
- **Failed requests.** The program's 10 retries usually take under a minute, or longer if the API says how long to wait. If the last one fails too, or the SDK doesn't retry the error, the loop ends, and the `finally` block stops the running work. If your work has to outlast that, catch overload and connection errors. Then, send the request again while calls are running, with a delay and a limit. This is an exception to this skill's advice against a retry loop around the SDK: it keeps the running work alive.
- **Server tools, the MCP connector and programmatic tool calling.** With them, add the cases of "With server tools in the request".
- **This skill's defaults, such as the `thinking` parameter and `fallbacks`.** A response can have thinking blocks, so store each response's whole `content`, as the loop does. The loop prints only `text` blocks, so text that comes back as a `thinking` block isn't shown ("Show Claude's text to the user"). For `fallbacks`, see the paragraph on beta features under the SDK table.

The tutorial has a program like this one in Python, TypeScript, C#, Go, Java, PHP, Ruby and Rust, in five parts that go in one file in order. It leaves out the same things. For another language, add `?sdk_languages=<name>` to the tutorial's URL (`typescript`, `csharp`, `go`, `java`, `php`, `ruby` or `rust`), and start from that program. If your fetch tool summarizes pages, ask it for the code word for word. If the fetch fails or has no program in your language, adapt this loop with the SDK table under it. Either way, if a quick tool fails or a slow tool can't start, answer the call with a `failed` result, as this loop does. Don't let the error end the loop. For your own tools, the tutorial's programs leave that step to you.

```python
import threading
import time
from concurrent import futures

import anthropic
from anthropic.types import ContentBlock, MessageParam, ToolResultBlockParam, ToolUnionParam

client = anthropic.Anthropic(max_retries=10)  # the SDK's default is 2, and a short API overload would then end the loop while a call is running
MAX_WAIT_SECONDS = 600  # the longest single wait: the API tells Claude, this code applies it
MAX_IDLE_SECONDS = 1800  # how long to keep going after Claude ends its turn: set it longer than your slowest tool takes

tools: list[ToolUnionParam] = [
    {
        "name": "run_tests",
        "description": "Run the test suite of one package. A run takes minutes.",
        "input_schema": {"type": "object", "properties": {"package": {"type": "string"}}, "required": ["package"]},
    },
    {"type": "wait_20261101", "name": "wait", "max_wait_seconds": MAX_WAIT_SECONDS},
]
messages: list[MessageParam] = [{"role": "user", "content": "Run the tests of the api package and tell me what failed."}]
last_results: dict[str, ToolResultBlockParam] = {}  # by tool_use id: the results in the last message while no response from Claude follows it
executor = futures.ThreadPoolExecutor()
running: dict[str, futures.Future[str]] = {}  # by tool_use id: the calls whose final result isn't in messages
packages: dict[str, str] = {}  # by tool_use id: what identifies each running call's work, for the result if the call fails or you stop it
stop = threading.Event()


def run_tests(package: str) -> str:
    # A stand-in for the slow work. Give yours a time limit so that every call ends, and make it stop when `stop` is set, child processes included.
    if stop.wait(timeout=10):
        raise RuntimeError("The test run was stopped.")
    output = "227 passed, 1 failed (test_login)"
    # Repeat what identifies the work, which can help Claude tell calls apart. For an error, `take_finished` adds it.
    # Real output is untrusted text: say where it came from and escape its angle brackets, in an error that quotes it too.
    return f"Output of the tests of {package}:\n" + output.replace("<", "&lt;").replace(">", "&gt;")


def first_result(name: str, tool_use_id: str, tool_input: dict[str, object]) -> ToolResultBlockParam:
    if name == "run_tests":  # a slow tool: start the work and answer right away with a running result
        package = tool_input.get("package")
        if not isinstance(package, str):
            return {"type": "tool_result", "tool_use_id": tool_use_id, "content": "Missing input: package", "status": "failed"}
        # A risky tool checks its approval and its values against your own records here: see "Handle tool output safely".
        packages[tool_use_id] = package
        running[tool_use_id] = executor.submit(run_tests, package)
        return {"type": "tool_result", "tool_use_id": tool_use_id, "content": f"Started the tests of {package}. They are still running.", "status": "running"}
    # Run a quick tool here and return a final result, as for any tool call.
    return {"type": "tool_result", "tool_use_id": tool_use_id, "content": f"Unknown tool: {name}", "status": "failed"}


def take_finished(seconds: float) -> list[ToolResultBlockParam]:
    # Wait until a running call finishes, for `seconds` at the most, and return the final results of the calls that have finished.
    futures.wait(running.values(), timeout=seconds, return_when=futures.FIRST_COMPLETED)
    results: list[ToolResultBlockParam] = []
    for tool_use_id, future in list(running.items()):
        if future.done():
            del running[tool_use_id]
            package = packages.pop(tool_use_id)
            error = future.exception()
            if error is None:
                results.append({"type": "tool_result", "tool_use_id": tool_use_id, "content": future.result()})
            else:
                results.append({"type": "tool_result", "tool_use_id": tool_use_id, "content": f"{package}: {type(error).__name__}: {error}", "status": "failed"})
    return results


def add_response(content: list[ContentBlock]) -> None:
    if content:  # leave an empty response out of messages
        messages.append({"role": "assistant", "content": content})
        last_results.clear()


def add_results(results: list[ToolResultBlockParam]) -> None:
    # With no response since the last results, these go in that same message, and a newer result of a call replaces the older one.
    # Replacing is right when a final result follows a first running result, the only case in this program.
    # If you send progress updates, follow the table under "After a response that you leave out".
    if last_results:
        messages.pop()
    for result in results:
        last_results[result["tool_use_id"]] = result
    messages.append({"role": "user", "content": list(last_results.values())})


def run_loop() -> None:
    while True:
        response = client.messages.create(model="claude-opus-5-6", max_tokens=16000, tools=tools, messages=messages)
        for block in response.content:
            if block.type == "text":
                print(block.text)
        if response.stop_reason not in ("tool_use", "end_turn"):
            print(f"Claude stopped early: {response.stop_reason}")
            return  # for example max_tokens, which can cut a tool call short: leave the response out of messages
        calls = [block for block in response.content if block.type == "tool_use"]
        if not calls:  # Claude ended its turn: keep going while a call is running
            add_response(response.content)
            late_results = take_finished(MAX_IDLE_SECONDS)
            if not late_results:
                return
            add_results(late_results)
            continue
        limit = 0
        if all(call.name == "wait" for call in calls):  # hold a wait call only if the response calls nothing else
            timeouts = [call.input.get("timeout_seconds") for call in calls]
            limit = min([MAX_WAIT_SECONDS, *(t for t in timeouts if isinstance(t, int))])
        hold_start = time.monotonic()
        late_results = take_finished(limit)  # with a limit of 0, this only collects the calls that have finished
        held_seconds = int(time.monotonic() - hold_start)
        first_results: list[ToolResultBlockParam] = []
        for call in calls:
            if call.name != "wait":
                try:
                    first_results.append(first_result(call.name, call.id, call.input))
                except Exception as error:  # a tool's own error becomes a failed result: leaving the loop here would lose this response and late_results
                    first_results.append({"type": "tool_result", "tool_use_id": call.id, "content": f"{type(error).__name__}: {error}", "status": "failed"})
        # This program takes no user messages. If yours does, and one ends the hold while a call stays running,
        # add the text in "Answer a wait call" to wait_answer.
        if late_results:
            wait_answer = "A result arrived."
        elif running:
            wait_answer = f"No news. The wait ended after {held_seconds} seconds."
        else:
            wait_answer = "No call is running."
        first_results.extend({"type": "tool_result", "tool_use_id": call.id, "content": wait_answer} for call in calls if call.name == "wait")
        add_response(response.content)  # stored only now, so that an error during the hold leaves no call unanswered
        add_results([*first_results, *late_results])


try:
    run_loop()
finally:  # no request is sent here: the results matter if the conversation is sent again later
    unsent = take_finished(0)
    for tool_use_id in running:
        content = f"{packages[tool_use_id]}: This tool call was stopped before it finished. Its outcome is unknown."
        unsent.append({"type": "tool_result", "tool_use_id": tool_use_id, "content": content, "status": "failed"})
    running.clear()
    packages.clear()
    stop.set()
    executor.shutdown(wait=False, cancel_futures=True)
    if unsent:
        add_results(unsent)
    # To send the conversation again later, save messages here, even if the loop failed.
```

The client, the wait tool and `status` in the other SDKs:

| SDK | Client with 10 retries | Wait tool in `tools` | `status` on a `tool_result` |
| --- | --- | --- | --- |
| TypeScript | `new Anthropic({ maxRetries: 10 })` | `{ type: "wait_20261101", name: "wait", max_wait_seconds: 600 }` in an `Anthropic.ToolUnion[]` | `status: "running"` on an `Anthropic.ToolResultBlockParam` |
| C# | `AnthropicClient client = new() { MaxRetries = 10 };` | `new WaitTool20261101 { MaxWaitSeconds = 600 }` in a `List<ToolUnion>` | `Status = ToolResultBlockParamStatus.Running` on a `ToolResultBlockParam` |
| Go | `anthropic.NewClient(option.WithMaxRetries(10))` | `{OfWaitTool20261101: &anthropic.WaitTool20261101Param{MaxWaitSeconds: anthropic.Int(600)}}` | `Status: anthropic.ToolResultBlockParamStatusRunning` on an `anthropic.ToolResultBlockParam` |
| Java | `AnthropicOkHttpClient.builder().fromEnv().maxRetries(10).build()` | `ToolUnion.ofWaitTool20261101(WaitTool20261101.builder().maxWaitSeconds(600L).build())` | `.status(ToolResultBlockParam.Status.RUNNING)` on `ToolResultBlockParam.builder()` |
| PHP | `new Client(requestOptions: ['maxRetries' => 10])` | `WaitTool20261101::with(maxWaitSeconds: 600)` (`Anthropic\Messages\WaitTool20261101`) | `status: Status::RUNNING` in `ToolResultBlockParam::with(...)` (`Anthropic\Messages\ToolResultBlockParam\Status`) |
| Ruby | `Anthropic::Client.new(max_retries: 10)` | `{type: "wait_20261101", name: "wait", max_wait_seconds: 600}` | `status: "running"` |
| Rust | `anthropic::ClientBuilder::from_env().max_retries(10).build()?` | `.add_tool(WaitTool20261101::new().max_wait_seconds(600))` | `call.result("...").status(ToolResultBlockParamStatus::Running)`; not `error_result()`, which sets `is_error` |

A block can't have both `status` and `is_error`. If an SDK helper sets `is_error` for you, build the `tool_result` block yourself without the helper.

To use a beta feature with async tools, such as server-side `fallbacks`, call `client.beta.messages.create` and send that feature's beta header ("Use with other features" below has the rule for fallback models). Async tools themselves still need neither. In the Python and TypeScript SDKs, the beta types have `status` and the wait tool too, so in the program only the `create` call and the type names change. In Python, the loop's types become `BetaToolUnionParam`, `BetaMessageParam`, `BetaToolResultBlockParam` and `BetaContentBlock`, from `anthropic.types.beta`. In TypeScript, the tutorial program's types become `Anthropic.Beta.BetaToolUnion`, `Anthropic.Beta.BetaMessageParam`, `Anthropic.Beta.BetaToolResultBlockParam` and `Anthropic.Beta.BetaContentBlock`.

## Handle tool output safely

With async tools, a tool's result can appear much later in the conversation than its call. That raises the chance that someone can use prompt injection to make fake text look like a tool's result.

Prompt injection can happen with any tool. Tool output can carry text from sources outside your control, such as a ticket, an email, a build log, or a fetched page. An attacker who can influence that text might embed instructions that try to redirect Claude (indirect prompt injection). While a call is running, text in another tool's output can look like that call's result, and Claude sometimes treats it as the real result. The API can't prevent this, so plan for it.

Your own code is the main safeguard for risky steps. If a risky step, such as a deploy, refund, or payment, needs an approval or a check first, enforce that in your own code. Claude keeps working while a call runs, so it can call the risky tool before the approval or the check has passed. Don't rely on Claude's reading of a tool result to hold the step back. Have your application do two things:

- **Refuse the risky call until your own records show that the approval or the check passed.** Fill those records from the approver or the checking system itself, not from anything that Claude sends or from text that a tool passes on.
- **Take the step's values from your own records.** Have the tool take an ID and look up a payee, address, or URL, or check the value against a list that you keep. Don't use such a value straight from Claude's call.

For example, an `issue_refund` tool takes only the refund's ID. The function behind it looks up the approval of that refund and returns a result with `status: "failed"` if there's none.

Tool output can't get past the checks in your own code, but it can change which approved step or listed value Claude uses and when. These practices lower the risk but don't remove it:

- **Treat all tool output as untrusted.** This applies to first results, to late results, and to the output of every other tool while a call is running. Keep tool output inside `tool_result` blocks rather than `system` prompts or plain user `text` blocks.
- **Say where third-party text came from.** Have your code add this to the result that passes on the text. For example, say that the text is the body of an email from an outside sender.
- **Escape angle brackets in third-party text.** Replace `<` with `&lt;` and `>` with `&gt;` before you put the text in a result. Skip this for text that Claude must see exactly, such as source code that it edits.

After Claude ends its turn, you can send a `user` message that contains only late results. The user didn't write that message, so don't count it as approval of a risky call in Claude's next response.

Outside text can also reach Claude in a `user` message, such as a message that your application relays or a log that a user pastes. While a call is running, Claude sometimes treats such text as that call's result even though you send results only in `tool_result` blocks. When your application relays such text, have your code say where it came from and don't send it as a `user` message on its own. As with tool output, don't rely on Claude's reading of such text to hold a risky step back.

## Show Claude's text to the user

Claude's text doesn't always reach you as a `text` block. On some models, text that Claude writes before a tool call (including `wait`) can come back as a `thinking` block. At the default `thinking.display` on those models, the block is empty. For the models and the settings, see "Progress updates between tool calls" on the Thinking docs page (`shared/live-sources.md`), or "Text between tool calls comes back in thinking blocks" and "Progress updates between tool calls" in `shared/model-migration.md`. There, a progress update is Claude's own note, not a result that you send.

Claude can report on one call and then use `wait` for another, so the report is text before a tool call. If your application has to show such a report, give Claude a tool that sends the user a message:

- In the system prompt, tell Claude to use it for such reports and to reply in ordinary text when no call is running.
- As with the wait tool, declare it in `tools` on the first request.

For a sample tool, see "Add a `send_to_user` tool" under "Long-running agent recommendations" in `shared/model-migration.md`. The sample tool there isn't specific to one model.

This tool and the text that "Answer a wait call" recommends make it more likely that your application gets Claude's reply or report. Claude can still write text and then call `wait`. The recommended text helps less on Claude Fable 5 than on the other models.

## Text that the API adds

The API adds short text of its own to running results and late results. This text counts toward input tokens. In a late result, the API adds one or two tokens for each line of your output. With the wait tool in `tools`, it might also add a short paragraph to the system prompt. That paragraph doesn't count toward input tokens, but it uses some of the context window. You don't write or parse any of this text.

The text that the API adds to results gives each async call a short reference. Only Claude uses the reference: it isn't the call's `id`, and you don't send or parse it. It can still appear in Claude's responses or thinking. Anyone who can read them, such as your users, can see it. It doesn't prove that a result is real.

## Rules and special cases

### After a response that you leave out

You might leave a response out of `messages`. For example, the response is empty, or `max_tokens` cut it off in the middle of a tool call. The `user` message that you sent last is then still the end of `messages`, so a new result goes in that same message. A message can contain only one result for each call. So what you do with a call's new result depends on what the message contains for that call:

| In the message | New result | What to do |
| --- | --- | --- |
| Nothing for the call | Running or final | Add the new result to the message. |
| The call's first running result | Final | Replace the block with the new result alone. Keep what identifies the work, such as the job ID, in the new result. |
| The call's first running result | Running | Leave the block as it is and don't send the new output yet. |
| A progress update | Running or final | Replace the block with one that has the output of both and the `status` of the new result. Otherwise, the update's output is lost. |

The two kinds of block differ for these reasons:

- **A first running result:** Output doesn't belong in a first running result. For a final result, the API accepts one block with the text of both. But in this block, text that says that the work is still running can lead Claude to call `wait` and not report the outcome.
- **A progress update:** Words such as "so far" can stay in the block because the API tells Claude a late result's `status`.

If the message has the call's first running result and the new result is also running, keep waiting and send the new output in the call's final result. To send it sooner, send the request again and send the output as a late result after Claude's response.

Leave the message's other blocks as they are. Even beside a new result, a wait call's answer stays too: it says how that wait ended.

For example, Claude answers the first running result of job 12 with an empty response, and then the job finishes. The last message becomes:

```json
{
  "role": "user",
  "content": [
    { "type": "tool_result", "tool_use_id": "toolu_01", "content": "Job 12: 227 passed, 1 failed: test_login" }
  ]
}
```

If your requests send `thread`, see that field's row under "Use with other features" below before you change an earlier message.

### Use with other features

| Feature | With async tools |
| --- | --- |
| Prompt caching | Supported. A late result goes at the end of `messages`, so it usually changes nothing that is already cached. After an empty response or a response that you leave out, a late result can invalidate the cache from the previous result on. A late result right after a response that ends at a `compaction` block can invalidate the cache from the call's latest result before the block on. Adding the wait tool changes `tools`, which invalidates the cache. Tool result clearing: An async call's results can keep the prompt over an `input_tokens` trigger (the default). Each new ordinary result can then make `clear_tool_uses_20250919` clear an older one, which invalidates the cache each time. Set `clear_at_least` to clear in larger batches. A long wait: A wait that outlasts the cache's lifetime loses the cache. To keep the cache during a long wait, send the previous request again with `max_tokens: 0` before the cache expires. The previous request is the one that Claude answered with the wait call. `shared/prompt-caching.md` lists the requests that can't use `max_tokens: 0`. |
| Thinking blocks in earlier responses | Supported. Before you add or edit the wait tool entry in a conversation that has started, or edit or drop an earlier call or result, read the paragraphs on async tools in `shared/tool-use-concepts.md`, "Tool Runner vs Manual Loop". |
| Forcing tool use | Supported where the model and the thinking setting allow forced tool use (`shared/tool-use-concepts.md`, "Tool Choice Options"). The wait tool counts as one of the request's tools, so a `tool_choice` of `any` can pick it, and one of `tool` can name it. |
| Structured outputs | Supported. Claude can end its turn while a call is running, so a JSON response isn't always the final answer. Give your schema a field that says whether the work has finished, or check your own running calls before you treat the response as final. |
| Token counting | Supported, by the same rules as a Messages request. A count includes the wait tool, the text that the API adds to results, and any call that Claude still receives after a compaction summary. |
| Context editing | Supported. `clear_tool_uses_20250919` leaves every async call and all its results in place even after the call has ended. That affects the cache: see the row on prompt caching. |
| Compaction on demand | Not available. With a running result or a late result in `messages`, a request that sets `compaction` returns a 400 error, even after every call has ended. |
| Compaction at a token threshold | Supported. The `compact_20260112` edit isn't the `compaction` parameter. Normally, you can drop the messages that come before a `compaction` block. If no summary is generated, the block's `content` is `null` and the API ignores the block. Nothing is compacted, so keep the original messages. With async tools, a call is still running at the block if its latest result before the block has `status: "running"`. If a call was still running at the block, keep the messages even after the call ends. The call then accepts its later results as usual with or without a summary in the block. Without those messages, a request with a later result of the call returns a 400 error. If a later `compaction` block has a summary and no call was running at it, you can drop all the messages before that later block. That also undoes any `tool_addition` or `tool_removal` block among them. If your requests send `thread`, see the next row. |
| The `thread` field | Supported with limits. Before you send it, read "Async tools on a thread" in the file that `SKILL.md`'s reading guide names for that field. |
| Mid-conversation tool changes | Supported. A custom tool that a `tool_addition` block defines can have async calls. A call still accepts late results after a `tool_removal` block withdraws its tool. In a request with a running result or a late result, the wait tool must be available after the last message. Otherwise, the request returns a 400 error. |
| Server-side fallback | Supported with limits. These rules apply to a request with the wait tool, a running result, or a late result. Each model that you list in `fallbacks` must support async tools, or the request returns a 400 error. With `fallbacks: "default"`, the API skips fallback models that don't support them. If that leaves no fallback model for the refusal's category, the refusal stands. A model that you fall back to on the client side must support them too. |
| Server tools, the MCP connector, and programmatic tool calling | Supported with limits. Their calls can't be async. For what to send beside them, see "With server tools in the request" below. |
| Advisor tool | Supported. The advisor's `model` must support async tools if the request has the wait tool, a running result, or a late result. Otherwise, the request returns a 400 error. |
| Batch processing | Not available. In a batch, a request with the wait tool or `status` ends with an `errored` result. |

### With server tools in the request

A response can have a `server_tool_use` or `mcp_tool_use` block with no result: no later block in the response has its `id` as `tool_use_id`. The API runs that call when you send the next request. What you send depends on the response's `stop_reason`:

- **`pause_turn`:** Send the response back with no `user` message after it. Send a late result after the next response that isn't paused. The API accepts one with the paused response, but Claude might treat it as text in the other tool's output, tell the user, and wait.
- **`tool_use`:** As usual, answer the response's `tool_use` blocks in one `user` message. A first result can be a running result, and late results of earlier calls can go in the same message. Don't hold a wait call. That would delay the server tool call or MCP connector call.
- **Another value, such as `max_tokens`:** Leave the response out of `messages`. See "After a response that you leave out" above.

With programmatic tool calling, a `tool_use` block whose `caller` field names code execution is a call that Claude's code made. It can't be async, so answer it with a final result. The code waits about 4 minutes for that result. If the work takes longer, send a final result within that time that says the work continues, and let Claude get the output from a later tool call. A late result of another call can go in the same message. To avoid such calls to a slow tool, set the tool's `allowed_callers` field to `["direct"]` or leave the field out. Claude then calls the tool directly, and a direct call can be async.

While a server tool call, an MCP connector call, or a run of Claude's code is unfinished, the `user` message can contain only `tool_result` blocks. Keep the user's text until a response leaves none of them unfinished.

## Docs

- Async tools (how a call runs, supported models and platforms): `https://platform.claude.com/docs/en/agents-and-tools/tool-use/async-tools.md`
- Make tool calls async (request format, rules for results, a full request in each language): `https://platform.claude.com/docs/en/agents-and-tools/tool-use/make-tool-calls-async.md`
- Build an async tool loop (the tutorial's programs): `https://platform.claude.com/docs/en/agents-and-tools/tool-use/async-tool-loop.md`
- Handle async tool output safely (approval checks for risky steps, with code in each language): `https://platform.claude.com/docs/en/agents-and-tools/tool-use/handle-async-tool-output-safely.md`
- Manage async tool calls (progress updates, showing Claude's text, ending a call early): `https://platform.claude.com/docs/en/agents-and-tools/tool-use/manage-async-tool-calls.md`
- Async tools with other features (which features work with async tools, and their limits): `https://platform.claude.com/docs/en/agents-and-tools/tool-use/async-tools-with-other-features.md`
- Async tool errors (the 400 errors, each with its fix and cause): `https://platform.claude.com/docs/en/agents-and-tools/tool-use/async-tool-errors.md`
- Compaction at a token threshold (what to keep while a call is running): `https://platform.claude.com/docs/en/build-with-claude/compaction-threshold.md`
- API and data retention (which features are eligible for Zero Data Retention and HIPAA readiness): `https://platform.claude.com/docs/en/manage-claude/api-and-data-retention.md`
