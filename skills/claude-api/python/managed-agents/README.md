# Managed Agents - Python

> **Bindings not shown here:** This README covers the most common managed-agents flows for Python. If you need a class, method, namespace, field, or behavior that isn't shown, fetch the Python SDK repo **or the relevant docs page** from `shared/live-sources.md` rather than guess. Do not extrapolate from cURL shapes or another language's SDK.

> **Agents are persistent - create once, reference by ID.** Store the agent ID returned by `agents.create` and pass it to every subsequent `sessions.create`; do not call `agents.create` in the request path. **Recommended:** define agents and environments as version-controlled files synced with `ant apply` - see `shared/anthropic-cli.md` (its live-docs URL is in `shared/live-sources.md`). The CLI owns the control plane (create/update); your code owns the data plane (sessions with the stored ID). The examples below show in-code creation for when you must provision programmatically; in production the create call belongs in setup, not in the request path.

## Installation

```bash
pip install anthropic
```

## Client Initialization

```python
import anthropic

# Default - resolves credentials from the environment:
# ANTHROPIC_API_KEY, or ANTHROPIC_AUTH_TOKEN, or an `ant auth login` profile.
# Prefer this for local dev; don't hardcode a key.
client = anthropic.Anthropic()

# Explicit API key (only when you must inject a specific key)
client = anthropic.Anthropic(api_key="your-api-key")
```

---

## Create an Environment

```python
environment = client.beta.environments.create(
    name="my-dev-env",
    config={
        "type": "cloud",
        "networking": {"type": "limited", "allow_package_managers": True, "allow_mcp_servers": True},
    },
)
print(environment.id)  # env_...
```

---

## Create an Agent (required first step)

> Warning: **A session needs an agent that already exists.** `model`/`system`/`tools` are set on the agent object; a session can override them for that session only, with the `agent_with_overrides` form of `agent` (`shared/managed-agents-core.md` § Override agent configuration for a session). Always start with `agents.create()` - the session takes `agent=agent.id` or `agent={"type": "agent", "id": agent.id, "version": agent.version}`.

### Minimal

The examples on this page turn both web tools off. Set `enabled` to true on `web_fetch` / `web_search` only when the job as described needs the web (a general-purpose or open-ended job stays off; tell the user how to switch it on) - see `shared/managed-agents-tools.md` § Agent Toolset. They also set the `auto` permission policy, under which a call can pause for your approval - the event loop under Stream Events answers it. When nobody is watching the run, answer `deny`; never answer `allow` to every paused call.

```python
# 1. Create the agent (reusable, versioned)
agent = client.beta.agents.create(
    name="Coding Assistant",
    model="claude-opus-5-6",
    tools=[
        {
            "type": "agent_toolset_20260401",
            "default_config": {"enabled": True, "permission_policy": {"type": "auto"}},
            "configs": [
                {"name": "web_fetch", "enabled": False},
                {"name": "web_search", "enabled": False},
            ],
        },
    ],
)

# 2. Start a session
session = client.beta.sessions.create(
    agent={"type": "agent", "id": agent.id, "version": agent.version},
    environment_id=environment.id,
    async_tools={"type": "enabled"},
)
print(session.id, session.status)
print(f"Trace: https://platform.claude.com/workspaces/default/agents/sessions/{session.id}")  # swap 'default' for your workspace ID if the API key is not in the Default workspace
```

### With system prompt and custom tools

```python
import os

agent = client.beta.agents.create(
    name="Code Reviewer",
    model="claude-opus-5-6",
    system="You are a senior code reviewer.",
    tools=[
        {
            "type": "agent_toolset_20260401",
            "default_config": {"permission_policy": {"type": "auto"}},
            "configs": [
                {"name": "web_fetch", "enabled": False},
                {"name": "web_search", "enabled": False},
            ],
        },
        {
            "type": "custom",
            "name": "run_tests",
            "description": "Run the test suite",
            "input_schema": {
                "type": "object",
                "properties": {
                    "test_path": {"type": "string", "description": "Path to test file"}
                },
                "required": ["test_path"],
            },
            "permission_policy": {"type": "auto"},
        },
    ],
)

session = client.beta.sessions.create(
    agent={"type": "agent", "id": agent.id, "version": agent.version},
    environment_id=environment.id,
    async_tools={"type": "enabled"},
    title="Code review session",
    resources=[
        {
            "type": "github_repository",
            "url": "https://github.com/owner/repo",
            "mount_path": "/workspace/repo",
            "authorization_token": os.environ["GITHUB_TOKEN"],
            "checkout": {"type": "branch", "name": "main"},
        }
    ],
)
```

---

## Send a User Message

```python
client.beta.sessions.events.send(
    session_id=session.id,
    events=[
        {
            "type": "user.message",
            "content": [{"type": "text", "text": "Review the auth module"}],
        }
    ],
)
```

> Tip: **Stream-first:** Open the stream *before* (or concurrently with) sending the message. The stream only delivers events that occur after it opens - stream-after-send means early events arrive buffered in one batch. See [Steering Patterns](../../shared/managed-agents-events.md#steering-patterns).

---

## Define an Outcome (default kickoff for one deliverable)

When the session's job is one checkable deliverable - an artifact, a report, a PR - kick off with `user.define_outcome` instead of `user.message`: the harness grades each iteration against your rubric and the agent revises until it passes. Send one or the other, never both. See [Outcomes](../../shared/managed-agents-outcomes.md) for the event reference and rubric-writing guidance. The job below reads live prices, so its agent needs `web_search` and `web_fetch` set to `enabled: true`. Under the `limited` networking created above, those tools reach only the hosts in `allowed_hosts`, and with none listed they return no page or search result: list the sites the job reads there (a listed host is also open to the sandbox). When the sites can't be listed in advance, the other mode is `unrestricted`, which gives the whole sandbox full egress, not only the web tools: offer it to the user with that warning, do not choose it for them, and if they take it, keep secrets and sensitive files out of the sandbox (see [Environments](../../shared/managed-agents-environments.md)).

```python
STARTER_RUBRIC = """# Report rubric - starter, tune the criteria
- Output is a single `report.md` in /mnt/session/outputs/
- Every claim cites a source URL
- Includes a summary table with one row per competitor
- Prices are current as of the run date and each row says where it was read from
- No placeholder text, TODOs, or empty sections remain
"""

client.beta.sessions.events.send(
    session_id=session.id,
    events=[
        {
            "type": "user.define_outcome",
            "description": "Write a competitor-pricing report as report.md",
            "rubric": {"type": "text", "content": STARTER_RUBRIC},
            "max_iterations": 5,  # optional; default 3, max 20
        }
    ],
)
```

---

## Stream Events (SSE)

A stream can fail, or end with no error before the turn is over, so reconnect until you read the status that ends the turn (`shared/managed-agents-client-patterns.md` Pattern 1).

```python
import json

# Stream-first: open stream, then send while stream is live
with client.beta.sessions.events.stream(
    session_id=session.id,
) as stream:
    client.beta.sessions.events.send(
        session_id=session.id,
        events=[{"type": "user.message", "content": [{"type": "text", "text": "..."}]}],
    )
    for event in stream:
        ...  # process events

# Standalone stream iteration:
with client.beta.sessions.events.stream(
    session_id=session.id,
) as stream:
    for event in stream:
        if event.type == "agent.message":
            for block in event.content:
                if block.type == "text":
                    print(block.text, end="", flush=True)
        elif event.type == "agent.custom_tool_use":
            # Custom tool invocation
            print(f"\nCustom tool call: {event.name}")
            print(f"Input: {json.dumps(event.input)}")
            # evaluated_permission decides whether you run it (full loop below)
        elif (event.type == "agent.tool_use" or event.type == "agent.mcp_tool_use") and event.evaluated_permission == "ask":
            # Paused for your decision (always_ask, or auto with no determination)
            client.beta.sessions.events.send(
                session_id=session.id,
                events=[{
                    "type": "user.tool_confirmation",
                    "tool_use_id": event.id,
                    # you write approve(): ask a person or apply your own rule; deny when unattended
                    "result": "allow" if approve(event) else "deny",
                }],
            )
        elif event.type == "session.status_idle":
            print("\n--- Agent idle ---")
            if event.stop_reason.type != "requires_action":  # requires_action: waiting on you, keep streaming
                break
        elif event.type == "session.status_terminated":
            print("\n--- Session terminated ---")
            break
```

---

## Run Custom Tools with the Session Tool Runner

The SDK runs allowed custom tool calls for you, sends their results and reconnects. It doesn't send confirmations or show you the agent's messages, so run it beside your event loop. Here that is `follow_session`, which you write from Stream Events above with the async client. It sends the `user.message` and must reconnect until the turn is over (`shared/managed-agents-client-patterns.md` Pattern 1), because the runner stops when it returns. **Extend its `ask` branch to `agent.custom_tool_use`**, and leave running the tool to the runner. Don't block in `approve()` or an async tool: use `asyncio.to_thread`.

Use the latest SDK: an older runner can run a denied call. For its limits, and when to write the loop yourself, see `shared/managed-agents-tools.md` -> Custom Tools.

```python
import asyncio  # TaskGroup needs Python 3.11+

from anthropic import AsyncAnthropic, beta_async_tool

@beta_async_tool
async def run_tests(test_path: str) -> str:  # named as on the agent
    return "All 42 tests passed."

async def main() -> None:
    client = AsyncAnthropic()
    runner = client.beta.sessions.events.tool_runner(session.id, tools=[run_tests], max_idle=None)
    async with asyncio.TaskGroup() as group:
        running = group.create_task(runner.until_done())
        await follow_session(client)
        running.cancel()

asyncio.run(main())
```

---

## Provide Custom Tool Result

```python
client.beta.sessions.events.send(
    session_id=session.id,
    events=[
        {
            "type": "user.custom_tool_result",
            "custom_tool_use_id": "sevt_abc123",
            "content": [{"type": "text", "text": "All 42 tests passed."}],
        }
    ],
)
```

---

## Poll Events

```python
events = client.beta.sessions.events.list(
    session_id=session.id,
)
for event in events.data:
    print(f"{event.type}: {event.id}")
```

> Warning: **Prefer the SDK over raw `requests`/`httpx`.** If you hand-roll a poll loop, don't assume `timeout=(5, 60)` or `httpx.Timeout(120)` caps total call duration - both are **per-chunk** read timeouts (reset on every byte), so a trickling response can block forever. For a hard wall-clock deadline, track `time.monotonic()` at the loop level and bail explicitly, or wrap with `asyncio.wait_for()`. See [Receiving Events](../../shared/managed-agents-events.md#receiving-events).

---

## Full Streaming Loop with Custom Tools

This example handles each custom tool call by its `evaluated_permission`. You write `call_tool(name, input)` and `approved_by_user(name, input)`. Open the stream before you send the `user.message`.

```python
with client.beta.sessions.events.stream(session.id) as stream:
    for event in stream:
        match event.type:
            case "agent.custom_tool_use":
                match event.evaluated_permission:
                    case "allow":
                        client.beta.sessions.events.send(
                            session.id,
                            events=[
                                {
                                    "type": "user.custom_tool_result",
                                    "custom_tool_use_id": event.id,
                                    "content": [
                                        {
                                            "type": "text",
                                            "text": call_tool(event.name, event.input),
                                        }
                                    ],
                                },
                            ],
                        )
                    case "ask":
                        approved = approved_by_user(event.name, event.input)
                        client.beta.sessions.events.send(
                            session.id,
                            events=[
                                {
                                    "type": "user.tool_confirmation",
                                    "tool_use_id": event.id,
                                    "result": "allow" if approved else "deny",
                                },
                            ],
                        )
                        if approved:
                            client.beta.sessions.events.send(
                                session.id,
                                events=[
                                    {
                                        "type": "user.custom_tool_result",
                                        "custom_tool_use_id": event.id,
                                        "content": [
                                            {
                                                "type": "text",
                                                "text": call_tool(
                                                    event.name, event.input
                                                ),
                                            }
                                        ],
                                    },
                                ],
                            )
                # On deny, do nothing: the server answers the call itself.
            case "session.status_idle" if event.stop_reason.type != "requires_action":
                break
```

This example doesn't handle dropped streams or restarts, and it stops on a tool error or a failed send. If an interrupt closes a call before the tool starts, for example while someone is approving it, the tool still runs. The reference loop below handles all of these. For built-in and MCP tools, add the `ask` branch from Stream Events above.

---

## Reference: Custom Tool Loop

Start from this loop for a client that real users depend on, if a call can need approval or take over 325 seconds. It keeps each call's state from the session's own events, so it can reconnect or restart, answers calls side by side, and retries failed sends. It takes the first processed `user.tool_confirmation` for a call as the decision, whoever sent it, so another client or an earlier run of this process can approve, and an allow ends a prompt that is still open. A script that can use an API key, a Claude API access token or a self-hosted worker's cloud credentials can approve its own call this way, so keep those out of its reach (`shared/managed-agents-async-tools.md` -> Scripts can answer calls too). If you can't, record your user's answer before you send it, and run an `ask` call only if that record allows it. A tool that was running when the process died runs again, so make your tools safe to repeat.

Here `call_tool` and `approved_by_user` are `async`. The loop needs Python 3.11 or later, and `anthropic` 2.19.0 or later, the first version with permission policies on custom tools. Send the `user.message` before you start the loop. When it starts, the loop reads the history, and ends at once if the last turn there is over.

```python
import asyncio

from anthropic import APIError, AsyncAnthropic

sessions = AsyncAnthropic(max_retries=10).beta.sessions
seen, calls, states, tasks = set(), {}, {}, {}
done = False


async def send(event) -> None:
    while True:
        try:
            await sessions.events.send(session.id, events=[event])
            return
        except APIError as error:
            status = getattr(error, "status_code", None) or 500
            if status in (401, 403):
                raise
            if status < 500 and status not in (408, 409, 429):
                # A retry can't change this answer. For example, the session was archived.
                print(f"Send refused, so dropping it: {error}")
                return
            print(f"Send failed, retrying in 10 seconds: {error}")
            await asyncio.sleep(10)


async def confirm(call) -> None:
    approved = await approved_by_user(call.name, call.input)
    await send(
        {
            "type": "user.tool_confirmation",
            "tool_use_id": call.id,
            "result": "allow" if approved else "deny",
        }
    )


async def run(call) -> None:
    is_error = False
    try:
        text = await call_tool(call.name, call.input)
    except Exception as error:
        text, is_error = f"Tool failed: {error}", True
    await send(
        {
            "type": "user.custom_tool_result",
            "custom_tool_use_id": call.id,
            "content": [{"type": "text", "text": text or "(no output)"}],
            "is_error": is_error,
        }
    )


def track(event) -> None:
    global done
    if event.id in seen:
        return
    if event.processed_at:
        seen.add(event.id)
    elif event.type == "user.tool_confirmation":
        # This confirmation is only queued, and the server can still drop it.
        return
    match event.type:
        case "agent.custom_tool_use" | "agent.tool_use" | "agent.mcp_tool_use":
            calls[event.id] = event
        case "user.tool_confirmation":
            states.setdefault(event.tool_use_id, event.result)
        case "user.custom_tool_result":
            states[event.custom_tool_use_id] = "closed"
        case "agent.tool_result":
            states[event.tool_use_id] = "closed"
        case "agent.mcp_tool_result":
            states[event.mcp_tool_use_id] = "closed"
        case "session.thread_status_idle":
            if event.stop_reason.type != "requires_action":
                drop_thread(event.session_thread_id)
        case "session.thread_status_terminated":
            drop_thread(event.session_thread_id)
        case "session.status_idle":
            done = event.stop_reason.type != "requires_action"
            if done:
                calls.clear()
        case "session.status_running" | "user.message" | "user.define_outcome":
            done = False
        case "session.status_terminated" | "session.deleted":
            calls.clear()


# When the server closes a subagent's call, this stream can show only the thread's status.
def drop_thread(thread_id: str) -> None:
    for call in list(calls.values()):
        if call.session_thread_id == thread_id:
            del calls[call.id]


def next_step(call):
    state = states.get(call.id, call.evaluated_permission)
    if state == "ask":
        return confirm
    if call.type != "agent.custom_tool_use" or state in ("deny", "closed"):
        return None
    if state == "allow":
        return run
    raise RuntimeError(f"Not running {call.id}: its permission is {state}")


def update_tasks(group) -> None:
    steps = {(next_step(call), call.id): call for call in calls.values()}
    for key in tasks.keys() - steps.keys():
        tasks.pop(key).cancel()
    for (step, call_id), call in steps.items():
        if step and (step, call_id) not in tasks:
            tasks[step, call_id] = group.create_task(step(call))


async def main() -> None:
    global done
    async with asyncio.TaskGroup() as group:
        while True:
            try:
                # Open the stream before listing history, so no event falls between them.
                async with await sessions.events.stream(session.id) as stream:
                    if (await sessions.retrieve(session.id)).status == "terminated":
                        break
                    # Rebuild from the whole history, so nothing depends on what an earlier stream delivered.
                    seen.clear()
                    calls.clear()
                    states.clear()
                    done = False
                    async for event in sessions.events.list(session.id):
                        track(event)
                    update_tasks(group)
                    if done:
                        break
                    async for event in stream:
                        track(event)
                        update_tasks(group)
                        if done:
                            break
            except APIError as error:
                status = getattr(error, "status_code", None) or 500
                # An error event inside the stream has status 200, and reconnects.
                if 400 <= status < 500 and status not in (408, 409, 429):
                    raise
                print(f"Stream failed, reconnecting: {error}")
            await asyncio.sleep(1)
        for task in tasks.values():
            task.cancel()


asyncio.run(main())
```

---

## Upload a File

```python
with open("data.csv", "rb") as f:
    file = client.beta.files.upload(
        file=f,
    )

# Use in a session
session = client.beta.sessions.create(
    agent={"type": "agent", "id": agent.id, "version": agent.version},
    environment_id=environment.id,
    async_tools={"type": "enabled"},
    resources=[{"type": "file", "file_id": file.id, "mount_path": "/data.csv"}],
)
```

---

## List and Download Session Files

List files the agent wrote to `/mnt/session/outputs/` during a session, then download them.

```python
import os

out_dir = os.path.join("session_files", session.id)
os.makedirs(out_dir, exist_ok=True)

# List files associated with a session
files = client.beta.files.list(
    scope_id=session.id,
    betas=["managed-agents-2026-04-01"],
)
for f in files.data:
    if not f.downloadable:
        continue  # the list also holds the files you mounted
    file_content = client.beta.files.download(f.id)
    # f.filename is untrusted, so don't use it as a path
    out_path = os.path.join(out_dir, f.id)
    file_content.write_to_file(out_path)
    print(f"Saved {f.filename} to {out_path}")
```

> Tip: There's a brief indexing lag (~1-3s) between `session.status_idle` and output files appearing in `files.list`. Retry once or twice if the list is empty.

---

## Session Management

```python
# Get session details
session = client.beta.sessions.retrieve(session_id="sesn_011CZxAbc123Def456")
print(session.status, session.usage)

# List sessions
sessions = client.beta.sessions.list()

# Delete a session
client.beta.sessions.delete(session_id="sesn_011CZxAbc123Def456")

# Archive a session
client.beta.sessions.archive(session_id="sesn_011CZxAbc123Def456")
```

---

## MCP Server Integration

```python
# Agent declares MCP server (no auth here - auth goes in a vault)
agent = client.beta.agents.create(
    name="MCP Agent",
    model="claude-opus-5-6",
    mcp_servers=[
        {"type": "url", "name": "my-tools", "url": "https://my-mcp-server.example.com/sse"},
    ],
    tools=[
        {
            "type": "agent_toolset_20260401",
            "default_config": {"enabled": True, "permission_policy": {"type": "auto"}},
            "configs": [
                {"name": "web_fetch", "enabled": False},
                {"name": "web_search", "enabled": False},
            ],
        },
        {"type": "mcp_toolset", "mcp_server_name": "my-tools"},
    ],
)

# Session attaches vault(s) containing credentials for those MCP server URLs
session = client.beta.sessions.create(
    agent=agent.id,
    environment_id=environment.id,
    async_tools={"type": "enabled"},
    vault_ids=[vault.id],
)
```

See `shared/managed-agents-tools.md` §Vaults for creating vaults and adding credentials.
