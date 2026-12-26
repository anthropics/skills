# Managed Agents - Async Tools

**A session has async tools only if it was created with them.** Without them, the agent does nothing else until its tool calls have results, and the other `shared/managed-agents-*.md` files describe that. With them, the agent can keep working and answer your messages while calls run. Turn them on for new sessions and deployments, and tell the user. Leave them off when the user says no or says all work must stop while a person decides, on Amazon Bedrock, on a self-hosted Claude Managed Agents server (`https://platform.claude.com/docs/en/managed-agents/self-hosted/differences.md`; not the same as a self-hosted sandbox), on a model that doesn't support them, or when the client already exists. They change how the client must answer calls, an approval then holds only its own call and not the agent, and they can add runtime and token cost.

This file is a summary. Read the docs (`https://platform.claude.com/docs/en/managed-agents/async-tools.md` and the pages it links to) for the supported models and platforms, for samples in other languages, before changing an existing client ("Update an existing client"), and for any case this file doesn't cover. The Messages API's async tools are a different feature: there, your code tells the model that a call is still running and sends its result later. Here the server does that, and each call gets at most one result.

## Turn them on

```python
session = client.beta.sessions.create(
    agent=AGENT_ID,
    environment_id=ENVIRONMENT_ID,
    async_tools={"type": "enabled"},
)
```

- **Create-only:** no session update turns them on or off. The setting covers the primary thread, subagents and the threads of workflow runs, and their waiting calls reach the session stream as they come. It doesn't cover an advisor's thread or an outcome evaluation's. Omitting the field means `{"type": "disabled"}`, and `null` is a 400. Every session response has `async_tools`, so check it when your code handles a session it didn't create. A self-hosted Claude Managed Agents server leaves the field out, and reading it there throws an error in the Java, C# and PHP SDKs.
- **If the create fails:** a 400 with `error.details.error_code: "async_tools_unsupported"` means that a model doesn't support async tools, or that they aren't offered to the caller or for the session's configuration. The API checks the agent's model after any overrides, and the model of each predefined agent the agent lists, even one the session never starts. It doesn't check the advisor's model. Create the session again without the field, and tell the user.
- **Scheduled deployments** accept the field on create and update, and each run's session copies it, so a change applies from the next run. The same model check runs when you turn it on and when you change the agent while it's on. For a run that can't have them, see `shared/managed-agents-scheduled-deployments.md` § Failure behavior.
- **SDK and `ant` CLI:** use the latest version; an older one doesn't have the field. If `EnvironmentWorker` or the session tool runner serves the calls, update it before you use async tools.

## Answer each call when its event arrives

The agent writes scripts that call its tools, and Anthropic's servers run the scripts. No event shows a script, but each call that runs has its usual events. The session stays `running` while anything else can continue, so for a call that waits on you a `session.status_idle` event (or a `session.status_idled` webhook) might never come. A client that relies on webhooks has to keep a stream open, or list the events of `running` sessions too.

- **Don't wait for an idle.** When an `agent.custom_tool_use` event arrives with `evaluated_permission` set to `allow`, start the tool. When any tool-use event arrives with it set to `ask`, allow or deny it, and start a custom tool whose call you allowed when the server echoes your confirmation. Don't run a call with `deny` (`shared/managed-agents-tools.md` § Custom Tools). You can answer while the session is `running`, in any order. Don't wait for more calls first, because the server can hold back a call until you answer others.
- **Run slow tools in the background,** so that the loop keeps reading the stream. Calls can run at the same time, so guard what your tools share. In a chat client, also read the user's input outside that loop, and send each message at once with `events.send`, even while calls are open.
- **Reconnect until the turn is over.** A stream can drop, and the server can end it with no error after several minutes with no event, such as during one long call. Then read the history for what you missed.
- **Run each call once.** Several idle events can list the same call, even one you already started, so record each call's event ID before you start it, and its result before you send it, in storage that outlives your client. "Reference: Custom Tool Loop" in the Python and TypeScript READMEs works with async tools but keeps no such record, so add one unless your tools are safe to repeat.
- **The idle-break gate still holds** (`shared/managed-agents-client-patterns.md` Pattern 5): keep reading at `requires_action`, stop at any other idle.

```python
import itertools
import threading
import time

import anthropic

seen: set[str] = set()  # event IDs already handled; to survive a restart, see Reconnecting below
closed: set[str] = set()  # IDs of the calls that have a result
asked = {}  # custom tool calls that wait for the echo of a confirmation
approved: set[str] = set()  # IDs of the calls that this client allowed
approval_lock = threading.Lock()  # a person sees one approval at a time


def send(reply) -> None:
    # Extra retries: the call waits until it has an answer
    client.with_options(max_retries=100).beta.sessions.events.send(session.id, events=[reply])


def confirm(call) -> None:
    try:
        with approval_lock:
            # you write approve(): ask a person or apply your own rule; deny when unattended
            result = "allow" if approve(call) else "deny"
    except Exception:
        result = "deny"
    if result == "allow":
        approved.add(call.id)
    send({"type": "user.tool_confirmation", "tool_use_id": call.id, "result": result})


def run(call) -> None:
    try:
        if call.evaluated_permission == "ask" and call.id not in approved:
            raise PermissionError("this client didn't approve the call")
        # your own code, which returns text; before a step that can't be undone, check that call.id isn't in closed
        text, is_error = run_custom_tool(call) or "(no output)", False
    except Exception as error:
        text, is_error = f"{call.name} failed: {error}", True  # the agent reads this text
    send({
        "type": "user.custom_tool_result",
        "custom_tool_use_id": call.id,
        "content": [{"type": "text", "text": text}],
        "is_error": is_error,
    })


def note_result(event) -> None:
    if event.type == "user.custom_tool_result":
        closed.add(event.custom_tool_use_id)
    elif event.type in ("agent.tool_result", "user.tool_result"):
        closed.add(event.tool_use_id)
    elif event.type == "agent.mcp_tool_result":
        closed.add(event.mcp_tool_use_id)


# After a reconnect, this code can start a call whose subagent thread has terminated. To drop such calls, also track session.thread_status_terminated
def handle(event) -> bool:
    """Return True when the turn is over."""
    if event.id in seen:
        return False
    seen.add(event.id)
    note_result(event)
    if event.type in ("agent.tool_use", "agent.mcp_tool_use", "agent.custom_tool_use") and event.id not in closed:
        is_custom = event.type == "agent.custom_tool_use"
        if event.evaluated_permission == "ask":
            if is_custom:
                asked[event.id] = event
            # A running tool finishes before the program exits; an unanswered approval doesn't hold it up
            threading.Thread(target=confirm, args=(event,), daemon=True).start()
        elif event.evaluated_permission == "allow" and is_custom:
            threading.Thread(target=run, args=(event,)).start()
        elif is_custom and event.evaluated_permission != "deny":
            raise RuntimeError(f"Not running {event.id}: its permission is {event.evaluated_permission}")
    elif event.type == "user.tool_confirmation":
        call = asked.pop(event.tool_use_id, None)
        if call and event.result == "allow" and call.id not in closed:
            threading.Thread(target=run, args=(call,)).start()
    elif event.type == "agent.message":
        for block in event.content:
            if block.type == "text":
                print(block.text)
    elif event.type == "session.error":
        print(f"Session error: {event.error.message}")  # scripts can stay open, so keep reading
    elif event.type == "session.status_idle":
        if event.stop_details:
            print(f"Stopped early: {event.stop_details.type}")  # such as a refusal
        return event.stop_reason.type != "requires_action"
    return event.type == "session.status_terminated"


def run_turn(text: str) -> None:
    message = {"type": "user.message", "content": [{"type": "text", "text": text}]}
    for event in client.beta.sessions.events.list(session.id, types=["session.status_idle"]):
        seen.add(event.id)  # an earlier turn's idle doesn't end this one
    client.beta.sessions.events.send(session.id, events=[message])
    while True:
        try:
            with client.beta.sessions.events.stream(session.id) as stream:
                # A stream sends only new events, so read the earlier ones from the history
                history = [e for e in client.beta.sessions.events.list(session.id) if e.processed_at]
                for event in history:
                    note_result(event)
                if any(handle(event) for event in itertools.chain(history, stream)):
                    return
        except anthropic.APIError as error:
            if getattr(error, "status_code", None) in (400, 401, 403, 404):
                raise
        time.sleep(1)  # the stream failed or ended early: reconnect


run_turn("Deploy main to staging.")  # one turn at a time, and only on a session that this process created
```

## What else is different

- **Messages:** a `user.message` is accepted at `requires_action`, and a `system.message` can follow it in the same request. The agent might answer before or after the open calls end. Its reply might wait until a script gives output, or never arrive as an `agent.message` (see Agent text below). Except after some stops (see the docs), the message doesn't answer or cancel a call. Some requests at `requires_action` still get a 400, such as a `user.define_outcome`, or a `user.message` with a `user.interrupt` in the same request. So does a `user.message` at the session's budget.
- **Approvals hold one call, not the agent.** Its other work goes on while a call waits for your decision, and a custom tool that asks a person doesn't stop that work. So put `always_ask` on the tool that performs the action, or check the approval in your own code that performs it. A call that you allow can start while an earlier call still waits. A confirmation covers the call's input, not the files or the shell's working directory and variables, which other calls can change while it waits. The agent can also reach the same goal another way before you answer.
- **Scripts can answer calls too.** A script can send a custom tool's result itself if its calls can use a credential that the API accepts for that, so such a result isn't proof of approval. A result that appears before you send yours isn't yours, and the call ID doesn't show who wrote a later one. With a Developer API key or a Claude API access token, a script can even confirm its own call, so don't give the agent one. A self-hosted worker's AWS or Google Cloud credentials let a script do the same, so run tool calls where they can't reach those credentials or the cloud metadata server.
- **`bash` in a cloud environment:** all the scripts of a thread share the thread's shell, so a call can wait for the running one to end. The working directory and environment variables can carry over from one call to the next, even across scripts, but the shell can restart at any time, so don't rely on them. A process that a call leaves in the background doesn't keep the session `running`, can outlive an interrupt, and can stop when the sandbox gets no calls for a few minutes.
- **Calls keep their time limits,** such as about 5 minutes for `bash`. A custom tool that `EnvironmentWorker` or the session tool runner serves gets 325 seconds. One that your own code answers without either helper has no limit, so use that for longer work.
- **The server can close a call before you answer.** It closes a script's open calls when it ends the script, such as at a `user.interrupt` (which ends all scripts on the threads it reaches) or when the agent ends the script. It also closes a waiting call when you remove its tool from the primary thread's agent, and that script continues. The server writes an error result for the call (for a custom tool, a `user.custom_tool_result` that you didn't send) and ignores a later answer. For a subagent's call, a copy of that result usually reaches the primary thread's stream, sometimes before the call's own event, so don't start a call that already has a result, or whose thread has terminated. Your own code keeps running, so check for a result before each step that can't be undone. A self-hosted worker can still run a closed call, so don't rely on the close to prevent the action there.
- **Refusals and errors** can stop the agent but leave its scripts open. Runtime accrues while the scripts work, and can also accrue while the server has paused them because the agent has a lot of unread output. A `user.interrupt` ends them. Read `session.error` events, and check whether `stop_details.type` is `refusal` on every idle, including one with `requires_action`. Only an idle reports a refusal, and one might never come, so a `running` session that has gone quiet can need a `user.message` or a `user.interrupt`. "If a turn stops while scripts are open" in the docs says what each stop does.
- **Cost:** runtime accrues whenever the session is `running`, including while the agent only waits for a script or a call the server runs. A call that waits on you accrues no runtime once nothing else runs and the session is idle. At the budget, new calls don't run. Open scripts and their open calls can continue, and a call you allow still runs, so the list cost can pass the cap. The server ends a script that makes another call after its first budget error, and scripts that it had paused because the agent has a lot of unread output. To keep those scripts, raise or remove the budget before any open call on their thread gets a result. For a call that waits on you, that means before you answer it. If only MCP Tasks run on a thread, the server cancels them and ends their scripts. Set the `budget` when you create the session, because it can't be added later.
- **Reconnecting:** a call can wait on you while the session is `running`, so the latest idle might not list it. The sample finds such calls in the history, and `seen` keeps it from starting one twice. After a restart `seen` is empty, so follow "Reconnect to a session" in the docs and check your own record before you start a call, because the history also lists answered calls. For a recorded call, send its result when you have it, or, if the work was lost, an error result that says the outcome is unknown.
- **Agent text:** text in a response that also starts a script or waits for one might have no `agent.message` event. To make a report more likely while scripts are open, send a message that asks for one.
- **Outcomes:** an evaluation waits until no script is open or a stop ends the turn.
