# Managed Agents - TypeScript

> **Bindings not shown here:** This README covers the most common managed-agents flows for TypeScript. If you need a class, method, namespace, field, or behavior that isn't shown, fetch the TypeScript SDK repo **or the relevant docs page** from `shared/live-sources.md` rather than guess. Do not extrapolate from cURL shapes or another language's SDK.

> **Agents are persistent - create once, reference by ID.** Store the agent ID returned by `agents.create` and pass it to every subsequent `sessions.create`; do not call `agents.create` in the request path. **Recommended:** define agents and environments as version-controlled files synced with `ant apply` - see `shared/anthropic-cli.md` (its live-docs URL is in `shared/live-sources.md`). The CLI owns the control plane (create/update); your code owns the data plane (sessions with the stored ID). The examples below show in-code creation for when you must provision programmatically; in production the create call belongs in setup, not in the request path.

## Installation

```bash
npm install @anthropic-ai/sdk
```

## Client Initialization

```typescript
import Anthropic from "@anthropic-ai/sdk";

// Default - resolves credentials from the environment:
// ANTHROPIC_API_KEY, or ANTHROPIC_AUTH_TOKEN, or an `ant auth login` profile.
// Prefer this for local dev; don't hardcode a key.
const client = new Anthropic();

// Explicit API key (only when you must inject a specific key)
const client = new Anthropic({ apiKey: "your-api-key" });
```

---

## Create an Environment

```typescript
const environment = await client.beta.environments.create(
  {
    name: "my-dev-env",
    config: {
      type: "cloud",
      networking: { type: "limited", allow_package_managers: true, allow_mcp_servers: true },
    },
  },
);
console.log(environment.id); // env_...
```

---

## Create an Agent (required first step)

> Warning: **A session needs an agent that already exists.** `model`/`system`/`tools` are set on the agent object; a session can override them for that session only, with the `agent_with_overrides` form of `agent` (`shared/managed-agents-core.md` § Override agent configuration for a session). Always start with `agents.create()` - the session takes `agent: agent.id` or `agent: { type: "agent", id: agent.id, version: agent.version }`.

### Minimal

The examples on this page turn both web tools off. Set `enabled` to true on `web_fetch` / `web_search` only when the job as described needs the web (a general-purpose or open-ended job stays off; tell the user how to switch it on) - see `shared/managed-agents-tools.md` § Agent Toolset. They also set the `auto` permission policy, under which a call can pause for your approval - the event loop under Stream Events answers it. When nobody is watching the run, answer `deny`; never answer `allow` to every paused call.

```typescript
// 1. Create the agent (reusable, versioned)
const agent = await client.beta.agents.create(
  {
    name: "Coding Assistant",
    model: "claude-opus-5-6",
    tools: [
      {
        type: "agent_toolset_20260401",
        default_config: { enabled: true, permission_policy: { type: "auto" } },
        configs: [
          { name: "web_fetch", enabled: false },
          { name: "web_search", enabled: false },
        ],
      },
    ],
  },
);

// 2. Start a session
const session = await client.beta.sessions.create(
  {
    agent: { type: "agent", id: agent.id, version: agent.version },
    environment_id: environment.id,
    async_tools: { type: "enabled" },
  },
);
console.log(session.id, session.status);
console.log(`Trace: https://platform.claude.com/workspaces/default/agents/sessions/${session.id}`); // swap 'default' for your workspace ID if the API key is not in the Default workspace
```

### With system prompt and custom tools

```typescript
const agent = await client.beta.agents.create(
  {
    name: "Code Reviewer",
    model: "claude-opus-5-6",
    system: "You are a senior code reviewer.",
    tools: [
      {
        type: "agent_toolset_20260401",
        default_config: { enabled: true, permission_policy: { type: "auto" } },
        configs: [
          { name: "web_fetch", enabled: false },
          { name: "web_search", enabled: false },
        ],
      },
      {
        type: "custom",
        name: "run_tests",
        description: "Run the test suite",
        input_schema: {
          type: "object",
          properties: {
            test_path: { type: "string", description: "Path to test file" },
          },
          required: ["test_path"],
        },
        permission_policy: { type: "auto" },
      },
    ],
  },
);

const session = await client.beta.sessions.create(
  {
    agent: { type: "agent", id: agent.id, version: agent.version },
    environment_id: environment.id,
    async_tools: { type: "enabled" },
    title: "Code review session",
    resources: [
      {
        type: "github_repository",
        url: "https://github.com/owner/repo",
        mount_path: "/workspace/repo",
        authorization_token: process.env.GITHUB_TOKEN,
        checkout: { type: "branch", name: "main" },
      },
    ],
  },
);
```

---

## Send a User Message

```typescript
await client.beta.sessions.events.send(
  session.id,
  {
    events: [
      {
        type: "user.message",
        content: [{ type: "text", text: "Review the auth module" }],
      },
    ],
  },
);
```

> Tip: **Stream-first:** Open the stream *before* (or concurrently with) sending the message. The stream only delivers events that occur after it opens - stream-after-send means early events arrive buffered in one batch. See [Steering Patterns](../../shared/managed-agents-events.md#steering-patterns).

---

## Define an Outcome (default kickoff for one deliverable)

When the session's job is one checkable deliverable - an artifact, a report, a PR - kick off with `user.define_outcome` instead of `user.message`: the harness grades each iteration against your rubric and the agent revises until it passes. Send one or the other, never both. See [Outcomes](../../shared/managed-agents-outcomes.md) for the event reference and rubric-writing guidance. The job below reads live prices, so its agent needs `web_search` and `web_fetch` set to `enabled: true`. Under the `limited` networking created above, those tools reach only the hosts in `allowed_hosts`, and with none listed they return no page or search result: list the sites the job reads there (a listed host is also open to the sandbox). When the sites can't be listed in advance, the other mode is `unrestricted`, which gives the whole sandbox full egress, not only the web tools: offer it to the user with that warning, do not choose it for them, and if they take it, keep secrets and sensitive files out of the sandbox (see [Environments](../../shared/managed-agents-environments.md)).

```typescript
const STARTER_RUBRIC = `# Report rubric - starter, tune the criteria
- Output is a single \`report.md\` in /mnt/session/outputs/
- Every claim cites a source URL
- Includes a summary table with one row per competitor
- Prices are current as of the run date and each row says where it was read from
- No placeholder text, TODOs, or empty sections remain
`;

await client.beta.sessions.events.send(
  session.id,
  {
    events: [
      {
        type: "user.define_outcome",
        description: "Write a competitor-pricing report as report.md",
        rubric: { type: "text", content: STARTER_RUBRIC },
        max_iterations: 5, // optional; default 3, max 20
      },
    ],
  },
);
```

---

## Stream Events (SSE)

A stream can fail, or end with no error before the turn is over, so reconnect until you read the status that ends the turn (`shared/managed-agents-client-patterns.md` Pattern 1).

```typescript
// Stream-first: open stream and send concurrently
const [events] = await Promise.all([
  collectStream(session.id),
  client.beta.sessions.events.send(
    session.id,
    { events: [{ type: "user.message", content: [{ type: "text", text: "..." }] }] },
  ),
]);

// Standalone stream iteration:
const stream = await client.beta.sessions.events.stream(
  session.id,
);

loop: for await (const event of stream) {
  switch (event.type) {
    case "agent.message":
      for (const block of event.content) {
        if (block.type === "text") {
          process.stdout.write(block.text);
        }
      }
      break;
    case "agent.custom_tool_use":
      // Custom tool invocation
      console.log(`\nCustom tool call: ${event.name}`);
      console.log(`Input: ${JSON.stringify(event.input)}`);
      // evaluated_permission decides whether you run it (full loop below)
      break;
    case "agent.tool_use":
    case "agent.mcp_tool_use":
      if (event.evaluated_permission === "ask") {
        // Paused for your decision (always_ask, or auto with no determination)
        await client.beta.sessions.events.send(session.id, {
          events: [
            {
              type: "user.tool_confirmation",
              tool_use_id: event.id,
              // you write approve(): ask a person or apply your own rule; deny when unattended
              result: (await approve(event)) ? "allow" : "deny",
            },
          ],
        });
      }
      break;
    case "session.status_idle":
      console.log("\n--- Agent idle ---");
      if (event.stop_reason.type !== "requires_action") break loop; // requires_action: waiting on you, keep streaming
      break;
    case "session.status_terminated":
      console.log("\n--- Session terminated ---");
      break loop;
  }
}
```

---

## Run Custom Tools with the Session Tool Runner

The SDK runs allowed custom tool calls for you, sends their results and reconnects. It doesn't send confirmations or show you the agent's messages, so run it beside your event loop. Here that is `followSession`, which you write from Stream Events above. It sends the `user.message` and must reconnect until the turn is over (`shared/managed-agents-client-patterns.md` Pattern 1), because the runner stops when it returns. **Extend its `ask` branch to `agent.custom_tool_use`**, and leave running the tool to the runner.

Use the latest SDK: an older runner can run a denied call. For its limits, and when to write the loop yourself, see `shared/managed-agents-tools.md` -> Custom Tools.

```typescript
import { betaZodTool } from "@anthropic-ai/sdk/helpers/beta/zod";
import { z } from "zod/v4";

const runTests = betaZodTool({
  name: "run_tests", // named as on the agent
  description: "Run the test suite",
  inputSchema: z.object({ test_path: z.string() }),
  run: async () => "All 42 tests passed.",
});

// maxIdleMs: 0 means no idle timeout.
const runner = client.beta.sessions.events.toolRunner(session.id, { tools: [runTests], maxIdleMs: 0 });
async function runTools() {
  for await (const call of runner) if (call.isError) console.error(`${call.name} failed`);
}
const stop = new AbortController(); // followSession passes the signal to its requests
try {
  await Promise.all([runTools(), followSession(stop.signal).finally(() => runner.abort())]);
} finally {
  stop.abort();
}
```

---

## Provide Custom Tool Result

```typescript
await client.beta.sessions.events.send(
  session.id,
  {
    events: [
      {
        type: "user.custom_tool_result",
        custom_tool_use_id: "sevt_abc123",
        content: [{ type: "text", text: "All 42 tests passed." }],
      },
    ],
  },
);
```

---

## Poll Events

```typescript
const events = await client.beta.sessions.events.list(
  session.id,
);
for (const event of events.data) {
  console.log(`${event.type}: ${event.id}`);
}
```

---

## Full Streaming Loop with Custom Tools

This example handles each custom tool call by its `evaluated_permission`. You write `callTool(name, input)` and `approvedByUser(name, input)`. Open the stream before you send the `user.message`.

```typescript
const stream = await client.beta.sessions.events.stream(session.id);

loop: for await (const event of stream) {
  switch (event.type) {
    case "agent.custom_tool_use":
      switch (event.evaluated_permission) {
        case "allow": {
          await client.beta.sessions.events.send(session.id, {
            events: [
              {
                type: "user.custom_tool_result",
                custom_tool_use_id: event.id,
                content: [{ type: "text", text: await callTool(event.name, event.input) }]
              }
            ]
          });
          break;
        }
        case "ask": {
          const approved = await approvedByUser(event.name, event.input);
          await client.beta.sessions.events.send(session.id, {
            events: [
              {
                type: "user.tool_confirmation",
                tool_use_id: event.id,
                result: approved ? "allow" : "deny"
              }
            ]
          });
          if (approved) {
            await client.beta.sessions.events.send(session.id, {
              events: [
                {
                  type: "user.custom_tool_result",
                  custom_tool_use_id: event.id,
                  content: [{ type: "text", text: await callTool(event.name, event.input) }]
                }
              ]
            });
          }
          break;
        }
      }
      // On deny, do nothing: the server answers the call itself.
      break;
    case "session.status_idle":
      if (event.stop_reason.type !== "requires_action") {
        break loop;
      }
      break;
  }
}
```

This example doesn't handle dropped streams or restarts, and it stops on a tool error or a failed send. If an interrupt closes a call before the tool starts, for example while someone is approving it, the tool still runs. The reference loop below handles all of these. For built-in and MCP tools, add the `ask` branch from Stream Events above.

---

## Reference: Custom Tool Loop

Start from this loop for a client that real users depend on, if a call can need approval or take over 325 seconds. It keeps each call's state from the session's own events, so it can reconnect or restart, answers calls side by side, and retries failed sends. It takes the first processed `user.tool_confirmation` for a call as the decision, whoever sent it, so another client or an earlier run of this process can approve, and an allow ends a prompt that is still open. A script that can use an API key, a Claude API access token or a self-hosted worker's cloud credentials can approve its own call this way, so keep those out of its reach (`shared/managed-agents-async-tools.md` -> Scripts can answer calls too). If you can't, record your user's answer before you send it, and run an `ask` call only if that record allows it. A tool that was running when the process died runs again, so make your tools safe to repeat.

Here `callTool` and `approvedByUser` also take an `AbortSignal`, and should stop when it aborts. The loop needs `@anthropic-ai/sdk` 1.19.0 or later, the first version with permission policies on custom tools. Send the `user.message` before you start the loop. When it starts, the loop reads the history, and ends at once if the last turn there is over.

```typescript
import { setTimeout as sleep } from "node:timers/promises";

const sessions = client.withOptions({ maxRetries: 10 }).beta.sessions;

type ToolCall =
  | Anthropic.Beta.Sessions.BetaManagedAgentsAgentCustomToolUseEvent
  | Anthropic.Beta.Sessions.BetaManagedAgentsAgentToolUseEvent
  | Anthropic.Beta.Sessions.BetaManagedAgentsAgentMCPToolUseEvent;

const seen = new Set<string>();
const calls = new Map<string, ToolCall>();
const states = new Map<string, string>();
const tasks = new Map<string, AbortController>();
let done = false;

async function send(
  event: Anthropic.Beta.Sessions.BetaManagedAgentsEventParams,
  signal: AbortSignal
) {
  while (true) {
    try {
      await sessions.events.send(session.id, { events: [event] }, { signal });
      return;
    } catch (error) {
      if (signal.aborted || !(error instanceof Anthropic.APIError)) throw error;
      const status = error.status ?? 500;
      if (status === 401 || status === 403) throw error;
      if (status < 500 && ![408, 409, 429].includes(status)) {
        // A retry can't change this answer. For example, the session was archived.
        console.log(`Send refused, so dropping it: ${error}`);
        return;
      }
      console.log(`Send failed, retrying in 10 seconds: ${error}`);
      await sleep(10_000, undefined, { signal });
    }
  }
}

async function confirm(call: ToolCall, signal: AbortSignal) {
  const approved = await approvedByUser(call.name, call.input, signal);
  await send(
    {
      type: "user.tool_confirmation",
      tool_use_id: call.id,
      result: approved ? "allow" : "deny"
    },
    signal
  );
}

async function run(call: ToolCall, signal: AbortSignal) {
  let text: string;
  let isError = false;
  try {
    text = await callTool(call.name, call.input, signal);
  } catch (error) {
    text = `Tool failed: ${error}`;
    isError = true;
  }
  await send(
    {
      type: "user.custom_tool_result",
      custom_tool_use_id: call.id,
      content: [{ type: "text", text: text || "(no output)" }],
      is_error: isError
    },
    signal
  );
}

function track(event: Anthropic.Beta.Sessions.BetaManagedAgentsStreamSessionEvents) {
  if (!("id" in event) || seen.has(event.id)) return;
  if (event.processed_at) {
    seen.add(event.id);
  } else if (event.type === "user.tool_confirmation") {
    // This confirmation is only queued, and the server can still drop it.
    return;
  }
  switch (event.type) {
    case "agent.custom_tool_use":
    case "agent.tool_use":
    case "agent.mcp_tool_use":
      calls.set(event.id, event);
      break;
    case "user.tool_confirmation":
      if (!states.has(event.tool_use_id)) states.set(event.tool_use_id, event.result);
      break;
    case "user.custom_tool_result":
      states.set(event.custom_tool_use_id, "closed");
      break;
    case "agent.tool_result":
      states.set(event.tool_use_id, "closed");
      break;
    case "agent.mcp_tool_result":
      states.set(event.mcp_tool_use_id, "closed");
      break;
    case "session.thread_status_idle":
      if (event.stop_reason.type !== "requires_action") dropThread(event.session_thread_id);
      break;
    case "session.thread_status_terminated":
      dropThread(event.session_thread_id);
      break;
    case "session.status_idle":
      done = event.stop_reason.type !== "requires_action";
      if (done) calls.clear();
      break;
    case "session.status_running":
    case "user.message":
    case "user.define_outcome":
      done = false;
      break;
    case "session.status_terminated":
    case "session.deleted":
      calls.clear();
      break;
  }
}

// When the server closes a subagent's call, this stream can show only the thread's status.
function dropThread(threadId: string) {
  for (const call of calls.values()) {
    if (call.session_thread_id === threadId) calls.delete(call.id);
  }
}

function nextStep(call: ToolCall) {
  const state = states.get(call.id) ?? call.evaluated_permission;
  if (state === "ask") return confirm;
  if (call.type !== "agent.custom_tool_use" || state === "deny" || state === "closed") return;
  if (state === "allow") return run;
  return () => Promise.reject(new Error(`Not running ${call.id}: its permission is ${state}`));
}

function updateTasks() {
  const steps = new Map<string, (signal: AbortSignal) => Promise<void>>();
  for (const call of calls.values()) {
    const step = nextStep(call);
    if (step) steps.set(`${step.name} ${call.id}`, (signal) => step(call, signal));
  }
  for (const [key, task] of tasks) {
    if (!steps.has(key)) task.abort();
  }
  for (const [key, start] of steps) {
    if (tasks.has(key)) continue;
    const task = new AbortController();
    tasks.set(key, task);
    start(task.signal).catch((error) => {
      if (task.signal.aborted) return;
      console.error(error);
      process.exit(1);
    });
  }
}

while (true) {
  let stream;
  try {
    // Open the stream before listing history, so no event falls between them.
    stream = await sessions.events.stream(session.id);
    if ((await sessions.retrieve(session.id)).status === "terminated") break;
    // Rebuild from the whole history, so nothing depends on what an earlier stream delivered.
    seen.clear();
    calls.clear();
    states.clear();
    done = false;
    for await (const event of sessions.events.list(session.id)) track(event);
    updateTasks();
    if (done) break;
    try {
      for await (const event of stream) {
        track(event);
        updateTasks();
        if (done) break;
      }
    } catch (error) {
      // Some runtimes raise their own error when an open stream times out, so every failure here reconnects.
      console.log(`Stream failed, reconnecting: ${error}`);
    }
  } catch (error) {
    if (!(error instanceof Anthropic.APIError)) throw error;
    const status = error.status ?? 500;
    if (status < 500 && ![408, 409, 429].includes(status)) throw error;
    console.log(`Connecting failed, retrying: ${error}`);
  } finally {
    stream?.controller.abort();
  }
  await sleep(1000);
}
for (const task of tasks.values()) task.abort();
```

---

## Upload a File

```typescript
import fs from "fs";

const file = await client.beta.files.upload({
  file: fs.createReadStream("data.csv"),
});

// Use in a session
const session = await client.beta.sessions.create(
  {
    agent: { type: "agent", id: agent.id, version: agent.version },
    environment_id: environment.id,
    async_tools: { type: "enabled" },
    resources: [{ type: "file", file_id: file.id, mount_path: "/data.csv" }],
  },
);
```

---

## List and Download Session Files

List files the agent wrote to `/mnt/session/outputs/` during a session, then download them.

```typescript
import fs from "fs";

const outDir = `session_files/${session.id}`;
fs.mkdirSync(outDir, { recursive: true });

// List files associated with a session
const files = await client.beta.files.list({
  scope_id: session.id,
  betas: ["managed-agents-2026-04-01"],
});
for (const f of files.data) {
  if (!f.downloadable) continue; // the list also holds the files you mounted
  const resp = await client.beta.files.download(f.id);
  const buffer = Buffer.from(await resp.arrayBuffer());
  // f.filename is untrusted, so don't use it as a path
  const outPath = `${outDir}/${f.id}`;
  fs.writeFileSync(outPath, buffer);
  console.log(`Saved ${f.filename} to ${outPath}`);
}
```

> Tip: There's a brief indexing lag (~1-3s) between `session.status_idle` and output files appearing in `files.list`. Retry once or twice if the list is empty.

---

## Session Management

```typescript
// Get session details
const session = await client.beta.sessions.retrieve("sesn_011CZxAbc123Def456");
console.log(session.status, session.usage);

// List sessions
const sessions = await client.beta.sessions.list();

// Delete a session
await client.beta.sessions.delete("sesn_011CZxAbc123Def456");

// Archive a session
await client.beta.sessions.archive("sesn_011CZxAbc123Def456");
```

---

## MCP Server Integration

```typescript
// Agent declares MCP server (no auth here - auth goes in a vault)
const agent = await client.beta.agents.create({
  name: "MCP Agent",
  model: "claude-opus-5-6",
  mcp_servers: [
    { type: "url", name: "my-tools", url: "https://my-mcp-server.example.com/sse" },
  ],
  tools: [
    {
      type: "agent_toolset_20260401",
      default_config: { enabled: true, permission_policy: { type: "auto" } },
      configs: [
        { name: "web_fetch", enabled: false },
        { name: "web_search", enabled: false },
      ],
    },
    { type: "mcp_toolset", mcp_server_name: "my-tools" },
  ],
});

// Session attaches vault(s) containing credentials for those MCP server URLs
const session = await client.beta.sessions.create({
  agent: agent.id,
  environment_id: environment.id,
  async_tools: { type: "enabled" },
  vault_ids: [vault.id],
});
```

See `shared/managed-agents-tools.md` §Vaults for creating vaults and adding credentials.
