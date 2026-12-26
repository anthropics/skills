# Managed Agents - C#

> **Bindings not shown here:** The methods are under `client.Beta` and add their beta header themselves. Types are in the namespace of their resource, such as `Anthropic.Models.Beta.Vaults` for `client.Beta.Vaults`. Look them up in the SDK repo (`shared/live-sources.md`) rather than guess. For installation and `client`, see `csharp/claude-api/README.md`.

> **Agents are persistent - create once, reference by ID.** **Recommended:** define agents and environments as version-controlled files synced with `ant apply` (`shared/anthropic-cli.md`). If you must create them in code, do it in setup and store the IDs.

## Create an Environment and an Agent

This agent has both web tools off. Turn them on only when the job needs the web (`shared/managed-agents-tools.md` -> Agent Toolset). Under the `auto` permission policy a call can pause for your approval, which the loop under Stream Events answers.

```csharp
using Anthropic.Models.Beta.Agents;
using Anthropic.Models.Beta.Environments;

var environment = await client.Beta.Environments.Create(new()
{
    Name = "my-dev-env",
    // Set AllowedHosts, AllowPackageManagers or AllowMcpServers only if the job needs them.
    Config = new BetaCloudConfigParams { Networking = new BetaLimitedNetworkParams() },
});

var toolset = new BetaManagedAgentsAgentToolset20260401Params
{
    DefaultConfig = new() { PermissionPolicy = new BetaManagedAgentsAutoPolicy() },
    Configs =
    [
        new BetaManagedAgentsWebFetchToolConfigParams { Enabled = false },
        new BetaManagedAgentsWebSearchToolConfigParams { Enabled = false },
    ],
};
var agent = await client.Beta.Agents.Create(new()
{
    Name = "Coding Assistant",
    Model = new BetaManagedAgentsModelConfigParams { ID = "claude-opus-5-6" },
    System = "You are a helpful coding assistant.",
    Tools = [toolset],
});
```

A custom tool (`BetaManagedAgentsCustomToolParams`) runs without approval unless you set its own `PermissionPolicy` (`shared/managed-agents-tools.md` -> Custom Tools).

---

## Start a Session

```csharp
using Anthropic.Models.Beta.Sessions;

var session = await client.Beta.Sessions.Create(new()
{
    Agent = agent.ID,
    EnvironmentID = environment.ID,
    AsyncTools = new BetaManagedAgentsSessionAsyncToolsEnabledParams(),
    // In cents, so $25.00. A budget can't be added after the session is created.
    Budget = new() { MaxListCost = new() { Amount = "2500", Currency = "USD" } },
});
// Replace "default" with your workspace ID if the API key is not in the Default workspace.
Console.WriteLine($"Trace: https://platform.claude.com/workspaces/default/agents/sessions/{session.ID}");
```

To mount an uploaded file (`csharp/claude-api/files-api.md`), add `Resources = [new BetaManagedAgentsFileResourceParams { FileID = meta.ID }]`.

---

## Stream Events (SSE)

**Open the stream through `WithRawResponse` before you send.** A stream delivers only later events, and plain `StreamStreaming` doesn't connect until you start reading it.

You write `Approve` and `RunCustomTool`, which take the tool's name and its input as an `IReadOnlyDictionary<string, JsonElement>`. `Approve` asks a person or applies your own rule. When nobody is watching the run, deny; never allow every paused call.

```csharp
using Anthropic.Models.Beta.Sessions.Events;

var events = client.Beta.Sessions.Events;
Task Send(BetaManagedAgentsEventParams e) => events.Send(session.ID, new() { Events = [e] });
Task Confirm(string id, bool allowed) =>
    Send(new BetaManagedAgentsUserToolConfirmationEventParams { ToolUseID = id, Result = allowed ? "allow" : "deny" });
Task Run(BetaManagedAgentsAgentCustomToolUseEvent call)
{
    string text;
    bool failed = false;
    try { text = RunCustomTool(call.Name, call.Input); }
    catch (Exception ex) { (text, failed) = ($"{call.Name} failed: {ex.Message}", true); } // the agent reads this text
    return Send(new BetaManagedAgentsUserCustomToolResultEventParams
    {
        CustomToolUseID = call.ID,
        Content = [new BetaManagedAgentsTextBlock { Text = string.IsNullOrEmpty(text) ? "(no output)" : text }],
        IsError = failed,
    });
}
// Custom tool calls that you allowed. Each runs once the server echoes your confirmation.
Dictionary<string, BetaManagedAgentsAgentCustomToolUseEvent> approved = [];
// Custom tool calls that have a result. The server's result can arrive before the call itself.
HashSet<string> closed = [];

using var stream = await events.WithRawResponse.StreamStreaming(session.ID);
await Send(new BetaManagedAgentsUserMessageEventParams
{
    Content = [new BetaManagedAgentsTextBlock { Text = "Write a script that prints the first 20 primes" }],
});

bool done = false;
await foreach (var e in stream.Enumerate())
{
    string? permission = e.EvaluatedPermission?.Raw();
    switch (e.Value)
    {
        case BetaManagedAgentsAgentMessageEvent message:
            foreach (var text in message.Content.Select(b => b.Value).OfType<BetaManagedAgentsTextBlock>())
                Console.WriteLine(text.Text);
            break;
        case BetaManagedAgentsAgentToolUseEvent call when permission == "ask":
            await Confirm(call.ID, Approve(call.Name, call.Input));
            break;
        case BetaManagedAgentsAgentMcpToolUseEvent call when permission == "ask":
            await Confirm(call.ID, Approve($"{call.McpServerName}/{call.Name}", call.Input));
            break;
        case BetaManagedAgentsAgentCustomToolUseEvent call when !closed.Contains(call.ID):
            if (permission == "allow") await Run(call);
            else if (permission == "ask")
            {
                bool allowed = Approve(call.Name, call.Input);
                if (allowed) approved[call.ID] = call;
                await Confirm(call.ID, allowed);
            }
            else if (permission != "deny") // the server answers a denied call
                throw new InvalidOperationException($"Not running {call.ID}: its permission is '{permission}'");
            break;
        case BetaManagedAgentsUserToolConfirmationEvent echo when echo.ProcessedAt != null: // a queued one can still be dropped
            if (approved.Remove(echo.ToolUseID, out var confirmed) && echo.Result == "allow") await Run(confirmed);
            break;
        case BetaManagedAgentsUserCustomToolResultEvent result:
            approved.Remove(result.CustomToolUseID); // already has a result, so don't run it
            closed.Add(result.CustomToolUseID);
            break;
        // Keep reading: if the session gives up, an idle or terminated event follows.
        case BetaManagedAgentsSessionErrorEvent error:
            Console.Error.WriteLine($"Session error: {error.Error.Type.Raw()}");
            break;
        case BetaManagedAgentsSessionStatusIdleEvent idle:
            Console.WriteLine($"Idle: {idle.StopReason.Type.Raw()} {idle.StopDetails}"); // StopDetails can show a refusal
            done = idle.StopReason.Value is not BetaManagedAgentsSessionRequiresAction;
            break;
        case BetaManagedAgentsSessionStatusTerminatedEvent:
            done = true;
            break;
    }
    if (done) break;
}
if (!done) throw new IOException("The stream ended before the turn did; reconnect.");
```

This loop answers one call at a time. Move slow tools and approvals into their own tasks so that it keeps reading, and follow the client rules in `shared/managed-agents-async-tools.md`.

### Reconnecting

The stream can end or throw before the turn is over (`TaskCanceledException` if it stalls). Don't send the message again. As in Pattern 1 of `shared/managed-agents-client-patterns.md`:

1. Open a new stream, as above.
2. Read `(await client.Beta.Sessions.Retrieve(session.ID)).Status`, then the history with `(await events.List(session.ID)).Paginate()`. Its items have the same `.Value` types.
3. Stop if the session is `terminated`, or if its newest status event is an idle other than `requires_action` with no `user.message` or `user.define_outcome` after it. The stream would send nothing to end the loop.
4. Otherwise answer the calls that the whole history shows still waiting. In this step ignore events with no `ProcessedAt`, and don't count them as handled. Then read the stream, skipping event IDs you have handled.

**Never start a call twice.** One whose result failed to send also looks like it's waiting. Before adding reconnects, make `Run` store each call's ID before it starts and its output before it sends, in storage that outlives the client. For a stored call, resend the output, or send an error result saying that the outcome is unknown.

---

## Download Session Files

```csharp
var outDir = Directory.CreateDirectory(Path.Combine("session_files", session.ID));
var files = await client.Beta.Files.List(new() { ScopeID = session.ID, Betas = ["managed-agents-2026-04-01"] });
await foreach (var file in files.Paginate())
{
    if (file.Downloadable != true) continue;
    using var download = await client.Files.Download(file.ID);
    // The agent or the uploader chose file.Filename, so save by ID.
    await using var target = File.Create(Path.Combine(outDir.FullName, file.ID));
    await (await download.ReadAsStream()).CopyToAsync(target);
    Console.WriteLine($"{file.ID} {file.Filename}");
}
```

This saves what the agent wrote to `/mnt/session/outputs/`, and `ScopeID` needs the `Betas` value. Files can take a few seconds to be listed after the session goes idle, so retry if one is missing.
