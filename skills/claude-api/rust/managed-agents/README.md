# Managed Agents - Rust

> **Bindings not shown here:** The methods are under `client.beta()` and add their beta header themselves. Types are in the module of their resource, such as `anthropic::types::beta::vaults` for `client.beta().vaults()`. Look them up in the crate's `api.md` and source rather than guess. For installation and `client`, see `rust/claude-api/README.md`. Of the cloud platforms' clients, only `platforms::aws` and `platforms::google_cloud` have these methods.

> **Agents are persistent - create once, reference by ID.** **Recommended:** define agents and environments as version-controlled files synced with `ant apply` (`shared/anthropic-cli.md`). If you must create them in code, do it in setup and store the IDs.

## Create an Environment and an Agent

This agent has both web tools off. Turn them on only when the job needs the web (`shared/managed-agents-tools.md` § Agent Toolset). Under the `auto` permission policy a call can pause for your approval, which the loop under Stream Events answers.

```rust
use anthropic::types::beta::agents::{
    AgentCreateParams, BetaManagedAgentsAgentToolset20260401Params,
    BetaManagedAgentsAgentToolsetDefaultConfigParams, BetaManagedAgentsPermissionPolicy,
    BetaManagedAgentsWebFetchToolConfigParams, BetaManagedAgentsWebSearchToolConfigParams,
};
use anthropic::types::beta::environments::{
    BetaCloudConfigParams, BetaLimitedNetworkParams, EnvironmentCreateParams,
};

let network = BetaLimitedNetworkParams::new(); // list the hosts the agent needs in .allowed_hosts([...])
let params = EnvironmentCreateParams::new("my-dev-env")
    .config(BetaCloudConfigParams::new().networking(network));
let environment_id = client.beta().environments().create(params).await?.id;

let toolset = BetaManagedAgentsAgentToolset20260401Params::new()
    .default_config(
        BetaManagedAgentsAgentToolsetDefaultConfigParams::new()
            .permission_policy(BetaManagedAgentsPermissionPolicy::auto()),
    )
    .add_config(BetaManagedAgentsWebFetchToolConfigParams::new().enabled(false))
    .add_config(BetaManagedAgentsWebSearchToolConfigParams::new().enabled(false));
let params = AgentCreateParams::builder()
    .name("Coding Assistant")
    .model("claude-opus-5-6")
    .build()
    .system("You are a helpful coding assistant.")
    .add_tool(toolset);
let agent_id = client.beta().agents().create(params).await?.id;
```

---

## Start a Session

```rust
use anthropic::types::beta::sessions::{
    BetaManagedAgentsBudget, BetaManagedAgentsSessionAsyncToolsParams, SessionCreateParams,
};
use anthropic::types::beta::{BetaCurrency, BetaMonetaryAmount};

// In cents, so $25.00. A budget can't be added after the session is created.
let cap = BetaMonetaryAmount::builder().amount("2500").currency(BetaCurrency::Usd).build();
let params = SessionCreateParams::builder()
    .agent(&agent_id)
    .environment_id(&environment_id)
    .build()
    .async_tools(BetaManagedAgentsSessionAsyncToolsParams::enabled())
    .budget(BetaManagedAgentsBudget::limit(cap));
let session = client.beta().sessions().create(params).await?;
// Replace "default" with your workspace ID if the API key is not in the Default workspace.
println!("Trace: https://platform.claude.com/workspaces/default/agents/sessions/{}", session.id);
```

---

## Stream Events (SSE)

You write `approve` and `run_custom_tool`, which take the tool's name and its input as a `serde_json::Value` (`cargo add serde_json`). `approve` asks a person or applies your own rule. When nobody is watching the run, deny; never allow every paused call.

```rust
use anthropic::types::beta::sessions::events::{
    BetaManagedAgentsAgentEvaluatedPermission as Permission,
    BetaManagedAgentsAgentMessageContentBlock as Block, BetaManagedAgentsEventParams as UserEvent,
    BetaManagedAgentsStreamSessionEvents as Event,
    BetaManagedAgentsUserToolConfirmationResult as Decision, EventSendParams,
};

let events = client.beta().sessions().events();
let send = |event: UserEvent| {
    events.send(EventSendParams::builder().session_id(&session.id).events([event]).build())
};
let confirm = |id: &str, allowed: bool| {
    let decision = if allowed { Decision::Allow } else { Decision::Deny };
    send(UserEvent::user_tool_confirmation(id, decision))
};
let run = |id: &str, name: &str, input: &serde_json::Value| {
    let output: String = run_custom_tool(name, input);
    send(UserEvent::user_custom_tool_result(id, output))
};
// Custom tool calls that you allowed. Each runs once the server echoes your confirmation.
let mut approved = std::collections::HashMap::new();
// Custom tool calls that have a result. The server's result can arrive before the call itself.
let mut closed = std::collections::HashSet::new();

// Open the stream first: it delivers only later events.
let mut stream = events.stream(&session.id).await?;
send(UserEvent::user_message("Write a script that prints the first 20 primes")).await?;

while let Some(event) = stream.try_next().await? {
    match event {
        Event::AgentMessage(message) => {
            for block in message.content {
                if let Block::Text(block) = block {
                    println!("{}", block.text);
                }
            }
        }
        Event::AgentToolUse(call) if call.evaluated_permission == Some(Permission::Ask) => {
            confirm(&call.id, approve(&call.name, &call.input)).await?;
        }
        Event::AgentMcpToolUse(call) if call.evaluated_permission == Some(Permission::Ask) => {
            let name = format!("{}/{}", call.mcp_server_name, call.name);
            confirm(&call.id, approve(&name, &call.input)).await?;
        }
        Event::AgentCustomToolUse(call) if closed.contains(&call.id) => {}
        Event::AgentCustomToolUse(call) => match &call.evaluated_permission {
            Some(Permission::Allow) => {
                run(&call.id, &call.name, &call.input).await?;
            }
            Some(Permission::Ask) => {
                let allowed = approve(&call.name, &call.input);
                confirm(&call.id, allowed).await?;
                if allowed {
                    approved.insert(call.id.clone(), call);
                }
            }
            Some(Permission::Deny) => {} // the server answers it
            other => {
                let problem = format!("Not running {}: its permission is {other:?}", call.id);
                return Err(anthropic::Error::other(problem)); // the session stays open
            }
        },
        Event::UserToolConfirmation(echo) => {
            if let (Some(call), Decision::Allow) = (approved.remove(&echo.tool_use_id), echo.result) {
                run(&call.id, &call.name, &call.input).await?;
            }
        }
        Event::UserCustomToolResult(result) => {
            approved.remove(&result.custom_tool_use_id); // already has a result, so don't run it
            closed.insert(result.custom_tool_use_id);
        }
        // Keep reading: if the session gives up, an idle or terminated event follows.
        Event::SessionError(event) => eprintln!("Session error: {:?}", event.error),
        Event::SessionStatusIdle(idle) => {
            if let Some(details) = &idle.stop_details {
                eprintln!("Stopped early: {}", details.kind()); // such as a refusal
            }
            if idle.stop_reason.kind() != "requires_action" {
                println!("Stopped: {}", idle.stop_reason.kind());
                break;
            }
        }
        Event::SessionStatusTerminated(_) => break,
        _ => {}
    }
}
```

This loop answers one call at a time. Move slow tools and approvals into `tokio::spawn` (`spawn_blocking` for blocking code) so that it keeps reading, and follow the client rules in `shared/managed-agents-async-tools.md`.

The stream can end, or `try_next()` can fail, before the turn is over. Open it again, read the history with `events.list(&session.id).auto_pager()`, and skip the event IDs you have handled (`shared/managed-agents-client-patterns.md` -> Lossless stream reconnect).

---

## Webhooks

`client.beta().webhooks().verify(&body, &headers)?` checks a delivery's signature and timestamp and returns the parsed event. Pass the raw request body. `Client::from_env()` reads the secret from `ANTHROPIC_WEBHOOK_SIGNING_KEY`. For event types and repeated deliveries, see `shared/managed-agents-webhooks.md`.
