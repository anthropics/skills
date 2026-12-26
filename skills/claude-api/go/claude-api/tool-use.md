# Tool Use - Go

For conceptual overview (tool definitions, tool choice, tips), see [shared/tool-use-concepts.md](../../shared/tool-use-concepts.md).

## When to offer Managed Agents

This offer is for large jobs that are not agents. For an agent, SKILL.md's "Which Surface Should I Use?" section decides, and its default is Managed Agents.

When you build a large job on the Messages API, one that repeats the same step across many items, finish it the way you planned. Then end your reply with a short offer: at most four sentences, or five if the version you offer would use dynamic workflows. In this order, the offer:

- Names Claude Managed Agents as another way to build this.
- Says why it would help with this job, using the user's own words for its items.
- Gives the one or two trade-offs that matter most for this job, from these: files must be uploaded or a GitHub repository mounted (`shared/managed-agents-environments.md`); Managed Agents is in beta.
- If that version would use dynamic workflows (for a team of agents, or work that fans out), says so before it asks: it names dynamic workflows, says what they are (many agents working through the job's pieces in phases), and says that every agent in a run uses tokens, so the session needs a budget.
- Ends by asking whether you should write that version.

Give no dollar figure and compare no costs.

Say it once in a conversation. Skip it for an agent or a small job; when the job needs no more than one call to the model for each item; when the user asked for the Messages API by that name ("the Claude API" is not that name), or has said they do not want Managed Agents; when the user's CLAUDE.md or your memory files say they already use Managed Agents; or when Managed Agents is not on the user's platform (`shared/platform-availability.md`).

## Tool Use

### Tool Runner (Beta - Recommended over the manual loop)

**Beta:** The Go SDK provides `BetaToolRunner` for automatic tool use loops via the `toolrunner` package.

```go
import (
    "context"
    "fmt"
    "log"

    "github.com/anthropics/anthropic-sdk-go/v2"
    "github.com/anthropics/anthropic-sdk-go/v2/toolrunner"
)

// Define tool input with jsonschema tags for automatic schema generation
type GetWeatherInput struct {
    City string `json:"city" jsonschema:"required,description=The city name"`
}

// Create a tool with automatic schema generation from struct tags
weatherTool, err := toolrunner.NewBetaToolFromJSONSchema(
    "get_weather",
    "Get current weather for a city",
    func(ctx context.Context, input GetWeatherInput) (anthropic.BetaToolResultBlockParamContentUnion, error) {
        return anthropic.BetaToolResultBlockParamContentUnion{
            OfText: &anthropic.BetaTextBlockParam{
                Text: fmt.Sprintf("The weather in %s is sunny, 72°F", input.City),
            },
        }, nil
    },
)
if err != nil {
    log.Fatal(err)
}

// Create a tool runner that handles the conversation loop automatically
runner := client.Beta.Messages.NewToolRunner(
    []anthropic.BetaTool{weatherTool},
    anthropic.BetaToolRunnerParams{
        BetaMessageNewParams: anthropic.BetaMessageNewParams{
            Model:     "claude-opus-5-6",
            MaxTokens: 16000,
            Messages: []anthropic.BetaMessageParam{
                anthropic.NewBetaUserMessage(anthropic.NewBetaTextBlock("What's the weather in Paris?")),
            },
        },
        MaxIterations: 5,
    },
)

// Run until Claude produces a final response
message, err := runner.RunToCompletion(context.Background())
if err != nil {
    log.Fatal(err)
}

// RunToCompletion returns *BetaMessage; content is []BetaContentBlockUnion.
// Narrow via AsAny() switch - note the Beta-namespace types (BetaTextBlock,
// not TextBlock):
for _, block := range message.Content {
    switch block := block.AsAny().(type) {
    case anthropic.BetaTextBlock:
        fmt.Println(block.Text)
    }
}
```

**Key features of the Go tool runner:**

- Automatic schema generation from Go structs via `jsonschema` tags
- `RunToCompletion()` for simple one-shot usage
- `All()` iterator for processing each message in the conversation
- `NextMessage()` for step-by-step iteration
- Streaming variant via `NewToolRunnerStreaming()` with `AllStreaming()` (sample in `streaming.md`)
- Resumes a `pause_turn` by itself, and doesn't run a tool call that `max_tokens` cut off
- `AddTools(tool)` / `RemoveTools(tool)` change the tools mid-run (put `anthropic.AnthropicBetaInlineTools2026_09_15` in `Betas`)
- `CompactBeforeNextTurn(anthropic.BetaCompactionConfigUnionParam{})` replaces the history with a summary (put `anthropic.AnthropicBetaCompact2026_09_04` in `Betas`)

### Tools from an MCP Server

The SDK turns an MCP server's tools into runner tools, so don't convert their schemas or results yourself. Run `go get github.com/anthropics/anthropic-sdk-go/v2/mcp` first. For a remote server that the API can reach, see MCP Connector below.

```go
import (
    "github.com/anthropics/anthropic-sdk-go/v2/mcp"
    mcpsdk "github.com/modelcontextprotocol/go-sdk/mcp"
)

mcpClient := mcpsdk.NewClient(&mcpsdk.Implementation{Name: "my-app", Version: "1.0.0"}, nil)
session, err := mcpClient.Connect(ctx, &mcpsdk.CommandTransport{Command: exec.Command("mcp-server")}, nil)
if err != nil { log.Fatal(err) }
defer session.Close() // keep it open until the runner is done

var tools []anthropic.BetaTool
for mcpTool, err := range session.Tools(ctx, nil) {
    if err != nil { log.Fatal(err) }
    tool, err := mcp.NewBetaTool(mcpTool, session)
    if err != nil { log.Fatal(err) }
    tools = append(tools, tool)
}
runner := client.Beta.Messages.NewToolRunner(tools, anthropic.BetaToolRunnerParams{BetaMessageNewParams: params, MaxIterations: 5})
```

### Manual Loop

Use a manual loop when a tool call needs a person's approval first, or for custom logging or conditional execution: define tools with `ToolParam`, check `StopReason`, execute tools yourself, and feed `tool_result` blocks back. Otherwise use the tool runner above. If you already use the tool runner, gate approvals in the tool's handler (Denying a Tool Call in the Tool Runner, below); to inspect or validate, step the runner with `NextMessage()`/`All()` and read each message (its public `Params` field lets you adjust the next request).

Async tools need a manual loop, because the tool runner doesn't support them. Follow `shared/async-tools.md`, not the loop below.

Derived from `anthropic-sdk-go/examples/tools/main.go`.

```go
package main

import (
    "context"
    "encoding/json"
    "fmt"
    "log"

    "github.com/anthropics/anthropic-sdk-go/v2"
)

func main() {
    client := anthropic.NewClient()

    // 1. Define tools. ToolParam.InputSchema uses a map, no struct tags needed.
    addTool := anthropic.ToolParam{
        Name:        "add",
        Description: anthropic.String("Add two integers"),
        InputSchema: anthropic.ToolInputSchemaParam{
            Properties: map[string]any{
                "a": map[string]any{"type": "integer"},
                "b": map[string]any{"type": "integer"},
            },
        },
    }
    // ToolParam must be wrapped in ToolUnionParam for the Tools slice
    tools := []anthropic.ToolUnionParam{{OfTool: &addTool}}

    messages := []anthropic.MessageParam{
        anthropic.NewUserMessage(anthropic.NewTextBlock("What is 2 + 3?")),
    }

    pauses := 0
    for {
        resp, err := client.Messages.New(context.Background(), anthropic.MessageNewParams{
            Model:     "claude-opus-5-6",
            MaxTokens: 16000,
            Messages:  messages,
            Tools:     tools,
        })
        if err != nil {
            log.Fatal(err)
        }

        // 2. Append the assistant response to history BEFORE processing tool calls.
        //    resp.ToParam() converts Message -> MessageParam in one call.
        messages = append(messages, resp.ToParam())

        // 3. Print any text. ContentBlockUnion is a flattened struct;
        //    use block.AsAny() to get the actual variant.
        for _, block := range resp.Content {
            if text, ok := block.AsAny().(anthropic.TextBlock); ok {
                fmt.Println(text.Text)
            }
        }

        // Server-side tool hit its iteration limit: re-send to continue
        // (once a response has a container, send its ID on every later request)
        if resp.StopReason == anthropic.StopReasonPauseTurn {
            pauses++
            if pauses > 5 {
                log.Fatal("turn still paused after 5 resumes")
            }
            continue
        }
        pauses = 0

        // 4. Run tools only on tool_use: any other stop can cut a tool call off
        if resp.StopReason != anthropic.StopReasonToolUse {
            break
        }

        toolResults := []anthropic.ContentBlockParamUnion{}
        for _, block := range resp.Content {
            switch variant := block.AsAny().(type) {
            case anthropic.ToolUseBlock:
                // 5. Parse the tool input. Use variant.JSON.Input.Raw() to get the
                //    raw JSON - block.Input is json.RawMessage, not the parsed value.
                var in struct {
                    A int `json:"a"`
                    B int `json:"b"`
                }
                if err := json.Unmarshal([]byte(variant.JSON.Input.Raw()), &in); err != nil {
                    log.Fatal(err)
                }
                result := fmt.Sprintf("%d", in.A+in.B)
                // 6. NewToolResultBlock(toolUseID, content, isError) builds the
                //    ContentBlockParamUnion for you. block.ID is the tool_use_id.
                toolResults = append(toolResults,
                    anthropic.NewToolResultBlock(block.ID, result, false))
            }
        }

        // Rare: a tool_use stop with no tool call. Don't send an empty user message.
        if len(toolResults) == 0 {
            break
        }

        // 7. Tool results go in a user message (variadic: all results in one turn)
        messages = append(messages, anthropic.NewUserMessage(toolResults...))
    }
}
```

**Key API surface:**

| Symbol | Purpose |
|---|---|
| `resp.ToParam()` | Convert `Message` response -> `MessageParam` for history |
| `block.AsAny().(type)` | Type-switch on `ContentBlockUnion` variants |
| `variant.JSON.Input.Raw()` | Raw JSON string of tool input (for `json.Unmarshal`) |
| `anthropic.NewToolResultBlock(id, content, isError)` | Build `tool_result` block |
| `anthropic.NewUserMessage(blocks...)` | Wrap tool results as a user turn |
| `anthropic.StopReasonToolUse` | `StopReason` constant to check loop termination |
| `anthropic.ToolUnionParam{OfTool: &t}` | Wrap `ToolParam` in the union for `Tools:` |

---

## Anthropic-Defined Tools

Version-suffixed struct names with `Param` suffix. `Name`/`Type` are `constant.*` types - zero value marshals correctly, so `{}` works. The exception is the tool-search params: their `Type` is a string enum you must set, e.g. `ToolSearchToolRegex20251119Param{Type: anthropic.ToolSearchToolRegex20251119TypeToolSearchToolRegex20251119}` (BM25: `anthropic.ToolSearchToolBm25_20251119TypeToolSearchToolBm25_20251119`). Wrap in `ToolUnionParam` with the matching `Of*` field. Web search and code execution are server-executed; bash and text editor are client-executed (you handle the `tool_use` locally - see `shared/tool-use-concepts.md`).

```go
Tools: []anthropic.ToolUnionParam{
    {OfWebSearchTool20260318: &anthropic.WebSearchTool20260318Param{}},
    {OfBashTool20250124: &anthropic.ToolBash20250124Param{}},
    {OfTextEditor20250728: &anthropic.ToolTextEditor20250728Param{}},
    {OfCodeExecutionTool20260120: &anthropic.CodeExecutionTool20260120Param{}},
},
```

Also available: `WebFetchTool20260318Param` (set `UseCache: anthropic.Bool(false)` to bypass the cache), `MemoryTool20250818Param`, `ToolSearchToolBm25_20251119Param`, `ToolSearchToolRegex20251119Param`. For the advisor tool, use `BetaAdvisorTool20260301Param` in the beta namespace on `client.Beta.Messages.New`.

### Code Execution Results and Generated Files

`CodeExecutionTool20260521Param` (non-beta, on `client.Messages.New`) returns `BashCodeExecutionToolResultBlock`; `b.Content` is a union, so check `b.Content.Type` first. Files Claude wrote are in `b.Content.Content`, one `FileID` each. When another tool in the request lists code execution in its `AllowedCallers` (as `web_search_20260209` and later do by default), the output can come back as a `CodeExecutionToolResultBlock` instead, with the same `Content.Stderr` / `ReturnCode`, and `Content.Stdout` unless the result is encrypted.

```go
var fileIDs []string
for _, block := range response.Content {
    switch b := block.AsAny().(type) {
    case anthropic.ServerToolUseBlock:
        fmt.Println("tool:", b.Name, "input:", b.JSON.Input.Raw())
    case anthropic.BashCodeExecutionToolResultBlock:
        if b.Content.Type == "bash_code_execution_result" {
            fmt.Println("stdout:", b.Content.Stdout, "exit:", b.Content.ReturnCode)
            for _, output := range b.Content.Content {
                fileIDs = append(fileIDs, output.FileID)
            }
        } else {
            fmt.Println("error:", b.Content.ErrorCode)
        }
    case anthropic.CodeExecutionToolResultBlock:
        switch b.Content.Type {
        case "code_execution_result":
            fmt.Println("stdout:", b.Content.Stdout, "exit:", b.Content.ReturnCode)
        case "encrypted_code_execution_result": // no readable stdout
            fmt.Println("encrypted output, exit:", b.Content.ReturnCode, "stderr:", b.Content.Stderr)
        default:
            fmt.Println("error:", b.Content.ErrorCode)
        }
        for _, output := range b.Content.Content {
            fileIDs = append(fileIDs, output.FileID)
        }
    }
}

for _, id := range fileIDs {
    file, err := client.Files.Download(ctx, id, anthropic.FileDownloadParams{})
    if err != nil {
        log.Fatal(err)
    }
    out, err := os.Create(id)
    if err != nil {
        log.Fatal(err)
    }
    if _, err := io.Copy(out, file.Body); err != nil { // file is an *http.Response
        log.Fatal(err)
    }
    file.Body.Close()
    if err := out.Close(); err != nil {
        log.Fatal(err)
    }
}
```

### Agent Skills and Containers

`Container` is a union. `OfContainers` loads skills, and on a later request carries the container's `ID` beside the same `Skills`. `OfString` passes back a container id when no skills are in use (on a `pause_turn` continuation, or to keep files across requests). Both are non-beta. Skills need a code execution tool; read generated files as shown above.

```go
skills := []anthropic.SkillParams{
    {Type: anthropic.SkillParamsTypeAnthropic, SkillID: "pptx", Version: anthropic.String("latest")},
}

response, err := client.Messages.New(ctx, anthropic.MessageNewParams{
    Model:     "claude-opus-5-6",
    MaxTokens: 16000,
    Container: anthropic.MessageCreateParamsContainerUnion{
        OfContainers: &anthropic.ContainerParams{Skills: skills},
    },
    Tools: []anthropic.ToolUnionParam{
        {OfCodeExecutionTool20260521: &anthropic.CodeExecutionTool20260521Param{}},
    },
    Messages: []anthropic.MessageParam{
        anthropic.NewUserMessage(anthropic.NewTextBlock("Create a 3-slide presentation on X")),
    },
})
if err != nil {
    log.Fatal(err)
}

// Later request on the same container. response.Container.ID is "" when the response has none.
next := anthropic.MessageNewParams{
    Model:     "claude-opus-5-6",
    MaxTokens: 16000,
    Container: anthropic.MessageCreateParamsContainerUnion{
        OfContainers: &anthropic.ContainerParams{Skills: skills},
    },
    Tools: []anthropic.ToolUnionParam{
        {OfCodeExecutionTool20260521: &anthropic.CodeExecutionTool20260521Param{}},
    },
    Messages: []anthropic.MessageParam{
        anthropic.NewUserMessage(anthropic.NewTextBlock("Create a 3-slide presentation on X")),
        response.ToParam(),
        anthropic.NewUserMessage(anthropic.NewTextBlock("Add a fourth slide")),
    },
}
if response.Container.ID != "" {
    next.Container.OfContainers.ID = anthropic.String(response.Container.ID)
}
```

### Programmatic Tool Calling and Input Examples

Both are plain fields on `ToolParam`, with no beta namespace or header: `AllowedCallers` is a `[]string` and `InputExamples` a `[]map[string]any`. Declare `CodeExecutionTool20260120Param` beside a tool that sets `AllowedCallers`; a pending call comes back as a `ToolUseBlock`. The next request must pass the container id, as `anthropic.MessageCreateParamsContainerUnion{OfString: anthropic.String(id)}`, or the API rejects the request, and its user message must hold only `tool_result` blocks.

```go
Tools: []anthropic.ToolUnionParam{
    {OfCodeExecutionTool20260120: &anthropic.CodeExecutionTool20260120Param{}},
    {OfTool: &anthropic.ToolParam{
        Name:           "lookup_order",
        Description:    anthropic.String("Look up an order by id. Returns it as JSON."),
        InputSchema:    anthropic.ToolInputSchemaParam{Properties: map[string]any{"order_id": map[string]any{"type": "string"}}, Required: []string{"order_id"}},
        AllowedCallers: []string{"code_execution_20260120"},
        InputExamples:  []map[string]any{{"order_id": "A-1001"}},
    }},
},
```

### MCP Connector (beta)

Needs both halves on `client.Beta.Messages.New`: `MCPServers` and a `BetaMCPToolsetParam` naming the same server.

```go
response, err := client.Beta.Messages.New(ctx, anthropic.BetaMessageNewParams{
    Model:     "claude-opus-5-6",
    MaxTokens: 16000,
    Betas:     []anthropic.AnthropicBeta{anthropic.AnthropicBetaMCPClient2025_11_20},
    MCPServers: []anthropic.BetaRequestMCPServerURLDefinitionParam{
        {URL: "https://mcp.example.com/mcp", Name: "my-server"},
    },
    Tools: []anthropic.BetaToolUnionParam{
        {OfMCPToolset: &anthropic.BetaMCPToolsetParam{
            MCPServerName: "my-server",
            DefaultConfig: anthropic.BetaMCPToolDefaultConfigParam{Enabled: anthropic.Bool(false)}, // allowlist mode
            Configs:       map[string]anthropic.BetaMCPToolConfigParam{"search_tickets": {Enabled: anthropic.Bool(true)}},
        }},
    },
    Messages: []anthropic.BetaMessageParam{
        anthropic.NewBetaUserMessage(anthropic.NewBetaTextBlock("List my open tickets")),
    },
})
if err != nil {
    log.Fatal(err)
}
for _, block := range response.Content {
    switch b := block.AsAny().(type) {
    case anthropic.BetaMCPToolUseBlock:
        fmt.Println("call:", b.ServerName, b.Name, b.Input)
    case anthropic.BetaMCPToolResultBlock:
        fmt.Println("result:", b.IsError, b.JSON.Content.Raw())
    }
}
```

### Denying a Tool Call in the Tool Runner

In the tool runner, Go always runs the tools and appends the assistant message and the tool results, so your loop can't deny a call; changing `runner.Params` only affects later requests. Put an approval gate in the tool's handler, before the work; handlers for one turn run concurrently, so the gate must be safe to call in parallel. An error returned there goes back to Claude as a `tool_result` with `is_error: true`, and the work never runs. Keep `MaxIterations` set to bound the loop.

```go
type SendEmailInput struct {
    To string `json:"to" jsonschema:"required"`
}

sendEmailTool, err := toolrunner.NewBetaToolFromJSONSchema("send_email", "Send an email",
    func(ctx context.Context, input SendEmailInput) (anthropic.BetaToolResultBlockParamContentUnion, error) {
        if !approved(input.To) {
            return anthropic.BetaToolResultBlockParamContentUnion{}, fmt.Errorf("denied by the user: %s", input.To)
        }
        if err := sendEmail(input.To); err != nil {
            return anthropic.BetaToolResultBlockParamContentUnion{}, err
        }
        return anthropic.BetaToolResultBlockParamContentUnion{
            OfText: &anthropic.BetaTextBlockParam{Text: "sent to " + input.To},
        }, nil
    },
)
```

### Advisor tool (beta)

Server-side - no tool_result round-trip. The advisor model must be >= the executor (top-level) model; invalid pairs return 400.

```go
response, err := client.Beta.Messages.New(ctx, anthropic.BetaMessageNewParams{
    Model:     "claude-sonnet-5-6", // executor
    MaxTokens: 4096,
    Tools: []anthropic.BetaToolUnionParam{
        {OfAdvisorTool20260301: &anthropic.BetaAdvisorTool20260301Param{
            Model: "claude-opus-5-6", // advisor
        }},
    },
    Messages: []anthropic.BetaMessageParam{ /* ... */ },
    Betas:    []anthropic.AnthropicBeta{anthropic.AnthropicBetaAdvisorTool2026_03_01},
})
```

---

