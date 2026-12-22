# Tool Use - TypeScript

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

## Tool Runner (Recommended over the manual loop)

**Beta:** The tool runner is in beta in the TypeScript SDK.

Use `betaZodTool` with Zod schemas to define tools with a `run` function, then pass them to `client.beta.messages.toolRunner()`:

```typescript
import Anthropic from "@anthropic-ai/sdk";
import { betaZodTool } from "@anthropic-ai/sdk/helpers/beta/zod";
import { z } from "zod";

const client = new Anthropic();

const getWeather = betaZodTool({
  name: "get_weather",
  description: "Get current weather for a location",
  inputSchema: z.object({
    location: z.string().describe("City and state, e.g., San Francisco, CA"),
    unit: z.enum(["celsius", "fahrenheit"]).optional(),
  }),
  run: async (input) => {
    // Your implementation here
    return `72°F and sunny in ${input.location}`;
  },
});

// The tool runner handles the agentic loop and returns the final message
const finalMessage = await client.beta.messages.toolRunner({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  tools: [getWeather],
  messages: [{ role: "user", content: "What's the weather in Paris?" }],
});

console.log(finalMessage.content);
```

Zod is optional - `betaTool()` from `@anthropic-ai/sdk/helpers/beta/json-schema` accepts a raw JSON Schema `inputSchema` plus a `run` function if you don't want a Zod dependency. If the project uses another Standard Schema library, pass its schema to `betaStandardSchemaTool()` from `@anthropic-ai/sdk/helpers/beta/standard-schema` (wrap a Valibot schema in `toStandardJsonSchema()` from `@valibot/to-json-schema`).

**Key benefits of the tool runner:**

- No manual loop - the SDK handles calling tools and feeding results back
- Type-safe tool inputs via Zod schemas (or raw JSON Schema via `betaTool()`)
- Tool schemas are generated automatically from Zod definitions
- Iteration stops automatically when Claude has no more tool calls
- If `run` throws, the runner sends Claude the error's message as an `is_error` result

### MCP tools with the tool runner

`mcpTools()` converts an MCP server's tools and their results, so don't write that bridge by hand. The same module converts prompts (`mcpMessages`) and resources (`mcpResourceToContent`).

```typescript
import { mcpTools, type MCPClientLike } from "@anthropic-ai/sdk/helpers/beta/mcp";

// mcpClient is a connected Client from @modelcontextprotocol/sdk
const { tools } = await mcpClient.listTools(); // follow nextCursor if the server pages
const finalMessage = await client.beta.messages.toolRunner({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  tools: mcpTools(tools, mcpClient as MCPClientLike), // the cast is needed to compile
  messages: [{ role: "user", content: "Use the available tools" }],
});
```

### Server tools with the tool runner

The runner's `tools` array accepts raw server-tool definitions (`web_search_20260318`, `web_fetch_20260318`, code execution) alongside runnable tools - pass the literal tool object; server tools run on Anthropic's servers, so there is no `run` function.

**`pause_turn`:** a long-running server-tool turn can stop with `stop_reason: "pause_turn"`. From `@anthropic-ai/sdk` 0.121.0 the runner sends a paused turn back by itself so the server continues it. Earlier releases end the loop on a paused turn and return it as the final message, with no error; upgrade, or use the manual loop below, which handles `pause_turn` explicitly.

```typescript
const params = {
  model: "claude-opus-5-6",
  max_tokens: 16000,
  tools: [getWeather, { type: "web_search_20260318", name: "web_search", max_uses: 5 }],
  messages: [{ role: "user", content: "Compare this week's forecasts for Paris across two sources" }],
} satisfies Anthropic.Beta.Messages.BetaToolRunnerParams;

const runner = client.beta.messages.toolRunner(params);
const finalMessage = await runner.runUntilDone(); // resumes paused turns itself (0.121.0 and later)
```

Each resume counts toward `max_iterations`, so a capped run can still end paused - check `finalMessage.stop_reason` before trusting the result.

### Denying a tool call in the runner

For human approval, use the manual loop below. If you use the runner, it yields each assistant message before it runs that message's tools. To deny a call, push the assistant turn and a `tool_result` for every tool call in it: the runner sends those and never calls `run`. Pass `max_iterations` so a model that keeps retrying can't loop forever.

```typescript
const runner = client.beta.messages.toolRunner({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  max_iterations: 10,
  tools: [sendEmail],
  messages: [{ role: "user", content: "Email the report to the team" }],
});

for await (const message of runner) {
  const calls = message.content.filter(
    (b): b is Anthropic.Beta.Messages.BetaToolUseBlock => b.type === "tool_use",
  );
  if (calls.length === 0 || (await userApproved(calls))) continue; // the runner runs the tools, or the loop ends
  runner.pushMessages(
    { role: "assistant", content: message.content },
    {
      role: "user",
      content: calls.map((b) => ({
        type: "tool_result" as const,
        tool_use_id: b.id,
        content: "user declined",
        is_error: true,
      })),
    },
  );
}
```

---

## Manual Agentic Loop

For human-in-the-loop approval, custom logging or conditional execution, use the manual loop. If you stay on the runner, put the approval check inside the tool's `run()` function (return a "user declined" result), or deny the call with `pushMessages()` (see Denying a tool call in the runner). For everything else, prefer the tool runner, and drop to a manual loop only when you need control the runner does not expose (e.g., a custom transport, request shapes the SDK cannot build, or avoiding a beta dependency - the runner is beta, and it supports per-token streaming via `stream: true`).

Async tools need a manual loop, because the tool runner doesn't support them. Follow `shared/async-tools.md`, not the loops below.

If you do need a manual loop:

```typescript
import Anthropic from "@anthropic-ai/sdk";

const client = new Anthropic();
const tools: Anthropic.Tool[] = [...]; // Your tool definitions
let messages: Anthropic.MessageParam[] = [{ role: "user", content: userInput }];

while (true) {
  const response = await client.messages.create({
    model: "claude-opus-5-6",
    max_tokens: 16000,
    tools: tools,
    messages: messages,
  });

  if (response.stop_reason === "end_turn") break;

  // Server-side tool hit iteration limit; append assistant turn and re-send to continue
  // (once a response has a `container`, send its ID on every later request)
  if (response.stop_reason === "pause_turn") {
    messages.push({ role: "assistant", content: response.content });
    continue;
  }

  // Any other stop (max_tokens, refusal, schema_enforcement_failed) can leave calls that must not run
  if (response.stop_reason !== "tool_use") throw new Error(`stopped early: ${response.stop_reason}`);

  const toolUseBlocks = response.content.filter(
    (b): b is Anthropic.ToolUseBlock => b.type === "tool_use",
  );

  messages.push({ role: "assistant", content: response.content });

  const toolResults: Anthropic.ToolResultBlockParam[] = [];
  for (const tool of toolUseBlocks) {
    const result = await executeTool(tool.name, tool.input);
    toolResults.push({
      type: "tool_result",
      tool_use_id: tool.id,
      content: result,
    });
  }

  messages.push({ role: "user", content: toolResults });
}
```

### Streaming Manual Loop

Use `client.messages.stream()` + `finalMessage()` instead of `.create()` when you need streaming within a manual loop. Text deltas are streamed on each iteration; `finalMessage()` collects the complete `Message` so you can inspect `stop_reason` and extract tool-use blocks. Set `eager_input_streaming: true` on each tool so large inputs stream as generated; the server then no longer validates them, so validate each parsed input against the tool's schema before running it, run tools only when `stop_reason` is `tool_use`, and retry the SDK's JSON error, rethrowing API errors (`shared/tool-use-concepts.md` -> Eager input streaming). Schema validation is not path validation: the model-supplied `path` is untrusted output, so confine it to a project root before writing (the text-editor security note in the same file):

```typescript
import Anthropic from "@anthropic-ai/sdk";
import nodePath from "path";
import { z } from "zod";

const client = new Anthropic();
const ROOT = nodePath.resolve(process.cwd());
const WriteFileInput = z.object({ path: z.string(), contents: z.string() });
const tools: Anthropic.Tool[] = [
  {
    name: "write_file",
    description: "Write text to a file at the given path",
    eager_input_streaming: true, // stream large inputs as generated
    input_schema: {
      type: "object",
      properties: { path: { type: "string" }, contents: { type: "string" } },
      required: ["path", "contents"],
    },
  },
];
let messages: Anthropic.MessageParam[] = [{ role: "user", content: userInput }];
let jsonRetries = 0;

while (true) {
  const stream = client.messages.stream({
    model: "claude-opus-5-6",
    max_tokens: 64000,
    tools,
    messages,
  });

  // Stream text deltas on each iteration
  stream.on("text", (delta) => {
    process.stdout.write(delta);
  });

  // finalMessage() resolves with the complete Message - no need to
  // manually wire up .on("message") / .on("error") / .on("abort").
  // With eager input streaming it rejects if a tool input could not be
  // parsed at all. That case is retried, and so is a connection dropped mid-stream,
  // which isn't an APIError either; API errors are rethrown.
  let message: Anthropic.Message;
  try {
    message = await stream.finalMessage();
    jsonRetries = 0; // the cap is on consecutive failures of one turn
  } catch (err) {
    if (err instanceof Anthropic.APIError || jsonRetries++ >= 2) throw err;
    console.error("tool input unparseable or connection dropped, re-issuing the turn");
    continue;
  }

  if (message.stop_reason === "end_turn") break;
  // A refusal can cut a tool_use off mid-input; never run that turn's tools.
  if (message.stop_reason === "refusal") break;

  // Server-side tool hit iteration limit; append assistant turn and re-send to continue
  if (message.stop_reason === "pause_turn") {
    messages.push({ role: "assistant", content: message.content });
    continue;
  }

  const toolUseBlocks = message.content.filter(
    (b): b is Anthropic.ToolUseBlock => b.type === "tool_use",
  );
  if ((message.stop_reason as string) === "schema_enforcement_failed") {
    throw new Error("output never matched the schema");
  }
  if (toolUseBlocks.length === 0) break; // other terminal stop

  // A tool input cut off at max_tokens usually parses as a valid partial
  // object; check the stop reason and retry with a higher max_tokens
  // instead of running the tool on truncated input.
  if (message.stop_reason === "max_tokens") {
    throw new Error("tool input truncated (max_tokens); retry with a higher max_tokens");
  }
  // Other early stops can cut a call off too.
  if (message.stop_reason !== "tool_use") throw new Error(`stopped early: ${message.stop_reason}`);

  messages.push({ role: "assistant", content: message.content });

  const toolResults: Anthropic.ToolResultBlockParam[] = [];
  for (const tool of toolUseBlocks) {
    // The SDK's tolerant parser can return a silently truncated input (for
    // example at an unescaped inner quote), so validate before running.
    const parsed = WriteFileInput.safeParse(tool.input);
    if (!parsed.success) {
      toolResults.push({
        type: "tool_result",
        tool_use_id: tool.id,
        is_error: true,
        content: JSON.stringify({ INVALID_JSON: JSON.stringify(tool.input) }),
      });
      continue;
    }
    // `path` is untrusted model output: resolve it and reject anything that
    // escapes the project root (`..`, absolute paths) before the write -
    // schema validation alone does not check this. This check is lexical; if
    // the root contains symlinked directories, canonicalize with fs.realpath
    // too (shared/tool-use-concepts.md -> the text-editor security note).
    const target = nodePath.resolve(ROOT, parsed.data.path);
    const relative = nodePath.relative(ROOT, target);
    if (relative === ".." || relative.startsWith(".." + nodePath.sep) || nodePath.isAbsolute(relative)) {
      toolResults.push({
        type: "tool_result",
        tool_use_id: tool.id,
        is_error: true,
        content: "path escapes the project root",
      });
      continue;
    }
    toolResults.push({
      type: "tool_result",
      tool_use_id: tool.id,
      content: await executeTool(tool.name, { ...parsed.data, path: target }),
    });
  }

  messages.push({ role: "user", content: toolResults });
}
```

> **Important:** Don't wrap `.on()` events in `new Promise()` to collect the final message - use `stream.finalMessage()` instead. The SDK handles all error/abort/completion states internally.

> **Error handling in the loop:** Use the SDK's typed exceptions (e.g., `Anthropic.RateLimitError`, `Anthropic.APIError`) - see [Error Handling](./README.md#error-handling) for examples. Don't check error messages with string matching.

> **SDK types:** Use `Anthropic.MessageParam`, `Anthropic.Tool`, `Anthropic.ToolUseBlock`, `Anthropic.ToolResultBlockParam`, `Anthropic.Message`, etc. for all API-related data structures. Don't redefine equivalent interfaces.

---

## Handling Tool Results

```typescript
const response = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  tools: tools,
  messages: [{ role: "user", content: "What's the weather in Paris?" }],
});

for (const block of response.content) {
  if (block.type === "tool_use" && response.stop_reason === "tool_use") {
    const result = await executeTool(block.name, block.input);

    const followup = await client.messages.create({
      model: "claude-opus-5-6",
      max_tokens: 16000,
      tools: tools,
      messages: [
        { role: "user", content: "What's the weather in Paris?" },
        { role: "assistant", content: response.content },
        {
          role: "user",
          content: [
            { type: "tool_result", tool_use_id: block.id, content: result },
          ],
        },
      ],
    });
  }
}
```

---

## Tool Choice

`tool_choice` is `{ type: "auto" }` by default. Forcing a call (`{ type: "any" }` or `{ type: "tool", name: ... }`) returns a 400 on Claude Opus 5.6, Claude Sonnet 5.6, Claude Opus 5.5, Claude Sonnet 5.5, Claude Fable 5.2, Claude Mythos 5.2, Claude Fable 5.1, and Claude Mythos 5.1; Claude Opus 5, Claude Sonnet 5, and older models accept it. Steer with the prompt instead, and enforce the schema with `strict: true`:

```typescript
const response = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  tools: tools.map((tool) => ({ ...tool, strict: true })), // schemas must set additionalProperties: false
  messages: [{ role: "user", content: "What's the weather in Paris? Use the get_weather tool." }],
});
// auto does not guarantee a call - run one only if stop_reason is "tool_use", and re-prompt if none came back
```

---

## Anthropic-Defined Tools

Version-suffixed `type` literals; `name` is fixed per interface. Web search and code execution are server-executed; bash and text editor are client-executed (you handle the `tool_use` locally - see `shared/tool-use-concepts.md`). Pass plain object literals - the `ToolUnion` type is satisfied structurally. **The `name`/`type` pair must match the interface**: mixing `str_replace_based_edit_tool` (20250728 name) with `text_editor_20250124` (which expects `str_replace_editor`) is a TS2322.

**Don't type-annotate as `Tool[]`** - `Tool` is just the custom-tool variant. Let structural typing infer from the `tools` param, or annotate as `Anthropic.Messages.ToolUnion[]` if you must. A `tools` array hoisted into a `const` widens `type` and `name` to `string` and fails to compile (TS2769), so write `const tools: Anthropic.Messages.ToolUnion[] = [...]` there:

```typescript
// Good: let inference work - no annotation
const response = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  tools: [
    { type: "text_editor_20250728", name: "str_replace_based_edit_tool" },
    { type: "bash_20250124", name: "bash" },
    { type: "web_search_20260318", name: "web_search" },
    { type: "code_execution_20260120", name: "code_execution" },
  ],
  messages: [{ role: "user", content: "..." }],
});

// Bad: this is a TS2322 - Tool is the CUSTOM tool variant only
// const tools: Anthropic.Tool[] = [{ type: "text_editor_20250728", ... }]
```

| Interface | `name` | `type` |
|---|---|---|
| `ToolTextEditor20250124` | `str_replace_editor` | `text_editor_20250124` |
| `ToolTextEditor20250429` | `str_replace_based_edit_tool` | `text_editor_20250429` |
| `ToolTextEditor20250728` | `str_replace_based_edit_tool` | `text_editor_20250728` |
| `ToolBash20250124` | `bash` | `bash_20250124` |
| `WebSearchTool20260318` | `web_search` | `web_search_20260318` |
| `WebFetchTool20260318` | `web_fetch` | `web_fetch_20260318` |
| `CodeExecutionTool20260120` | `code_execution` | `code_execution_20260120` |

**Don't mix beta and non-beta types**: if you call `client.beta.messages.create()`, the response `content` is `BetaContentBlock[]` - you cannot pass that to a non-beta `ContentBlockParam[]` without narrowing each element.

---


## Code Execution

### Basic Usage

```typescript
import Anthropic from "@anthropic-ai/sdk";

const client = new Anthropic();

const response = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  messages: [
    {
      role: "user",
      content:
        "Calculate the mean and standard deviation of [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]",
    },
  ],
  tools: [{ type: "code_execution_20260120", name: "code_execution" }],
});
```

### Reading Local Files (ESM note)

`__dirname` doesn't exist in ES modules. For script-relative paths use `import.meta.url`:

```typescript
import { readFileSync } from "fs";
import { fileURLToPath } from "url";
import { dirname, join } from "path";

const __dirname = dirname(fileURLToPath(import.meta.url));
const pdfBytes = readFileSync(join(__dirname, "sample.pdf"));
```

Or use a CWD-relative path if the script runs from a known directory: `readFileSync("./sample.pdf")`.

### Upload Files for Analysis

`client.files` needs SDK 0.119.0 or later.

```typescript
import Anthropic, { toFile } from "@anthropic-ai/sdk";
import { createReadStream } from "fs";

const client = new Anthropic();

// 1. Upload a file
const uploaded = await client.files.upload({
  file: await toFile(createReadStream("sales_data.csv"), undefined, {
    type: "text/csv",
  }),
});

// 2. Pass to code execution
const response = await client.messages.create(
  {
    model: "claude-opus-5-6",
    max_tokens: 16000,
    messages: [
      {
        role: "user",
        content: [
          {
            type: "text",
            text: "Analyze this sales data. Show trends and create a visualization.",
          },
          { type: "container_upload", file_id: uploaded.id },
        ],
      },
    ],
    tools: [{ type: "code_execution_20260120", name: "code_execution" }],
  },
);
```

### Retrieve Generated Files

```typescript
import path from "path";
import fs from "fs";

const OUTPUT_DIR = "./claude_outputs";
await fs.promises.mkdir(OUTPUT_DIR, { recursive: true });

for (const block of response.content) {
  if (block.type === "bash_code_execution_tool_result") {
    const result = block.content;
    if (result.type === "bash_code_execution_result" && result.content) {
      for (const fileRef of result.content) {
        if (fileRef.type === "bash_code_execution_output") {
          const metadata = await client.files.retrieveMetadata(
            fileRef.file_id,
          );
          const downloadResponse = await client.files.download(fileRef.file_id);
          const fileBytes = Buffer.from(await downloadResponse.arrayBuffer());
          const safeName = path.basename(metadata.filename);
          if (!safeName || safeName === "." || safeName === "..") {
            console.warn(`Skipping invalid filename: ${metadata.filename}`);
            continue;
          }
          const outputPath = path.join(OUTPUT_DIR, safeName);
          await fs.promises.writeFile(outputPath, fileBytes);
          console.log(`Saved: ${outputPath}`);
        }
      }
    }
  }
}
```

### Container Reuse

```typescript
// First request: set up environment
const response1 = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  messages: [
    {
      role: "user",
      content: "Install tabulate and create data.json with sample user data",
    },
  ],
  tools: [{ type: "code_execution_20260120", name: "code_execution" }],
});

// Reuse container
// container is nullable - set only when using server-side code execution
const containerId = response1.container!.id;

const response2 = await client.messages.create({
  container: containerId,
  model: "claude-opus-5-6",
  max_tokens: 16000,
  messages: [
    {
      role: "user",
      content: "Read data.json and display as a formatted table",
    },
  ],
  tools: [{ type: "code_execution_20260120", name: "code_execution" }],
});
```

---

## Memory Tool

### Basic Usage

```typescript
const response = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  messages: [
    {
      role: "user",
      content: "Remember that my preferred language is TypeScript.",
    },
  ],
  tools: [{ type: "memory_20250818", name: "memory" }],
});
```

### SDK Memory Helper

To keep memories in local files, use `BetaLocalFilesystemMemoryTool`. It implements all six commands and refuses paths outside its directory. Give each user their own directory.

```typescript
import { betaMemoryTool, BetaLocalFilesystemMemoryTool } from "@anthropic-ai/sdk/tools/memory/node";

const memory = betaMemoryTool(await BetaLocalFilesystemMemoryTool.init("./memory"));

const runner = client.beta.messages.toolRunner({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  tools: [memory],
  messages: [{ role: "user", content: "Remember my preferences" }],
});

for await (const message of runner) {
  console.log(message);
}
```

For other storage, such as a database, pass `betaMemoryTool` your own `MemoryToolHandlers` (both in `@anthropic-ai/sdk/helpers/beta/memory`): an object with `view`, `create`, `str_replace`, `insert`, `delete` and `rename` methods.

---

## Structured Outputs

`messages.parse()` adapts the schema for the API and returns a typed `parsed_output`, so don't call `JSON.parse` on the reply. Without Zod, set `format` to `jsonSchemaOutputFormat(schema)` from `@anthropic-ai/sdk/helpers/json-schema` (it doesn't validate the reply), or on `client.beta.messages.parse()` to `betaStandardSchemaOutputFormat(schema)` from `@anthropic-ai/sdk/helpers/beta/standard-schema`.

### JSON Outputs (Zod - Recommended)

```typescript
import Anthropic from "@anthropic-ai/sdk";
import { z } from "zod";
import { zodOutputFormat } from "@anthropic-ai/sdk/helpers/zod";

const ContactInfoSchema = z.object({
  name: z.string(),
  email: z.string(),
  plan: z.string(),
  interests: z.array(z.string()),
  demo_requested: z.boolean(),
});

const client = new Anthropic();

const response = await client.messages.parse({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  messages: [
    {
      role: "user",
      content:
        "Extract: Jane Doe (jane@co.com) wants Enterprise, interested in API and SDKs, wants a demo.",
    },
  ],
  output_config: {
    format: zodOutputFormat(ContactInfoSchema),
  },
});

// parse() throws on cut-off JSON; an empty reply leaves parsed_output null
if (response.stop_reason !== "end_turn") throw new Error(`no usable output: ${response.stop_reason}`);
console.log(response.parsed_output!.name); // "Jane Doe"
```

### Strict Tool Use

Run the calls only when `stop_reason` is `tool_use` (`shared/tool-use-concepts.md` -> When output doesn't match the schema).

```typescript
const response = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  messages: [
    {
      role: "user",
      content: "Book a flight to Tokyo for 2 passengers on March 15",
    },
  ],
  tools: [
    {
      name: "book_flight",
      description: "Book a flight to a destination",
      strict: true,
      input_schema: {
        type: "object",
        properties: {
          destination: { type: "string" },
          date: { type: "string", format: "date" },
          passengers: {
            type: "integer",
            enum: [1, 2, 3, 4, 5, 6, 7, 8],
          },
        },
        required: ["destination", "date", "passengers"],
        additionalProperties: false,
      },
    },
  ],
});
```

---

## Agent Skills

Enable an Anthropic-managed skill (e.g., `pptx`) via `container.skills` + the `code_execution` tool, with no beta header. Outputs land as files in the response content - download by file ID via the Files API.

```typescript
const response = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 16000,
  container: {
    skills: [{ type: "anthropic", skill_id: "pptx", version: "latest" }],
  },
  tools: [{ type: "code_execution_20260521", name: "code_execution" }],
  messages: [{ role: "user", content: "Create a 3-slide deck about X." }],
});
// Find the file_id in response.content, then:
// await client.files.download(fileId)
```
