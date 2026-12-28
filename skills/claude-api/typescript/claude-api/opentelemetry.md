# OpenTelemetry Tracing - TypeScript

Code for the steps in `shared/opentelemetry.md`. Read that file first: it covers what to check before adding tracing, the install table, the option table, content modes, API tracing and its destinations, and the span reference.

## Register a tracer provider

This example prints each span to the console. Register the tracer provider before the first call that should be traced.

```typescript
import Anthropic from "@anthropic-ai/sdk";
import { context, propagation, trace } from "@opentelemetry/api";
import { AsyncLocalStorageContextManager } from "@opentelemetry/context-async-hooks";
import {
  CompositePropagator,
  W3CBaggagePropagator,
  W3CTraceContextPropagator,
} from "@opentelemetry/core";
import {
  ConsoleSpanExporter,
  SimpleSpanProcessor,
  TracerProvider,
} from "@opentelemetry/sdk-trace";

const provider = new TracerProvider({
  spanProcessors: [new SimpleSpanProcessor({ exporter: new ConsoleSpanExporter() })],
});
trace.setGlobalTracerProvider(provider);
// The context manager lets SDK spans nest under your spans.
context.setGlobalContextManager(new AsyncLocalStorageContextManager());
// TracerProvider registers no propagator. The SDK uses the one registered here
// to send the traceparent and baggage headers.
propagation.setGlobalPropagator(
  new CompositePropagator({
    propagators: [new W3CTraceContextPropagator(), new W3CBaggagePropagator()],
  }),
);

const client = new Anthropic();
const message = await client.messages.create({
  model: "claude-opus-5-6",
  max_tokens: 1024,
  messages: [{ role: "user", content: "Hello, Claude" }],
});
```

## Configure the SDK

```typescript
const client = new Anthropic({
  openTelemetry: { tracerProvider: provider, traces: { contentMode: "content" } },
});
const quietClient = new Anthropic({ openTelemetry: false });

// Conversation ID in the request options of one call.
const message = await client.messages.create(
  { model: "claude-opus-5-6", max_tokens: 1024, messages: [{ role: "user", content: "Hello, Claude" }] },
  { openTelemetry: { conversationId: "conv_42" } },
);
```

## Connect API spans to your own traces

Call the SDK from inside one of your own spans, so your span contains the SDK span, which contains the API span.

```typescript
import { trace } from "@opentelemetry/api";

const tracer = trace.getTracer("my-service");

await tracer.startActiveSpan("summarize_issues", async (span) => {
  try {
    await client.beta.sessions.events.send(session.id, {
      events: [{ type: "user.message", content: [{ type: "text", text: "Summarize the open issues" }] }],
    });
  } finally {
    span.end();
  }
});
```

Without the SDK (raw HTTP or another client), inject the active span's trace context into the request headers:

`new W3CTraceContextPropagator().inject(context.active(), headers, defaultTextMapSetter)` (`@opentelemetry/core`, `@opentelemetry/api`)

After the SDK setup, offer setting up Claude API tracing where `shared/opentelemetry.md` -> SDK tracing vs API tracing says to, if you didn't already.
