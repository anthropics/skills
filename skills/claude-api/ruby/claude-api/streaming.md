# Streaming - Ruby

## Streaming

```ruby
stream = client.messages.stream(
  model: :"claude-opus-5-5",
  max_tokens: 64000,
  messages: [{ role: "user", content: "Write a haiku" }]
)

stream.text.each { |text| print(text) }

message = stream.accumulated_message  # waits for the end of the stream
puts message.usage.output_tokens      # final usage
```

`client.messages.stream` is the way to stream: `client.messages.create(..., stream: true)` raises `ArgumentError`. With beta features, call `client.beta.messages.stream(..., betas: [...])`, which has the same helpers. Call `stream.text` before `stream.accumulated_message`: once the stream is consumed, `stream.text` yields nothing.

### Tool input

On a new stream created with `tools:`, `stream.each` yields the raw events plus helper events. Tool input arrives as fragments, and the accumulated message holds it parsed:

```ruby
stream.each do |event|
  print(event.partial_json) if event.is_a?(Anthropic::Streaming::InputJsonEvent)
end

stream.accumulated_message.content.each do |block|
  puts block.input if block.type == :tool_use
end
```

---

