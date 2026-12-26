# Message Batches - Ruby

Read results with `results_streaming`: Ruby has no `batches.results`. Results arrive in any order, so key them by `custom_id`.

```ruby
batch = client.messages.batches.create(
  requests: [{
    custom_id: "request-1",
    params: {
      model: :"claude-opus-5-6",
      max_tokens: 16000,
      messages: [{ role: "user", content: "Summarize climate change impacts" }]
    }
  }]
)
puts "Created #{batch.id}" # store it: a batch can take up to 24 hours

# Statuses and types are Symbols: comparing with "ended" never matches.
sleep 60 until client.messages.batches.retrieve(batch.id).processing_status == :ended

client.messages.batches.results_streaming(batch.id).each do |entry|
  result = entry.result
  case result.type
  when :succeeded # includes refused and cut-off replies, so check stop_reason
    text = result.message.content.filter_map { |block| block.text if block.type == :text }.join
    puts "[#{entry.custom_id}] #{result.message.stop_reason}: #{text}"
  when :errored
    puts "[#{entry.custom_id}] #{result.error.error.type}"
  else # :canceled or :expired
    puts "[#{entry.custom_id}] #{result.type}"
  end
end
```

A batch's `params` don't take a `BaseTool` or a `BaseModel` class. Pass hashes, and get a class's schema with `.to_json_schema`.

Cancel with `client.messages.batches.cancel(batch.id)`, and list with `client.messages.batches.list.auto_paging_each`. For beta features, use `client.beta.messages.batches` and pass `betas:` beside `requests:`.
