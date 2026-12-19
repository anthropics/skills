# Files API - C#

## Files API

> **Out of beta.** Use `client.Files` with no beta header. In current SDKs `client.Beta.Files` has breaking shape changes from previous versions, matching the stable `client.Files` - migrate per the Files API row in `shared/live-sources.md`.

Files live under `client.Files` (namespace `Anthropic.Models.Files`). `BinaryContent` implicit-converts from `Stream` and `byte[]`; build one yourself, as below, to set the file name and content type.

```csharp
using System;
using System.Collections.Generic;
using System.IO;
using Anthropic;
using Anthropic.Core;
using Anthropic.Models.Files;
using Anthropic.Models.Messages;

AnthropicClient client = new();

FileMetadata meta = await client.Files.Upload(new FileUploadParams
{
    File = new BinaryContent
    {
        Stream = File.OpenRead("doc.pdf"),
        FileName = "doc.pdf",
        ContentType = new("application/pdf"),
    },
});

var message = await client.Messages.Create(new MessageCreateParams
{
    Model = "claude-opus-5-5",
    MaxTokens = 1024,
    Messages =
    [
        new UserMessageParam
        {
            Content = new List<ContentBlockParam>
            {
                new DocumentBlockParam { Source = new FileDocumentSource { FileID = meta.ID } },
                new TextBlockParam { Text = "Summarize this document." },
            },
        },
    ],
});
Console.WriteLine(message.ID);
```

`Download` returns an `HttpResponse`: read it with `ReadAsStream()` or `ReadAsString()`.

```csharp
using System.IO;
using Anthropic;

AnthropicClient client = new();

using var download = await client.Files.Download("file_011CNha8iCJcU1wXNR6q4V8w");
await using Stream body = await download.ReadAsStream();
await using FileStream target = File.Create("output.csv");
await body.CopyToAsync(target);
```

### Set an expiry

`ExpiresInSeconds` sets when a file expires: a whole number of seconds from 3,600 (1 hour) to 7,776,000 (90 days), counted from the upload. It can't be changed later.

```csharp
using System;
using System.IO;
using Anthropic;
using Anthropic.Core;
using Anthropic.Models.Files;

AnthropicClient client = new();

FileMetadata temporary = await client.Files.Upload(new FileUploadParams
{
    File = new BinaryContent
    {
        Stream = File.OpenRead("doc.pdf"),
        FileName = "doc.pdf",
        ContentType = new("application/pdf"),
    },
    ExpiresInSeconds = 86400,
});
Console.WriteLine($"{temporary.ID} {temporary.ExpiresAt}");
```

`ExpiresAt` is `null` for a file with no expiry. Use `client.Files` with no beta header, as here: requests that send `files-api-2025-04-14` don't get this field back. A message that references an expired file fails. Expiry isn't a guaranteed-deletion control: before relying on it for data handling, read File expiration in `https://platform.claude.com/docs/en/build-with-claude/files.md`.

---
