# Files API - PHP

## Files API

> **Out of beta.** Use `$client->files` with no beta header. In current SDKs `$client->beta->files` has breaking shape changes from previous versions, matching the stable `$client->files` - migrate per the Files API row in `shared/live-sources.md`.

```php
use Anthropic\Core\FileParam;

$file = $client->files->upload(
    file: FileParam::fromResource(fopen('upload_me.txt', 'r'), contentType: 'text/plain'),
);

$message = $client->messages->create(
    model: 'claude-opus-5-5',
    maxTokens: 1024,
    messages: [['role' => 'user', 'content' => [
        ['type' => 'document', 'source' => ['type' => 'file', 'fileID' => $file->id]],
        ['type' => 'text', 'text' => 'Summarize this document.'],
    ]]],
);
```

`file:` takes a `FileParam` or a string: a raw `fopen()` handle is a `TypeError`, and a plain string is uploaded as the file's contents, not opened as a path. For content already in memory, use `FileParam::fromString($content, 'name.txt', contentType: 'text/plain')`.

### Set an expiry

`expiresInSeconds` sets when a file expires: a whole number of seconds from 3,600 (1 hour) to 7,776,000 (90 days), counted from the upload. It can't be changed later.

```php
$temporary = $client->files->upload(
    file: FileParam::fromString($content, 'report.txt', contentType: 'text/plain'),
    expiresInSeconds: 86400,
);
echo $temporary->expiresAt?->format(DATE_ATOM), "\n";
```

`expiresAt` is `null` for a file with no expiry. Use `$client->files` with no beta header, as here: requests that send `files-api-2025-04-14` don't get this field back. A message that references an expired file fails. Expiry isn't a guaranteed-deletion control: before relying on it for data handling, read File expiration in `https://platform.claude.com/docs/en/build-with-claude/files.md`.
