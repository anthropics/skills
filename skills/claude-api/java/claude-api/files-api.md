# Files API - Java

## Files API

> **Out of beta.** Use `client.files()` with no beta header. This needs SDK 2.56.0 or later. `shared/beta-header-migration.md` says how to move older code off `files-api-2025-04-14`.

Under `client.files()`. This sample references the file from a message.

```java
import com.anthropic.models.files.FileMetadata;
import com.anthropic.models.files.FileUploadParams;
import com.anthropic.models.messages.DocumentBlockParam;
import java.nio.file.Paths;

FileMetadata meta = client.files().upload(
    FileUploadParams.builder()
        .file(Paths.get("/path/to/doc.pdf"))  // or .file(InputStream) or .file(byte[])
        .build());

// Reference in a message:
DocumentBlockParam doc = DocumentBlockParam.builder()
    .fileSource(meta.id())
    .build();
```

Other methods: `.list()`, `.delete(String fileId)`, `.download(String fileId)`, `.retrieveMetadata(String fileId)`.

### Set an Expiry

`expiresInSeconds` sets when a file expires: a whole number of seconds from 3,600 (1 hour) to 7,776,000 (90 days), counted from the upload. It can't be changed later.

```java
import com.anthropic.models.files.FileMetadata;
import com.anthropic.models.files.FileUploadParams;
import java.nio.file.Paths;

FileMetadata temporary = client.files().upload(
    FileUploadParams.builder()
        .file(Paths.get("/path/to/doc.pdf"))
        .expiresInSeconds(86400L)
        .build());
System.out.println(temporary.id() + " " + temporary.expiresAt()); // an Optional
```

`expiresAt()` is empty for a file with no expiry. Use `client.files()` with no beta header, as here: requests that send `files-api-2025-04-14` get it back only when set. A message that references an expired file fails. Expiry isn't a guaranteed-deletion control: before relying on it for data handling, read File expiration in `https://platform.claude.com/docs/en/build-with-claude/files.md`.
