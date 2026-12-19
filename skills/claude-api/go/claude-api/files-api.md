# Files API - Go

## Files API

> **Out of beta.** In current SDKs `client.Beta.Files` has breaking shape changes from previous versions, matching the stable `client.Files` - migrate per the Files API row in `shared/live-sources.md`. Examples below predate this.

Under `client.Beta.Files`. Method is **`Upload`** (NOT `New`/`Create`), params struct is `BetaFileUploadParams`. The `File` field takes an `io.Reader`; use `anthropic.File()` to attach a filename + content-type for the multipart encoding.

```go
f, _ := os.Open("./upload_me.txt")
defer f.Close()

meta, err := client.Beta.Files.Upload(ctx, anthropic.BetaFileUploadParams{
    File:  anthropic.File(f, "upload_me.txt", "text/plain"),
    Betas: []anthropic.AnthropicBeta{anthropic.AnthropicBetaFilesAPI2025_04_14},
})
// meta.ID is the file_id to reference in subsequent message requests
```

Other `Beta.Files` methods: `List`, `Delete`, `Download`, `GetMetadata`.

---

### Set an Expiry

`ExpiresInSeconds` sets when a file expires: a whole number of seconds from 3,600 (1 hour) to 7,776,000 (90 days), counted from the upload. It can't be changed later.

```go
report, err := os.Open("report.pdf")
if err != nil {
    log.Fatal(err)
}
defer report.Close()

temporary, err := client.Files.Upload(ctx, anthropic.FileUploadParams{
    File:             anthropic.File(report, "report.pdf", "application/pdf"),
    ExpiresInSeconds: anthropic.Int(86400),
})
if err != nil {
    log.Fatal(err)
}
fmt.Println(temporary.ID, temporary.ExpiresAt)
```

`ExpiresAt` is the zero `time.Time` for a file with no expiry. Use `client.Files` with no beta header, as here: requests that send `files-api-2025-04-14` don't get this field back. A message that references an expired file fails. Expiry isn't a guaranteed-deletion control: before relying on it for data handling, read File expiration in `https://platform.claude.com/docs/en/build-with-claude/files.md`.
