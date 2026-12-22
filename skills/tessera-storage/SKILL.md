---
name: tessera-storage
description: Store, retrieve, list and search files on Tessera decentralized storage using the tessera CLI. Use when an agent needs durable storage that outlives the session or moves between machines — backups, file sharing, persistent notes — without cloud credentials.
license: MIT
---

# Tessera storage

Tessera keeps files on decentralized storage: encrypted, erasure-coded across 30 independent hosts, addressed by path. One static CLI binary (`tessera`) does everything below. No cloud account or credentials are needed: the CLI can create an account by itself.

## Install

```bash
curl -fsSL https://tessera.storage/install.sh | sh    # installs to ~/.local/bin
export PATH="$HOME/.local/bin:$PATH"
tessera version
```

Windows: `powershell -c "irm https://tessera.storage/install.ps1 | iex"`.

Network: HTTPS to tessera.storage is required, and so is outbound TCP to the storage hosts on the port each announces (usually 9984). A network that allows only HTTP(S) cannot upload or download.

## Create an account (agent-friendly)

```bash
tessera signup --name my-agent --contact-email you@example.com \
  --secrets-file ./tessera-secrets.txt --json
```

- The account ID comes back in the JSON. The one-time API key and the 12-word recovery phrase go to the `--secrets-file` (mode 0600), never to stdout — a pipe/agent run writes them to `~/.tessera/signup-secrets-<account>.txt` if you do not pass `--secrets-file`. Keep the file; `tessera login "<12 words>"` restores the same account on any machine. Tessera servers never see the phrase.
- A second `signup` refuses to overwrite the stored key unless you add `--force`.

## Check status and readiness

```bash
tessera status --json
tessera account --json
tessera whoami --json
```

New accounts start in **technical validation**: one upload and one download at $0.00 are allowed. After that, transfers stop with *Insufficient balance — top up to continue*. Check the `readiness` object (`can_upload`, `state`, `message`) in `status --json` before uploading.

## Top up

```bash
tessera topup 5 --json        # deposit address / invoice for $5 (range $5-$10,000)
tessera topup --coins --json  # accepted coins; --asset <code> picks one (default USDC on Base)
```

`tessera rates` prints the live price card (storage, upload, download); check it instead of hard-coding prices.

## Transfer commands

```bash
tessera upload ./file.bin --as remote/path/file.bin --json
tessera upload ./folder --as remote/folder --json
tessera list [prefix] --json
tessera find pattern --json                  # add --content to search file contents
tessera download remote/path/file.bin --out ./file.bin
tessera usage --json
tessera versions remote/path/file.bin --json
tessera delete remote/path/file.bin --yes    # moves to trash; add --purge to delete permanently
tessera audit remote/path/file.bin --verify
```

Things that bite agents:

- **`--json` is not universal.** It works on `list`, `status`, `find`, `usage`, `config`, `index`, `audit`, `topup`, `account`, `mv`, `optimize`, `upload`, `versions`, `whoami`, `update --check`. It is **not** accepted by `download` or `delete` (plain text).
- **Always check the exit status before parsing stdout.** Errors may be plain text on stderr rather than JSON.
- **`delete` is interactive by default.** Without a terminal it needs `--yes` or nothing happens.
- Uploading to a path that already holds a file keeps the previous version (`tessera versions <path>`, `--restore <n>`). `delete` moves to trash; trash stays until `trash rm` or `trash empty`.
- An invalid `--as` (absolute path, `..`, or inside `.tessera-trash` / `.tessera-versions`) and unreadable files are refused before anything is sent.
- `download` checks its `--out` path before downloading; `--offset <bytes>` / `--length <bytes>` fetch only a byte range.
- Progress goes to stderr; `--quiet` (or `TESSERA_QUIET=1`) silences it, and `--json` turns it off. stdout stays clean for scripts.
- `tessera <command> --help` prints that command's flags and exits 0.

## Typical agent flow

1. `tessera status --json` → is there an account (`ready`)? If not: `tessera signup ... --secrets-file ... --json`.
2. Upload what you need (`upload ... --json`), confirm with `list` / `usage --json`.
3. To read something back: `download <path> --out <local file>` (SHA-256 verified).
4. If a transfer answers *insufficient balance*: `tessera topup 5 --json`, pay the deposit address, then retry.
