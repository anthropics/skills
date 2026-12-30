---
name: windows-node-no-focus-steal
description: >-
  Spawn Node.js and child CLI processes on Windows without flashing console
  windows or stealing desktop focus when launching background scripts, test
  suites, or subprocesses.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: verification
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-windows-node-no-focus-steal"
  source_revision: "blackice-improvements-20261224"
---
# Windows Node No-Focus-Steal

Spawn Node.js processes and multi-process test suites on Windows without flashing console windows or stealing desktop focus.

## When to Use

- Launching a background or long-running Node.js process on Windows (test suites, receipt runners, build scripts, local servers).
- Spawning child processes from Node.js (`child_process.spawn`, `execFile`, `execFileSync`) on Windows.
- Any time a spawned Node.js process will itself spawn child console binaries (`node --test` workers, `git`, `npm`, `powershell`, `cmd`).

## Why Focus Stealing Happens on Windows

`node.exe` is a Windows console-subsystem (`CUI`) executable.

- **Attached child with `windowsHide: true`**: Node's `libuv` passes `CREATE_NO_WINDOW` (`0x08000000`). Windows creates an invisible console that the child and all of its grandchildren inherit silently, with zero focus steal.
- **Detached child with `detached: true` and `windowsHide: true`**: Node's `libuv` passes `CREATE_NEW_PROCESS_GROUP | DETACHED_PROCESS` instead of `CREATE_NO_WINDOW`. The parent itself shows no window, **but it has no console at all**. Every time that parent spawns a console grandchild (for example, `node:test` spawning one `node.exe` per test file, or calling `git`), Windows allocates a brand-new **visible** console window for each grandchild and steals desktop focus repeatedly.

## Steps

### 1. Attached / Short-Lived Node.js Spawns

Pass `windowsHide: true` and `shell: false` whenever spawning from Node.js:

```js
import { spawn, execFileSync } from 'node:child_process';

execFileSync(process.execPath, ['script.mjs'], {
  cwd,
  windowsHide: true,
  stdio: 'pipe',
});
```

### 2. Detached / Background Node.js Processes That Spawn Children

Do **not** use `spawn(..., { detached: true, windowsHide: true })` in Node.js for a process that will spawn grandchildren (like a test suite).

Instead, launch it with Win32 `CREATE_NO_WINDOW` (`UseShellExecute = $false`, `CreateNoWindow = $true`) via PowerShell `.NET ProcessStartInfo`, using `cmd.exe /d /c` only to redirect stdout/stderr to a log file so the entire process tree inherits one invisible console:

```powershell
$psi = New-Object System.Diagnostics.ProcessStartInfo
$psi.FileName = $env:ComSpec
$psi.Arguments = '/d /c ""C:\path\to\node.exe" "C:\path\to\script.mjs" "C:\path\to\outDir" > "C:\path\to\outDir\run.log" 2>&1"'
$psi.WorkingDirectory = 'C:\path\to\repo'
$psi.UseShellExecute = $false
$psi.CreateNoWindow = $true
$psi.WindowStyle = [System.Diagnostics.ProcessWindowStyle]::Hidden
$proc = [System.Diagnostics.Process]::Start($psi)
Write-Output "STARTED_PID=$($proc.Id)"
```

Because `CreateNoWindow = $true` attaches the process tree to an invisible console rather than `DETACHED_PROCESS`, every child `node.exe`, `git.exe`, or CLI tool spawned inside the runner inherits that invisible console and never flashes a window or steals focus.

### 3. Electron / GUI Test Subprocesses

- Pass `ELECTRON_RUN_AS_NODE=1` when Electron only needs to run a Node script.
- For real Electron windows in automated tests, create `BrowserWindow` with `show: false` (and `focusable: false` when focus is not being tested) so background test runs never pull focus away from the user.

### 4. Verify No Window Was Created

Confirm the background process is running with `MainWindowHandle -eq 0`:

```powershell
Get-Process -Id $proc.Id | Select-Object Id, ProcessName, MainWindowHandle
```

## Gotchas

- **Never rely on `detached: true` + `windowsHide: true` for test runners**: Even though the parent Node process stays hidden, `DETACHED_PROCESS` strips the console handle and causes every grandchild console spawn to pop up a visible window and steal focus.
- **Avoid `Start-Process -WindowStyle Hidden` alone**: Without `CreateNoWindow = $true` (`UseShellExecute = $false`), `Start-Process` can still briefly allocate a console host that steals focus.
- **Avoid `shell: true` in Node.js**: Spawning through `cmd.exe` without `windowsHide: true` flashes a console window on every call.
- **Avoid redirecting `RedirectStandardOutput = $true` in `.NET ProcessStartInfo` for detached processes**: If the parent exits without draining the redirected pipe, the child will block once the pipe buffer fills. Redirect to a file via `> run.log 2>&1` (with `CreateNoWindow = $true`) instead.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
