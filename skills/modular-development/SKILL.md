---
name: modular-development
description: >-
  Use when you need to build, fix, or refactor software in small saved changes
  with observable behavior, focused checks, and visible failure recovery.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-modular-development"
  source_revision: "overnight-tool-guidance-20261130"
---
# Modular Development

Use when building, fixing, refactoring, or extending software. Work in small changes that each produce a checkable result.

## Inspect the actual project

Read the current files, project instructions, relevant caller, and existing check command. Confirm the project directory and available tools. Use user-supplied absolute paths for inputs outside that directory. If an input's location is unknown, search likely user or project folders with the attached discovery tool; one miss in the working directory does not establish that it is absent. Preserve unrelated edits. Use the requested execution mode; if it is unavailable, say which capability is missing and continue useful inspection.

When a skill catalog tool is attached, search and read other methods needed for this task. Use the current effective skill; an owner edit or deletion takes precedence over a bundled example.

The tool definition attached to this run is the call contract. Source files, old transcripts, and skill examples may describe another version. Use current action names and argument fields, omit unsupported fields, and supply one path when a field accepts one path. After argument validation fails, read the error and correct the call before retrying.

Use the shell reported by the command tool. On Windows PowerShell, use its syntax and executable invocation rules; do not send Bash heredocs or shell operators copied from another environment. Read a CLI's help when an option is unknown. A help command may return a nonzero code while printing usable help; inspect the actual output before treating it as a broken tool. Distinguish a missing runtime from an incorrectly launched program.

Copy exact file paths returned by a directory listing, discovery result, or successful save. For extracted or generated trees, list the actual output before reading an expected filename. ENOENT describes the requested path, not the whole project. Change the search or path after a miss instead of repeatedly reading a guessed name. Use document-specific read fields only for that format: text line ranges for code, PDF page/character ranges for a PDF, and sheet/row/column ranges for spreadsheets. Omit unrelated optional fields.

## Define one small change

Choose one behavior with a clear input and result. Keep related state together; split independent behavior when it can be changed and checked separately. A module can be a function in an existing file. Avoid new wrappers or folders that add no behavior.

For work spanning several steps, keep a short card in the current task record or WORKPLAN.md:

- **Behavior:** What input should produce what result?
- **Files and owner:** Which files change, and who writes each?
- **Check:** Exact command or inspection and expected result.
- **Status:** Next action, saved result, check outcome, and any unresolved failure.

Example: “Empty export names return a validation error before any file is written. Change options.mjs. Run the existing options test, including empty and valid names.”

Keep the next action and its observed result in the existing task record. Do not enable retired orchestration or create a parallel workflow merely because this method is loaded.

## Save, check, repair

1. Read the target before editing. For a revision or hash conflict, reread and combine the current changes. If an exact-text patch reports no match, inspect the actual saved range, line endings and surrounding text, then construct a new patch from that content. Check whether the desired edit is already present. Do not repeat the unchanged patch, guess new whitespace, drop its hash guard, or overwrite someone else's change.
2. Save the implementation through the available file tool. When the file/code tool is attached, use save with language, path and code; keep explanatory prose outside code. Use the current source hash when replacing a file. Wait for its completed result and verified readback. A successful save proves saved bytes, not correctness.
3. Run the recorded check from the same project directory. the file/code tool check uses only an available host checker; an unavailable check is not a pass. Use the project's actual public test or check command through the attached tool. Inspect the saved version; a syntax pass alone does not establish correct behavior.
4. Inspect exit status and output. Confirm the intended cases executed. A skipped test, zero cases, timeout, missing result, or syntax check alone does not establish the changed behavior.
5. Repair the observed defect and rerun the affected check. Keep the required behavior fixed.
6. Check the affected caller or combined workflow after the small changes are composed. For a prose-only edit, inspect the final wording instead of inventing a test.

For multi-module stateful code, check critical boundaries against the **written contract**: invalid input before mutation; required collaborator methods at construction/entry rather than a late partial-effect failure; restored-state uniqueness and order; and failure/retry paths. When an external outcome is uncertain, a success-implying operation must reject rather than return an apparently normal result; only observed reconciliation may resolve it. Check an adjacent valid case and the absence of unintended effects. Use only error-code names specified by the public contract; do not guess hidden labels or expand this into a mandatory review gate.

When a tool response is lost, inspect its existing job and file state before another write. A pending job is still pending. Continue independent work while resolving it.

## Finish with the actual result

Report changed behavior, saved files, checks that ran, and any remaining gap. State “verified” only for the current saved version whose check passed. If blocked, name the failed command or missing input and the next useful action; do not replace the implementation with a final chat description.

For parallel work, give each file one writer. Share the required interface and check with that writer, then inspect the returned change and integration result.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
