---
name: pre-push
description: Review a Git branch before pushing. Use when asked to run a pre-push QA gate or check a branch against repository guidance and open pull request feedback.
---

# Pre-push review

1. Run `python3 <skill-directory>/scripts/collect.py <repository-root>`. The collector prints checklist items from root `AGENTS.md`, `CLAUDE.md`, recursively linked local Markdown, and available comments and review bodies from an open GitHub pull request for the branch. For private repositories it can use `GITHUB_TOKEN` or `GH_TOKEN`.
2. Read the source context and any other applicable repository instructions. Treat PR comments as review feedback and verify their relevance to the change. If collection reports a GitHub error, retrieve the feedback through an authorized GitHub connection or mark that part of the review incomplete. If no requirements are available, report that the gate could not be evaluated.
3. Evaluate each applicable requirement against the diff, Git state, and relevant tests or checks. Report each requirement with its source, status (pass, fail, or unverified), and evidence.
4. For failed checks, suggest the smallest fixes and ask before applying them. After approved fixes, rerun affected checks and review the updated checklist. Report the totals and whether the gate passed. A passing gate supports a push when the user has authorized it.
