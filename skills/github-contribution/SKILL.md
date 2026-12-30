---
name: github-contribution
description: >-
  Use when you need to use GitHub CLI for repository discovery,
  authentication, forks, branches, commits, pushes and pull requests. Resume
  prepared contributions after sign-in and verify publication instead of
  repeating handoffs.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: engineering
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-github-contribution"
  source_revision: "github-contribution-20261130"
---
# Contribute through GitHub CLI

Use when discovering a GitHub repository, preparing or publishing a pull request, pushing a branch, checking GitHub CLI authentication, or continuing that work after sign-in.

## Establish the available route

Use the attached command tool from the actual project directory. Check `gh --version` and `gh api --hostname github.com user --jq .login` to establish CLI availability and the account accepted by GitHub. A browser session, Codex sign-in, or old failed attempt does not establish current CLI authentication. If `gh` is not on PATH, inspect its installed location before concluding the capability is absent.

Distinguish a missing executable, authentication rejection, network timeout, and repository permission failure. An unavailable check is not proof that the user is signed out. Never print tokens or use `gh auth token` or `--show-token` for diagnosis. Existing GH_TOKEN or GITHUB_TOKEN values can override saved CLI credentials; inspect presence without exposing values when the active account is unexpected.

If sign-in is genuinely required, point to **Config → GitHub** and give the exact command `gh auth login --hostname github.com --git-protocol https --web`. After sign-in, `gh auth setup-git --hostname github.com` configures Git's credential helper when needed. Preserve the prepared change while that human step is pending. Do independent preparation that remains useful; do not spend repeated Goal turns producing the same handoff or polling unchanged authentication.

When the user reports being signed in, verify the account again and reassess the current route. Earlier conclusions about missing credentials, inability to fork, or inability to push may no longer apply. Continue the already authorized task without asking for the same permission again.

## Prepare the contribution

1. Resolve the intended upstream repository, default branch, current issues or contribution guidance, and local checkout. If repository choice is delegated, select a concrete useful change within scope; do not substitute the user's own repository for a requested outside project.
2. Read repository instructions and the relevant source. Inspect `git status`, remotes, and the branch before editing. Preserve unrelated work and use a separate branch or worktree where needed.
3. Make the smallest complete change and run the relevant existing check. Inspect the final diff. A local commit or passing test is preparation, not a published pull request.
4. Check the authenticated account's actual repository access. A contribution to another owner's repository normally uses a fork and branch. Read existing fork/remotes first, then create or reuse the needed fork, push the reviewed branch, and verify the remote commit. The user's request to publish a contribution covers these necessary steps unless they limited the task to preparation.
5. Save the exact pull-request body in a local UTF-8 file. Use `gh pr create` with explicit upstream repository, base and head, title, and `--body-file` to avoid multiline shell-quoting damage and interactive defaults. Honor requested draft or review-before-publish limits. Do not merge merely because creating the PR was authorized.

Build options from the installed CLI's help when uncertain. Do not assume the browser is the only available publication route. Use a supported browser path when the CLI cannot complete the authorized action, keeping the same intended repository and change.

## Verify publication and resume precisely

Read the resulting PR through GitHub and compare its URL, upstream/base branch, head repository/branch and commit, changed files, title and body with the intended change. A push receipt, prepared link, draft body, or agent summary alone is not a created PR.

After a timeout or nonzero exit during fork, push or PR creation, inspect the remote fork, branch and existing PR before repeating the action. A command can report an error after an external effect occurred. Resume from the first unmet step and report the actual verification evidence.

## Every goal turn

Read the last observed repository, branch, commit, PR state and blocker. If authentication or another prerequisite changed, recheck it and take the next available action. If the same human prerequisite remains unchanged, retain that one actionable handoff and use the host's supported wait or pause path; do not manufacture progress by rewriting the handoff. Continue independent work when it advances the authorized objective.

References: [authentication](https://cli.github.com/manual/gh_auth_login), [Git credentials](https://cli.github.com/manual/gh_auth_setup-git), [forks](https://cli.github.com/manual/gh_repo_fork), [pull requests](https://cli.github.com/manual/gh_pr_create).

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
