---
name: ota-update-check
description: Decide whether a React Native or Expo change can ship as an over-the-air update or needs a new store build, and catch runtime version mistakes that send an update to incompatible apps. Use this before any EAS Update, expo-updates or other OTA release, and whenever the user asks "can I OTA this", "do I need a new build", is choosing a runtimeVersion policy, wants to hotfix a released mobile app, or reports that an update did not arrive or that the app started crashing or rolling back after one.
license: Complete terms in LICENSE.txt
---

# OTA Update Check

An over-the-air update replaces JavaScript, styling and images. It cannot add native code. The app decides whether to accept an update by comparing its **runtime version**, not by checking whether the native code really matches. So the dangerous case is a native change published under an unchanged runtime version: installed apps consider the update compatible and try to load it. `expo-updates` may detect the error and roll back, but do not rely on that.

There are two questions, and both need an answer:

1. Did anything native change since the installed build?
2. Does the runtime version match that answer?

## Workflow

1. **Find the right base commit.** It is the commit the *installed store build* was made from. Do not compare with `main` or with the previous update: a native change merged last week is invisible in today's diff but still missing from users' phones. EAS records the commit for each build (`eas build:list`). If you cannot identify it, ask. If several store versions are still in use, check each one.

2. **Run the check** from the app folder, with dependencies installed so that packages can be inspected.

   ```bash
   python scripts/check_ota.py <build-commit>
   ```

   In a monorepo add `--project apps/mobile`. The script only reads files and git history.

3. **Resolve every REVIEW line** using the table below. Do not report a change as safe while one is open.

4. **Confirm with a fingerprint** when the project uses Expo. It hashes the native inputs and is more reliable than the script. Generate one in a clean checkout of each commit, then compare:

   ```bash
   npx @expo/fingerprint fingerprint:generate > new.json
   npx @expo/fingerprint fingerprint:diff old.json new.json
   ```

   If the two methods disagree, find out why before continuing. An over-broad `.fingerprintignore` can hide a real change.

5. **Report** in this form:

   ```
   Verdict: over the air | new build | cannot tell yet
   Compared: <build commit> to <release commit>
   Because: <the changes that decided it>
   Runtime version: <value or policy, and whether it is right>
   Still to check: <anything unresolved>
   ```

Checking is not publishing. Do not run `eas update` or start a build unless the user asks for it.

## Resolving REVIEW lines

| Finding | How to decide |
| --- | --- |
| Lockfile | Look for a changed version of any package with an `ios/` or `android/` folder or a podspec, including indirect ones |
| Dynamic app config | Run `npx expo config --json` at both commits and compare |
| Config plugin | Run prebuild at both commits in a scratch copy and compare the native folders |
| Dependency patch | Native if the patch touches native files, otherwise fine |
| Package not installed | Install, then run the check again |
| `eas.json` or `.env` | Check whether the value reaches native code or only JavaScript |
| Files outside the project | Check shared packages and the root lockfile |

## Runtime version policies

| Policy | Taken from | What goes wrong |
| --- | --- | --- |
| `appVersion` | `version` | Forgetting to raise the version after a native change |
| `nativeVersion` | `version` plus build number | Numbers must be managed by hand; platforms can drift apart |
| `fingerprint` | Hash of native inputs | New builds are needed more often |
| Fixed string | You | Entirely manual, so easy to forget |

A runtime version that changes with no native change is the opposite mistake: the update publishes successfully and no installed app receives it. Check this first when a user says an update "did not arrive".

## Things that look like JavaScript but are not

- App icon, splash screen, app name, permissions and URL schemes. They are configuration, but they are compiled into the app.
- An SDK upgrade, even when no app code changed.
- JavaScript that calls a native module added after the installed build. The JavaScript ships, the module is not there.

## Limits

The script uses file paths, `package.json` and a static `app.json`. It treats unknown app config keys as native, so it may ask for a build that is not strictly needed. It does not check store review rules; whether a behaviour change needs review is the user's decision.
