#!/usr/bin/env python3
"""Check whether a React Native / Expo change can ship over the air.

Usage:
  python check_ota.py <base>                 base commit to working tree
  python check_ota.py <base> --head <ref>
  python check_ota.py <base> --project apps/mobile --json

<base> must be the commit the installed store build was made from, NOT the main
branch and NOT the last update. Native changes since that build still matter.

Exit status: 0 no native change found, 1 new build needed, 2 error, 3 review needed.

These are path and config heuristics. @expo/fingerprint is the authority.
"""

import argparse
import json
import os
import re
import subprocess
import sys

BUILD, REVIEW, OTA, OTHER = "BUILD", "REVIEW", "OTA", "OTHER"

NATIVE_SOURCE = re.compile(r"\.(swift|kt|java|m|mm|h|c|cc|cpp|podspec|gradle|gradle\.kts|entitlements|pbxproj)$")
LOCKFILES = {"package-lock.json", "yarn.lock", "pnpm-lock.yaml", "bun.lock", "bun.lockb"}
DYNAMIC_CONFIG = {"app.config.js", "app.config.ts", "app.config.mjs", "app.config.cjs"}
TEST_OR_DOC = re.compile(r"(^|/)(__tests__|__mocks__|e2e|docs|\.github)/|\.(test|spec)\.[jt]sx?$|\.mdx?$")
OTA_FILE = re.compile(r"\.(jsx?|tsx?|mjs|cjs|json|png|jpe?g|gif|webp|svg|ttf|otf|mp3|mp4|lottie|css|graphql)$")
NATIVE_MARKERS = ("ios", "android", "expo-module.config.json", "react-native.config.js",
                  "app.plugin.js", "binding.gyp")
# App config keys JavaScript reads at runtime. Every other key can feed the native project.
JS_ONLY_KEYS = {"extra", "description", "githubUrl"}
PROJECT_KEYS = {"owner", "slug"}


class GitError(Exception):
    pass


def git(project, *args):
    p = subprocess.run(["git", "-C", project, *args], capture_output=True)
    if p.returncode:
        raise GitError(p.stderr.decode(errors="replace").strip())
    return p.stdout.decode(errors="replace")


def read_json(project, ref, name):
    """Parse a project file at a commit, or in the working tree when ref is None."""
    try:
        if ref:
            text = git(project, "show", f"{ref}:./{name}")
        else:
            with open(os.path.join(project, name), encoding="utf-8") as fh:
                text = fh.read()
    except (GitError, FileNotFoundError):
        return {}
    try:
        return json.loads(text)
    except ValueError as e:
        raise GitError(f"cannot parse {name} at {ref or 'working tree'}: {e}")


def changed_files(project, base, head):
    refs = [base, head] if head else [base]
    names = git(project, "diff", "--name-only", "--no-renames", "--relative", "-z", *refs, "--").split("\0")
    if not head:
        names += git(project, "ls-files", "--others", "--exclude-standard", "-z").split("\0")
    everything = git(project, "diff", "--name-only", "--no-renames", "-z", *refs, "--").split("\0")
    prefix = git(project, "rev-parse", "--show-prefix").strip()
    outside = [n for n in everything if n and not n.startswith(prefix)]
    return sorted({n for n in names if n}), outside


def classify_path(path):
    """Return (level, reason) for a changed file, not counting package.json and app.json."""
    name = os.path.basename(path)
    if TEST_OR_DOC.search(path):
        return OTHER, "test or documentation"
    if path.startswith(("ios/", "android/")) or NATIVE_SOURCE.search(path):
        return BUILD, "native project or source file"
    if name in DYNAMIC_CONFIG:
        return REVIEW, "dynamic app config; compare its evaluated output"
    if path.startswith("patches/") or path.startswith(".yarn/patches/"):
        return REVIEW, "dependency patch; may touch native code"
    if path.startswith("plugins/") or name in {"app.plugin.js", "expo-module.config.json", "react-native.config.js"}:
        return REVIEW, "config plugin or autolinking; can change the native project"
    if name in LOCKFILES:
        return REVIEW, "lockfile; an indirect native dependency may have moved"
    if name == "eas.json":
        return REVIEW, "build profile or environment may have changed"
    if name.startswith(".env"):
        return REVIEW, "environment values may be inlined or used by the native build"
    if OTA_FILE.search(path):
        return OTA, "JavaScript or asset"
    return OTHER, "not recognised as app code"


def is_native_package(project, name):
    """True, False, or None when the package is not installed."""
    folder = project = os.path.abspath(project)
    while True:
        root = os.path.join(folder, "node_modules", *name.split("/"))
        if os.path.isdir(root):
            entries = os.listdir(root)
            return any(e in NATIVE_MARKERS or e.endswith(".podspec") for e in entries)
        parent = os.path.dirname(folder)
        if parent == folder:
            return None
        folder = parent


def compare_dependencies(project, old, new):
    before, after = old.get("dependencies", {}), new.get("dependencies", {})
    for name in sorted(set(before) | set(after)):
        if before.get(name) == after.get(name):
            continue
        change = f"{name} {before.get(name, '(none)')} -> {after.get(name, '(removed)')}"
        if name in ("expo", "react-native"):
            yield BUILD, change, "SDK or framework version"
            continue
        native = is_native_package(project, name)
        if native:
            yield BUILD, change, "package contains native code"
        elif native is None:
            yield REVIEW, change, "not installed, so native code could not be checked"
        else:
            yield OTA, change, "no native code found in the package"


def compare_app_config(old, new):
    old, new = old.get("expo", old), new.get("expo", new)
    for key in sorted(set(old) | set(new)):
        if old.get(key) == new.get(key) or key in ("version", "runtimeVersion"):
            continue
        if key in JS_ONLY_KEYS:
            yield OTA, f"app.json: {key}", "read by JavaScript or tooling"
        elif key in PROJECT_KEYS:
            yield REVIEW, f"app.json: {key}", "identifies the EAS project; check the update goes to the right one"
        else:
            yield BUILD, f"app.json: {key}", "can be compiled into the native app"


def runtime_version(config, platform):
    """Describe the runtime version as a comparable string."""
    expo = config.get("expo", config)
    section = expo.get(platform, {})
    rv = section.get("runtimeVersion", expo.get("runtimeVersion"))
    if not isinstance(rv, dict):
        return rv
    policy, version = rv.get("policy"), section.get("version", expo.get("version"))
    if policy == "appVersion":
        return f"appVersion:{version}"
    if policy == "nativeVersion":
        number = section.get("buildNumber" if platform == "ios" else "versionCode")
        return f"nativeVersion:{version}({number})"
    if policy == "sdkVersion":
        return f"sdkVersion:{expo.get('sdkVersion')}"
    return policy


def check(project, base, head=None):
    git(project, "rev-parse", "--verify", "--quiet", f"{base}^{{commit}}")
    if head:
        git(project, "rev-parse", "--verify", "--quiet", f"{head}^{{commit}}")
    files, outside = changed_files(project, base, head)
    findings = []
    for path in files:
        if path not in ("package.json", "app.json"):
            level, why = classify_path(path)
            findings.append((level, path, why))
    findings += compare_dependencies(project, read_json(project, base, "package.json"),
                                     read_json(project, head, "package.json"))
    old_config, new_config = read_json(project, base, "app.json"), read_json(project, head, "app.json")
    findings += compare_app_config(old_config, new_config)
    if outside:
        findings.append((REVIEW, f"{len(outside)} changed file(s) outside {project}",
                         "check shared packages and a root lockfile, e.g. " + outside[0]))

    levels = {f[0] for f in findings}
    verdict = BUILD if BUILD in levels else REVIEW if REVIEW in levels else "NO_NATIVE_CHANGE"

    warnings = []
    for platform in ("ios", "android"):
        old, new = runtime_version(old_config, platform), runtime_version(new_config, platform)
        if new is None:
            warnings.append(f"{platform}: no runtimeVersion in app.json; check the dynamic config or native project")
        elif new == "fingerprint":
            continue
        elif verdict == BUILD and old == new:
            warnings.append(f"{platform}: native change found but the runtime version is still {new}. "
                            "Installed builds would accept this update. Change it before publishing.")
        elif verdict != BUILD and old != new:
            warnings.append(f"{platform}: runtime version changed from {old} to {new}, "
                            "so installed builds will not receive this update.")
    return {"verdict": verdict, "warnings": warnings,
            "findings": [dict(zip(("level", "what", "why"), f)) for f in findings]}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("base", help="commit the installed store build was made from")
    ap.add_argument("--head", help="commit to publish (default: working tree)")
    ap.add_argument("--project", default=".", help="folder containing app.json")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    for ref in (args.base, args.head):
        if ref and ref.startswith("-"):
            ap.error(f"invalid commit: {ref}")
    try:
        result = check(args.project, args.base, args.head)
    except GitError as e:
        print(f"error: {e or 'unknown commit'}", file=sys.stderr)
        sys.exit(2)

    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print({BUILD: "NEW BUILD NEEDED", REVIEW: "REVIEW NEEDED"}.get(
            result["verdict"], "NO NATIVE CHANGE FOUND"))
        for level in (BUILD, REVIEW):
            for f in result["findings"]:
                if f["level"] == level:
                    print(f"  {level:<6} {f['what']}  ({f['why']})")
        safe = sum(f["level"] == OTA for f in result["findings"])
        print(f"  {safe} JavaScript or asset change(s)")
        for w in result["warnings"]:
            print(f"  WARNING {w}")
    sys.exit({BUILD: 1, REVIEW: 3}.get(result["verdict"], 0))


if __name__ == "__main__":
    main()
