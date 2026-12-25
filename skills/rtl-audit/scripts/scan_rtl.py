#!/usr/bin/env python3
"""Find code that is likely to break when a UI is shown right-to-left.

Usage:
  python scan_rtl.py src/
  python scan_rtl.py src/ --json
  python scan_rtl.py mobile/ --platform native

FIX     a physical direction with a logical equivalent
REVIEW  needs a person to decide (icons, transforms, gradients, missing dir)

Put "rtl-ignore" in a comment on a line to skip it.
Exit status: 0 no FIX findings, 1 FIX findings, 2 usage error.

This is a line-based heuristic, not a parser. It does not see styles built at
runtime, and it ignores a bare `left:` or `right:` key in JavaScript objects
because those are often coordinates rather than styles.
"""

import argparse
import json
import os
import re
import sys

STYLE_EXT = {".css", ".scss", ".less"}
MARKUP_EXT = {".html", ".htm", ".vue", ".svelte", ".astro"}
SCRIPT_EXT = {".js", ".jsx", ".ts", ".tsx"}
SKIP_DIRS = {"node_modules", ".git", "dist", "build", ".next", "coverage", "vendor", "Pods"}

SIDE = {"left": "start", "right": "end"}
CORNER = {"top-left": "start-start", "top-right": "start-end",
          "bottom-left": "end-start", "bottom-right": "end-end"}

CSS_FIX = [
    (re.compile(r"(?<![\w-])(margin|padding)-(left|right)\s*:"),
     lambda m: f"{m[1]}-inline-{SIDE[m[2]]}"),
    (re.compile(r"(?<![\w-])border-(left|right)(-(?:width|style|color))?\s*:"),
     lambda m: f"border-inline-{SIDE[m[1]]}{m[2] or ''}"),
    (re.compile(r"(?<![\w-])border-(top-left|top-right|bottom-left|bottom-right)-radius\s*:"),
     lambda m: f"border-{CORNER[m[1]]}-radius"),
    # 50% is skipped: centering with translate(-50%) is already symmetric.
    (re.compile(r"(?<![\w$@-])(left|right)\s*:(?!\s*50%)"),
     lambda m: f"inset-inline-{SIDE[m[1]]}"),
    (re.compile(r"(?<![\w-])(float|clear)\s*:\s*(left|right)\b"),
     lambda m: f"{m[1]}: inline-{SIDE[m[2]]}"),
    (re.compile(r"(?<![\w-])text-align\s*:\s*(left|right)\b"),
     lambda m: f"text-align: {SIDE[m[1]]}"),
]
CSS_REVIEW = [
    (re.compile(r"translate(?:X|3d)?\(\s*-?[\d.]*[1-9]"), "horizontal transform may need its sign reversed"),
    (re.compile(r"gradient\(\s*to\s+(?:left|right)\b"), "gradient direction is physical"),
    (re.compile(r"background-position(?:-x)?\s*:[^;]*\b(?:left|right)\b"), "background position is physical"),
    (re.compile(r"(?<![\w-])direction\s*:\s*(?:rtl|ltr)\b"), "set direction with the HTML dir attribute, not CSS"),
]
SHORTHAND = re.compile(r"(?<![\w-])(margin|padding)\s*:\s*([^;{}()]+)")

TW_CLASS = re.compile(
    r"(?<![\w-])((?:[\w@/-]*(?:\[[^\]\s]*\])?:)*)(-?)"
    r"(ml|mr|pl|pr|left|right|border-l|border-r|rounded-tl|rounded-tr|rounded-bl|rounded-br|"
    r"rounded-l|rounded-r|scroll-ml|scroll-mr|scroll-pl|scroll-pr|text-left|text-right|"
    r"float-left|float-right|clear-left|clear-right)"
    r"(-(?:\[[^\]\s]+\]|[\w./]+))?(?=[\s\"'`]|$)")
TW_LOGICAL = {
    "ml": "ms", "mr": "me", "pl": "ps", "pr": "pe", "left": "inset-s", "right": "inset-e",
    "border-l": "border-s", "border-r": "border-e", "rounded-l": "rounded-s", "rounded-r": "rounded-e",
    "rounded-tl": "rounded-ss", "rounded-tr": "rounded-se", "rounded-bl": "rounded-es",
    "rounded-br": "rounded-ee", "scroll-ml": "scroll-ms", "scroll-mr": "scroll-me",
    "scroll-pl": "scroll-ps", "scroll-pr": "scroll-pe", "text-left": "text-start",
    "text-right": "text-end", "float-left": "float-start", "float-right": "float-end",
    "clear-left": "clear-start", "clear-right": "clear-end"}
TW_BARE = {"border-l", "border-r", "rounded-l", "rounded-r", "rounded-tl", "rounded-tr", "rounded-bl",
           "rounded-br", "text-left", "text-right", "float-left", "float-right", "clear-left", "clear-right"}
CLASS_CONTEXT = re.compile(r"class(?:Name|List)?\b|\b(?:cn|clsx|cva|twMerge|tw)\b|^\s*[\"'`][^\"'`]*[\"'`],?\s*$|@apply")

JS_FIX = [
    (re.compile(r"\b(margin|padding)(Left|Right)\s*:"),
     lambda m: f"{m[1]}Inline{SIDE[m[2].lower()].title()}"),
    (re.compile(r"\bborder(Left|Right)(Width|Style|Color)?\s*:"),
     lambda m: f"borderInline{SIDE[m[1].lower()].title()}{m[2] or ''}"),
    (re.compile(r"\btextAlign\s*:\s*[\"'](left|right)[\"']"),
     lambda m: f"textAlign: '{SIDE[m[1]]}'"),
]
JS_REVIEW = [
    (re.compile(r"\btranslateX\b"), "horizontal transform may need its sign reversed"),
    (re.compile(r"\bforceRTL\(\s*true\s*\)"), "forceRTL is for development and only applies after a restart"),
    (re.compile(r"\bswapLeftAndRightInRTL\(\s*false\s*\)"),
     "left/right styles no longer swap; use start/end styles everywhere"),
]
ICON = re.compile(r"<\w*(?:Arrow|Chevron|Caret)\w*(?:Left|Right|Back|Forward)\w*"
                  r"|[\"'\s](?:[\w-]*(?:arrow|chevron|caret)-(?:left|right|back|forward)[\w-]*)[\"'\s]")
DIRECTION_AWARE = re.compile(r"isRTL|\brtl:|\bltr:|scaleX")
HTML_TAG = re.compile(r"<html\b[^>]*>", re.I)


def blank(text):
    """Remove text but keep newlines, so line numbers stay correct."""
    return re.sub(r"[^\n]", " ", text)


def directional_blocks(css):
    """Blank out rules that already target one direction, such as [dir="rtl"] .x {}."""
    out, stack, start = [], [], 0
    for i, ch in enumerate(css):
        if ch in "{};":
            part = css[start:i + 1]
            inside = any(stack)
            if ch == "{":
                stack.append(bool(re.search(r"\[dir\b|:dir\(", part)))
            out.append(blank(part) if inside or (stack and stack[-1]) else part)
            if ch == "}" and stack:
                stack.pop()
            start = i + 1
    return "".join(out) + css[start:]


def scan_css(css, first_line=1):
    css = re.sub(r"/\*.*?\*/", lambda m: blank(m[0]), css, flags=re.S)
    css = re.sub(r"(?m)^\s*//.*$", lambda m: blank(m[0]), css)
    for n, line in enumerate(directional_blocks(css).split("\n"), first_line):
        for pattern, suggest in CSS_FIX:
            for m in pattern.finditer(line):
                yield n, "FIX", m[0].strip(), "use " + suggest(m)
        for pattern, why in CSS_REVIEW:
            for m in pattern.finditer(line):
                yield n, "REVIEW", m[0].strip(), why
        for m in SHORTHAND.finditer(line):
            v = m[2].replace("!important", "").split()
            if len(v) == 4 and v[1] != v[3]:
                yield n, "FIX", m[0].strip(), f"left and right differ; use {m[1]}-block and {m[1]}-inline"


def scan_code(text, native):
    for n, line in enumerate(text.split("\n"), 1):
        if CLASS_CONTEXT.search(line):
            for m in TW_CLASS.finditer(line):
                variants, sign, name, value = m.groups()
                if re.search(r"\b(?:rtl|ltr):", variants) or (not value and name not in TW_BARE):
                    continue
                if name in SIDE and value in ("-1/2", "-[50%]"):  # centering, as in the CSS rule
                    continue
                new = f"{variants}{sign}{TW_LOGICAL[name]}{value or ''}"
                older = " (start-*/end-* before Tailwind 4.2)" if name in SIDE else ""
                yield n, "FIX", m[0].strip(), f"use {new}{older}"
        if not native:
            for pattern, suggest in JS_FIX:
                for m in pattern.finditer(line):
                    yield n, "FIX", m[0].strip(), "use " + suggest(m)
        for pattern, why in JS_REVIEW:
            for m in pattern.finditer(line):
                yield n, "REVIEW", m[0].strip(), why
        if not DIRECTION_AWARE.search(line):
            for m in ICON.finditer(line):
                yield n, "REVIEW", m[0].strip(" \"'<"), "directional icon; mirror it if it means back or forward"


def scan_text(text, ext, platform="auto"):
    """Return sorted (line, level, code, advice) tuples for one file."""
    found = set()
    if ext in STYLE_EXT:
        found.update(scan_css(text))
        found.update(f for f in scan_code(text, True) if "@apply" in text.split("\n")[f[0] - 1])
    else:
        code = text
        if ext in MARKUP_EXT:
            code = re.sub(r"<!--.*?-->", lambda m: blank(m[0]), code, flags=re.S)
            for m in HTML_TAG.finditer(code):
                if not re.search(r"\bdir\s*=", m[0], re.I):
                    found.add((code.count("\n", 0, m.start()) + 1, "REVIEW", "<html>", "no dir attribute"))
            for m in re.finditer(r"<style\b[^>]*>(.*?)</style>", code, re.S | re.I):
                found.update(scan_css(m[1], code.count("\n", 0, m.start(1)) + 1))
            code = re.sub(r"(<style\b[^>]*>)(.*?)(</style>)",
                          lambda m: m[1] + blank(m[2]) + m[3], code, flags=re.S | re.I)
            for m in re.finditer(r"\bstyle\s*=\s*([\"'])(.*?)\1", code, re.S):
                found.update(scan_css(m[2], code.count("\n", 0, m.start(2)) + 1))
        else:
            code = re.sub(r"/\*.*?\*/", lambda m: blank(m[0]), code, flags=re.S)
            code = re.sub(r"(?m)^\s*//.*$", lambda m: blank(m[0]), code)
        native = platform == "native" or (
            platform == "auto" and bool(re.search(r"[\"']react-native[\"']", text)))
        found.update(scan_code(code, native))
    lines = text.split("\n")
    return sorted(f for f in found if "rtl-ignore" not in lines[f[0] - 1])


def files_in(paths):
    wanted = STYLE_EXT | MARKUP_EXT | SCRIPT_EXT
    for path in paths:
        if os.path.isfile(path):
            yield path
            continue
        for root, dirs, names in os.walk(path):
            dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
            for name in sorted(names):
                if os.path.splitext(name)[1] in wanted and ".min." not in name:
                    yield os.path.join(root, name)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("paths", nargs="+", help="files or directories")
    ap.add_argument("--platform", choices=["auto", "web", "native"], default="auto",
                    help="auto treats a file that imports react-native as native")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    for path in args.paths:
        if not os.path.exists(path):
            ap.error(f"no such path: {path}")

    results, count = [], 0
    for path in files_in(args.paths):
        count += 1
        with open(path, encoding="utf-8", errors="replace") as fh:
            text = fh.read()
        for line, level, code, advice in scan_text(text, os.path.splitext(path)[1], args.platform):
            results.append({"file": path, "line": line, "level": level, "code": code, "advice": advice})

    fixes = sum(r["level"] == "FIX" for r in results)
    if args.json:
        print(json.dumps({"files": count, "findings": results}, indent=2, ensure_ascii=False))
    else:
        for r in results:
            print(f"{r['file']}:{r['line']}: {r['level']:<6} {r['code']}  ->  {r['advice']}")
        print(f"\n{count} files scanned: {fixes} to fix, {len(results) - fixes} to review")
    sys.exit(1 if fixes else 0)


if __name__ == "__main__":
    main()
