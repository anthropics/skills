#!/usr/bin/env python3
"""Find code that is likely to lose or invent money.

Usage:
  python scan_money.py src/
  python scan_money.py src/ --json

FIX     floating-point storage or parsing of an amount
REVIEW  correct only for some currencies or some values

A line is checked only if it names something that looks like money (price, amount,
total, fee, ...). Put "money-ignore" in a comment on a line to skip it.
Exit status: 0 no FIX findings, 1 FIX findings, 2 usage error.

This is a line-based heuristic, not a type checker.
"""

import argparse
import json
import os
import re
import sys

EXTENSIONS = {".js", ".jsx", ".ts", ".tsx", ".mjs", ".cjs", ".vue", ".svelte", ".py", ".rb", ".php",
              ".java", ".kt", ".swift", ".go", ".cs", ".sql", ".prisma"}
SKIP_DIRS = {"node_modules", ".git", "dist", "build", ".next", "coverage", "vendor", "Pods", "venv", ".venv"}

TERMS = set("price amount total subtotal fee cost balance tax vat discount refund payout salary "
            "premium commission invoice charge payment revenue deposit".split())
# In a chain such as price.min_quantity only the last name counts, unless it is a method or "value".
IDENTIFIER = re.compile(r"[A-Za-z_]\w*\b(?!\??\.(?!value\b)\w+\b(?!\())")
WORD = re.compile(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+")
# Names that contain a money word but hold a count, label or identifier.
NOT_MONEY = re.compile(r"(?i)(?:count|pages?|items?|rows?|id|ids|type|status|date|name|label|method|rate|percent|pct)$"
                       r"|^total_?(?:count|pages?|items?|rows?|results?|users?|time)")

RULES = [
    ("FIX", re.compile(r"\b(?:FLOAT|REAL|DOUBLE(?:\s+PRECISION)?)\b", re.I), {".sql"},
     "store as integer minor units or DECIMAL, not a floating-point column"),
    ("FIX", re.compile(r"\bFloat\b"), {".prisma"},
     "use Int/BigInt minor units or Decimal"),
    ("FIX", re.compile(r"\b(?:FloatField|Float\s*\(|Column\(\s*Float)|:\s*float\b"), {".py"},
     "use Decimal or integer minor units"),
    ("FIX", re.compile(r"(?<![\w.])float\("), {".py"},
     "use Decimal(str) or integer minor units"),
    ("FIX", re.compile(r"\b(?:Number\.)?parseFloat\("), None,
     "parses to binary floating point and stops at a thousands separator"),
    ("FIX", re.compile(r"\bfloat(?:32|64)\b"), {".go"}, "use integer minor units or a decimal type"),
    ("FIX", re.compile(r"\b(?:double|float|Double|Float)\b"), {".java", ".kt", ".swift", ".cs"},
     "use the platform decimal type or integer minor units"),
    ("REVIEW", re.compile(r"(?<![\w*])\*\s*100(?:\.0+)?(?![\w.])"), None,
     "assumes 2 decimals; wrong for JPY (0) and KWD (3)"),
    ("REVIEW", re.compile(r"(?:^|[\s(=,+*{-])[\w.\])]*[\w\])]\s*/\s*100(?:\.0+)?(?![\w./])"), None,
     "assumes 2 decimals; wrong for JPY (0) and KWD (3), or an unrounded percentage"),
    ("REVIEW", re.compile(r"\.toFixed\(\s*\d*\s*\)"), None,
     "rounds the binary value and assumes a fixed number of decimals"),
]


def names_money(line):
    """True if an identifier contains a money word: unitPrice, unit_price, PRICE."""
    for m in IDENTIFIER.finditer(line):
        words = {w.lower() for w in WORD.findall(m[0])}
        if (words & TERMS or {w.rstrip("s") for w in words} & TERMS) and not NOT_MONEY.search(m[0]):
            return True
    return False


def scan_text(text, ext):
    """Return (line, level, code, advice) tuples for one file."""
    blank = lambda m: re.sub(r"[^\n]", " ", m[0])
    source = re.sub(r"/\*.*?\*/", blank, text, flags=re.S)
    source = re.sub(r"(?m)^\s*(?://|--|#(?!\[)).*$", blank, source)
    originals = text.split("\n")
    found = []
    for n, line in enumerate(source.split("\n"), 1):
        if "money-ignore" in originals[n - 1] or not names_money(line):
            continue
        for level, pattern, only, advice in RULES:
            if (only is None or ext in only) and pattern.search(line):
                found.append((n, level, line.strip()[:120], advice))
    return found


def files_in(paths):
    for path in paths:
        if os.path.isfile(path):
            yield path
            continue
        for root, dirs, names in os.walk(path):
            dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
            for name in sorted(names):
                if os.path.splitext(name)[1] in EXTENSIONS and ".min." not in name:
                    yield os.path.join(root, name)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("paths", nargs="+", help="files or directories")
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
        for line, level, code, advice in scan_text(text, os.path.splitext(path)[1]):
            results.append({"file": path, "line": line, "level": level, "code": code, "advice": advice})

    fixes = sum(r["level"] == "FIX" for r in results)
    if args.json:
        print(json.dumps({"files": count, "findings": results}, indent=2, ensure_ascii=False))
    else:
        for r in results:
            print(f"{r['file']}:{r['line']}: {r['level']:<6} {r['code']}\n    {r['advice']}")
        print(f"\n{count} files scanned: {fixes} to fix, {len(results) - fixes} to review")
    sys.exit(1 if fixes else 0)


if __name__ == "__main__":
    main()
