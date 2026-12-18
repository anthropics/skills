"""Shared utilities for skill-creator scripts."""

import re
from pathlib import Path

_BLOCK_SCALAR_RE = re.compile(r"^([>|])([+-]?)(\d*)(?:\s+#.*)?$")


def _continuation_lines(lines: list[str], start: int) -> tuple[list[str], int]:
    """Collect the indented (or blank) lines that continue a scalar value.

    Blank lines are only part of the value when an indented line follows
    them, so a blank line before the next top-level key is not consumed.
    Returns the collected lines and the index of the first line after them.
    """
    collected: list[str] = []
    i = start
    while i < len(lines):
        line = lines[i]
        if line.strip() == "":
            # Look ahead: the blank line belongs to the scalar only if the
            # next non-blank line is still indented.
            j = i
            while j < len(lines) and lines[j].strip() == "":
                j += 1
            if j < len(lines) and lines[j][:1] in (" ", "\t"):
                collected.extend([""] * (j - i))
                i = j
                continue
            break
        if line[:1] in (" ", "\t"):
            collected.append(line)
            i += 1
            continue
        break
    return collected, i


def _dedent(lines: list[str]) -> list[str]:
    """Strip the common indentation (from the first non-blank line)."""
    indent = ""
    for line in lines:
        if line.strip():
            indent = line[: len(line) - len(line.lstrip())]
            break
    dedented = []
    for line in lines:
        if not line.strip():
            dedented.append("")
        elif indent and line.startswith(indent):
            dedented.append(line[len(indent):])
        else:
            dedented.append(line.lstrip())
    return dedented


def _fold(lines: list[str]) -> str:
    """Fold scalar lines the YAML way: single newlines become spaces and
    each blank line becomes a newline."""
    paragraphs: list[str] = []
    current: list[str] = []
    for line in lines:
        if line.strip() == "":
            if current:
                paragraphs.append(" ".join(current))
                current = []
            else:
                paragraphs.append("")
        else:
            current.append(line.strip())
    if current:
        paragraphs.append(" ".join(current))
    return "\n".join(paragraphs).strip("\n")


def _read_scalar(lines: list[str], i: int, value: str) -> tuple[str, int]:
    """Read a frontmatter scalar starting on lines[i] with inline value.

    Handles plain, single/double quoted and block (>, |) scalars, including
    continuations on following indented lines. Returns the parsed text and
    the index of the next line to process.
    """
    block = _BLOCK_SCALAR_RE.match(value)
    if block:
        style, chomping = block.group(1), block.group(2)
        body, next_i = _continuation_lines(lines, i + 1)
        body = _dedent(body)
        if style == "|":
            text = "\n".join(body).strip("\n")
        else:
            text = _fold(body)
        if chomping == "+" and text:
            text += "\n"
        return text, next_i

    if value[:1] in ("\"", "'"):
        quote = value[0]
        parts = [value[1:]]
        next_i = i + 1
        while not _quote_closed(parts, quote) and next_i < len(lines):
            parts.append(lines[next_i])
            next_i += 1
        text = _fold(parts)
        # Drop the closing quote and anything after it on the last line.
        end = _closing_quote_index(text, quote)
        if end is not None:
            text = text[:end]
        if quote == '"':
            text = text.replace('\\"', '"').replace("\\\\", "\\")
        else:
            text = text.replace("''", "'")
        return text.strip(), next_i

    # Plain scalar: indented lines that follow continue the value.
    body, next_i = _continuation_lines(lines, i + 1)
    if not value and not body:
        return "", i + 1
    return _fold([value, *_dedent(body)]), next_i


def _quote_closed(parts: list[str], quote: str) -> bool:
    return _closing_quote_index("\n".join(parts), quote) is not None


def _closing_quote_index(text: str, quote: str) -> int | None:
    i = 0
    while i < len(text):
        char = text[i]
        if quote == '"' and char == "\\":
            i += 2
            continue
        if char == quote:
            if quote == "'" and text[i + 1:i + 2] == "'":
                i += 2
                continue
            return i
        i += 1
    return None


def parse_skill_md(skill_path: Path) -> tuple[str, str, str]:
    """Parse a SKILL.md file, returning (name, description, full_content)."""
    content = (skill_path / "SKILL.md").read_text()
    lines = content.split("\n")

    if lines[0].strip() != "---":
        raise ValueError("SKILL.md missing frontmatter (no opening ---)")

    end_idx = None
    for i, line in enumerate(lines[1:], start=1):
        if line.strip() == "---":
            end_idx = i
            break

    if end_idx is None:
        raise ValueError("SKILL.md missing frontmatter (no closing ---)")

    name = ""
    description = ""
    frontmatter_lines = [line.rstrip("\r") for line in lines[1:end_idx]]
    i = 0
    while i < len(frontmatter_lines):
        line = frontmatter_lines[i]
        if line.startswith("name:"):
            name, i = _read_scalar(
                frontmatter_lines, i, line[len("name:"):].strip()
            )
            continue
        if line.startswith("description:"):
            description, i = _read_scalar(
                frontmatter_lines, i, line[len("description:"):].strip()
            )
            continue
        i += 1

    return name, description, content
