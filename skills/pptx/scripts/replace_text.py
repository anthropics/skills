#!/usr/bin/env python3
"""Find and replace text in an existing .pptx while preserving run formatting.

PowerPoint splits visible text across many ``<a:r>`` runs, so a phrase like
"Q3 results" is often three runs with different formatting. Replacing whole
paragraph text with ``paragraph.text = ...`` collapses all formatting to the
first run's style. This script matches across a paragraph's consecutive runs
and edits only the characters that matched:

  - Text matched inside one run keeps that run's formatting.
  - Text spanning several runs keeps the formatting of the run where the match
    starts; matched characters in later runs are removed and their remaining
    text stays untouched.
  - Line breaks, fields (slide numbers, dates), charts, SmartArt and embedded
    objects split runs and are not modified.

Covers slide text frames (including grouped shapes), table cells, and speaker
notes. Use ``slide_text.py`` afterwards to confirm no stale text remains.

Usage:
    python replace_text.py deck.pptx --find "Q3" --replace "Q4"
    python replace_text.py deck.pptx --find "Q3" --replace "Q4" -o out.pptx
    python replace_text.py deck.pptx --find "Q(\\d)" --replace "FY\\1" --regex
    python replace_text.py deck.pptx --find "draft" --replace "final" --slides 2-4 --dry-run --json
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import tempfile
from collections import OrderedDict
from pathlib import Path

try:
    from pptx import Presentation
    from pptx.enum.shapes import MSO_SHAPE_TYPE
    from pptx.oxml.ns import qn
except ImportError as exc:  # pragma: no cover - dependency check
    sys.stderr.write(
        "Error: python-pptx is required (pip install python-pptx). "
        f"Import failed: {exc}\n"
    )
    raise SystemExit(1)

VALID_SCOPES = ("slides", "tables", "notes")


class ReplaceError(Exception):
    """User-facing error for invalid input, patterns, or slide selections."""


# ---------------------------------------------------------------------------
# Argument parsing helpers
# ---------------------------------------------------------------------------


def parse_slide_selection(spec: str, slide_count: int) -> set[int]:
    """Parse a 1-based inclusive slide selection ('1,3-5', '4-') into 0-based indices."""
    if not isinstance(spec, str) or not spec.strip():
        raise ReplaceError("--slides must not be empty")
    selected: set[int] = set()
    for raw_token in spec.split(","):
        token = raw_token.strip()
        if not token:
            raise ReplaceError(f"Invalid slide selection '{spec}': empty token")
        if "-" in token:
            start_text, _, end_text = token.partition("-")
            if "-" in end_text or not start_text.isdigit():
                raise ReplaceError(f"Invalid slide range '{token}': use e.g. 2-5 or 4-")
            start = int(start_text)
            if end_text == "":
                end = slide_count
            elif end_text.isdigit():
                end = int(end_text)
            else:
                raise ReplaceError(f"Invalid slide range '{token}'")
        else:
            if not token.isdigit():
                raise ReplaceError(f"Invalid slide number '{token}': slides are numbered from 1")
            start = end = int(token)
        if start < 1 or end < 1:
            raise ReplaceError(f"Invalid slide range '{token}': slides are numbered from 1")
        if start > end:
            raise ReplaceError(f"Invalid slide range '{token}': start is after end")
        if start > slide_count or end > slide_count:
            raise ReplaceError(
                f"Slide range '{token}' is out of bounds: deck has {slide_count} slide(s)"
            )
        selected.update(range(start - 1, end))
    return selected


def parse_scopes(spec: str) -> set[str]:
    """Parse a comma-separated --scope value into a subset of VALID_SCOPES."""
    scopes = {item.strip().lower() for item in spec.split(",") if item.strip()}
    if not scopes:
        raise ReplaceError("--scope must name at least one of: " + ", ".join(VALID_SCOPES))
    unknown = sorted(scopes - set(VALID_SCOPES))
    if unknown:
        raise ReplaceError(
            f"Unknown --scope value(s): {', '.join(unknown)}. Valid values: {', '.join(VALID_SCOPES)}"
        )
    return scopes


def compile_pattern(find: str, *, regex: bool, ignore_case: bool, replacement: str) -> re.Pattern:
    """Build the regex used for matching and validate regex/replacement syntax."""
    if find == "":
        raise ReplaceError("--find must not be empty")
    flags = re.IGNORECASE if ignore_case else 0
    try:
        pattern = re.compile(find if regex else re.escape(find), flags)
    except re.error as exc:
        raise ReplaceError(f"Invalid regular expression '{find}': {exc}") from exc
    if regex:
        # Surface bad backreferences/templates before modifying any slide.
        try:
            pattern.sub(replacement, "")
        except re.error as exc:
            raise ReplaceError(f"Invalid replacement template '{replacement}': {exc}") from exc
    return pattern


# ---------------------------------------------------------------------------
# Run-preserving replacement
# ---------------------------------------------------------------------------


def _iter_run_groups(paragraph):
    """Yield lists of consecutive ``_Run`` objects, split at breaks/fields."""
    runs_by_element = {run._r: run for run in paragraph.runs}
    group = []
    for child in paragraph._p:
        run = runs_by_element.get(child)
        if run is not None and child.tag == qn("a:r"):
            group.append(run)
        elif group:
            yield group
            group = []
    if group:
        yield group


def _apply_edits(text: str, edits: list[tuple[int, int, str]]) -> str:
    """Apply non-overlapping (start, end, replacement) edits to original text."""
    pieces: list[str] = []
    position = 0
    for start, end, replacement in sorted(edits, key=lambda item: (item[0], item[1])):
        if start < position:
            continue  # defensive: finditer matches never overlap
        pieces.append(text[position:start])
        pieces.append(replacement)
        position = end
    pieces.append(text[position:])
    return "".join(pieces)


def replace_in_runs(runs, pattern: re.Pattern, replacement: str, *, regex: bool) -> int:
    """Replace matches across consecutive runs, preserving run formatting.

    Returns the number of matches replaced.
    """
    runs = list(runs)
    if not runs:
        return 0
    texts = [run.text for run in runs]
    full_text = "".join(texts)
    if not full_text:
        return 0

    matches = list(pattern.finditer(full_text))
    if not matches:
        return 0

    bounds: list[tuple[int, int]] = []
    offset = 0
    for text in texts:
        bounds.append((offset, offset + len(text)))
        offset += len(text)

    def locate(character_index: int) -> tuple[int, int]:
        for index, (start, end) in enumerate(bounds):
            if start <= character_index < end:
                return index, character_index - start
        raise ReplaceError("Internal error: could not map match offset to a text run")

    edits: dict[int, list[tuple[int, int, str]]] = {}

    def add_edit(run_index: int, start: int, end: int, text: str) -> None:
        edits.setdefault(run_index, []).append((start, end, text))

    for match in matches:
        expanded = match.expand(replacement) if regex else replacement
        if match.start() == match.end():
            # Zero-width regex match (e.g. \\b or ^): insert into the run at that position.
            position = match.start()
            target_index = None
            local = 0
            if position == len(full_text):
                for index in range(len(runs) - 1, -1, -1):
                    if texts[index]:
                        target_index = index
                        local = len(texts[index])
                        break
            else:
                for index, (start, end) in enumerate(bounds):
                    if start <= position < end:
                        target_index = index
                        local = position - start
                        break
            if target_index is None:
                continue
            add_edit(target_index, local, local, expanded)
            continue

        start_index, local_start = locate(match.start())
        end_index, local_end = locate(match.end() - 1)
        if start_index == end_index:
            add_edit(start_index, local_start, local_end + 1, expanded)
        else:
            add_edit(start_index, local_start, len(texts[start_index]), expanded)
            for middle in range(start_index + 1, end_index):
                if texts[middle]:
                    add_edit(middle, 0, len(texts[middle]), "")
            add_edit(end_index, 0, local_end + 1, "")

    for run_index, run_edits in edits.items():
        original = texts[run_index]
        updated = _apply_edits(original, run_edits)
        if updated != original:
            runs[run_index].text = updated

    return len(matches)


# ---------------------------------------------------------------------------
# Deck traversal
# ---------------------------------------------------------------------------


def _iter_shape_targets(shapes):
    """Yield (text_frame, kind, location) for slide shapes, groups, and tables."""
    for shape in shapes:
        try:
            shape_type = shape.shape_type
        except Exception:
            shape_type = None
        if shape_type == MSO_SHAPE_TYPE.GROUP:
            try:
                yield from _iter_shape_targets(shape.shapes)
            except Exception:
                pass
            continue

        try:
            has_table = bool(getattr(shape, "has_table", False))
        except Exception:
            has_table = False
        if has_table:
            try:
                table = shape.table
            except Exception:
                continue
            for row_index, row in enumerate(table.rows, 1):
                for col_index, cell in enumerate(row.cells, 1):
                    if getattr(cell, "is_spanned", False):
                        continue  # merged into another cell; its text lives there
                    try:
                        yield cell.text_frame, "table", f"{shape.name} [{row_index},{col_index}]"
                    except Exception:
                        continue
            continue

        try:
            has_text_frame = bool(getattr(shape, "has_text_frame", False))
        except Exception:
            has_text_frame = False
        if has_text_frame:
            try:
                text_frame = shape.text_frame
            except Exception:
                continue
            if text_frame is not None:
                yield text_frame, "shape", shape.name


def _iter_text_targets(slide, scopes: set[str]):
    if "slides" in scopes or "tables" in scopes:
        for text_frame, kind, location in _iter_shape_targets(slide.shapes):
            if kind == "table" and "tables" not in scopes:
                continue
            if kind == "shape" and "slides" not in scopes:
                continue
            yield text_frame, kind, location
    if "notes" in scopes:
        try:
            has_notes = slide.has_notes_slide
        except Exception:
            has_notes = False
        if has_notes:
            try:
                notes_frame = slide.notes_slide.notes_text_frame
            except Exception:
                notes_frame = None
            if notes_frame is not None:
                yield notes_frame, "notes", "notes"


def replace_text_in_presentation(
    deck_path: Path | str,
    find: str,
    replace: str,
    *,
    output_path: Path | str | None = None,
    regex: bool = False,
    ignore_case: bool = False,
    slides_spec: str | None = None,
    scopes: set[str] | None = None,
    dry_run: bool = False,
) -> dict:
    """Replace text in a presentation and return a structured report."""
    deck_path = Path(deck_path)
    if not deck_path.is_file():
        raise ReplaceError(f"File not found: {deck_path}")
    scopes = set(VALID_SCOPES) if scopes is None else set(scopes)
    unknown_scopes = scopes - set(VALID_SCOPES)
    if unknown_scopes or not scopes:
        raise ReplaceError(
            f"Invalid scope(s): {', '.join(sorted(unknown_scopes)) or '(empty)'}; valid: {', '.join(VALID_SCOPES)}"
        )

    pattern = compile_pattern(find, regex=regex, ignore_case=ignore_case, replacement=replace)

    try:
        presentation = Presentation(str(deck_path))
    except Exception as exc:
        raise ReplaceError(f"Cannot open presentation '{deck_path}': {exc}") from exc

    slide_list = list(presentation.slides)
    if slides_spec is not None:
        selected = parse_slide_selection(slides_spec, len(slide_list))
    else:
        selected = set(range(len(slide_list)))

    changes: "OrderedDict[tuple[int, str, str], dict]" = OrderedDict()
    total_replacements = 0
    changed_paragraphs = 0

    for slide_index, slide in enumerate(slide_list):
        if slide_index not in selected:
            continue
        slide_number = slide_index + 1
        for text_frame, kind, location in _iter_text_targets(slide, scopes):
            for paragraph in text_frame.paragraphs:
                paragraph_matches = 0
                for group in _iter_run_groups(paragraph):
                    paragraph_matches += replace_in_runs(
                        group, pattern, replace, regex=regex
                    )
                if not paragraph_matches:
                    continue
                total_replacements += paragraph_matches
                changed_paragraphs += 1
                key = (slide_number, kind, location)
                entry = changes.get(key)
                if entry is None:
                    entry = {
                        "slide": slide_number,
                        "kind": kind,
                        "location": location,
                        "replacements": 0,
                        "paragraphs": 0,
                    }
                    changes[key] = entry
                entry["replacements"] += paragraph_matches
                entry["paragraphs"] += 1

    same_file = True
    if output_path is not None:
        output_path = Path(output_path)
        same_file = output_path.resolve() == deck_path.resolve()
    else:
        output_path = deck_path

    written = False
    if not dry_run:
        should_write = total_replacements > 0 or not same_file
        if should_write:
            output_path.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp_name = tempfile.mkstemp(
                prefix=f".{output_path.stem}.", suffix=".pptx", dir=str(output_path.parent)
            )
            os.close(fd)
            tmp_path = Path(tmp_name)
            try:
                presentation.save(str(tmp_path))
                os.replace(tmp_path, output_path)
            except Exception as exc:
                try:
                    tmp_path.unlink(missing_ok=True)
                except OSError:
                    pass
                raise ReplaceError(f"Cannot save presentation '{output_path}': {exc}") from exc
            written = True

    change_list = list(changes.values())
    return {
        "input": str(deck_path),
        "output": str(output_path) if written else None,
        "written": written,
        "dry_run": dry_run,
        "find": find,
        "replace": replace,
        "regex": regex,
        "ignore_case": ignore_case,
        "slides": sorted({entry["slide"] for entry in change_list}),
        "total_replacements": total_replacements,
        "changed_paragraphs": changed_paragraphs,
        "changes": change_list,
    }


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def format_human(result: dict) -> str:
    lines: list[str] = []
    if result["total_replacements"] == 0:
        lines.append(f"No matches for {result['find']!r} in {result['input']}")
    else:
        mode = " (dry run)" if result["dry_run"] else ""
        lines.append(
            f"Replaced {result['total_replacements']} occurrence(s) of {result['find']!r} "
            f"in {result['changed_paragraphs']} paragraph(s), {len(result['slides'])} slide(s){mode}:"
        )
        for change in result["changes"]:
            lines.append(
                f"  Slide {change['slide']} [{change['kind']}] ({change['location']}): "
                f"{change['replacements']}"
            )
    if result["written"]:
        lines.append(f"Wrote {result['output']}" + (" (in place)" if result["output"] == result["input"] else ""))
    elif result["dry_run"]:
        lines.append("Dry run: no file was written")
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Find and replace text in a .pptx while preserving run formatting across "
            "slides, tables, grouped shapes, and speaker notes."
        ),
        epilog=(
            "Charts, SmartArt, embedded objects, and text inside fields/line breaks are "
            "not modified; run slide_text.py afterwards to check for remaining text."
        ),
    )
    parser.add_argument("deck", type=Path, help="Input .pptx file")
    parser.add_argument("--find", required=True, help="Text (or regex with --regex) to find")
    parser.add_argument(
        "--replace",
        required=True,
        help="Replacement text; with --regex, backreferences like \\1 are expanded",
    )
    parser.add_argument(
        "-o", "--output", type=Path, default=None,
        help="Output .pptx path (default: rewrite the input file atomically)",
    )
    parser.add_argument("--regex", action="store_true", help="Treat --find as a regular expression")
    parser.add_argument("--ignore-case", action="store_true", help="Match case-insensitively")
    parser.add_argument(
        "--slides", default=None,
        help="Limit edits to these 1-based slides, e.g. '1,3-5' or '4-' (default: all)",
    )
    parser.add_argument(
        "--scope", default="slides,tables,notes",
        help="Comma-separated parts to edit: slides, tables, notes (default: all three)",
    )
    parser.add_argument("--dry-run", action="store_true", help="Report matches without writing a file")
    parser.add_argument("--json", action="store_true", help="Print a machine-readable JSON result")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        scopes = parse_scopes(args.scope)
        result = replace_text_in_presentation(
            args.deck,
            args.find,
            args.replace,
            output_path=args.output,
            regex=args.regex,
            ignore_case=args.ignore_case,
            slides_spec=args.slides,
            scopes=scopes,
            dry_run=args.dry_run,
        )
    except (ReplaceError, OSError, ValueError) as exc:
        if args.json:
            print(json.dumps({"error": str(exc)}, ensure_ascii=False))
        else:
            print(f"Error: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(format_human(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
