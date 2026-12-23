#!/usr/bin/env python3
"""Organize PDF files with pypdf: info, merge, split, extract, and rotate.

The PDF skill documents merge/split/rotate snippets and relies on qpdf or pdftk
for command-line work. Those binaries are often missing. This script is a
self-contained CLI using only pypdf (already a skill dependency), with safe
range parsing, atomic output writes, encrypted-input support, bookmarks on
merge, and JSON output for agent-friendly scripting.

Usage:
    python organize_pdf.py info input.pdf [--password PW] [--json]

    python organize_pdf.py merge out.pdf a.pdf b.pdf [--no-bookmarks]
        [--password PW] [--json]

    python organize_pdf.py split input.pdf --output-dir parts
        [--every N | --ranges "1-3,4-6"] [--prefix NAME] [--overwrite]
        [--password PW] [--json]

    python organize_pdf.py extract input.pdf --pages "1,3-5" -o selected.pdf
        [--rotate {90,180,270}] [--password PW] [--json]

    python organize_pdf.py rotate input.pdf --pages "2-3" --angle 90 -o out.pdf
        [--password PW] [--json]

Page ranges are 1-based and inclusive: ``3``, ``2-5``, ``4-`` (to the end), and
comma-separated combinations such as ``1,3-5,8-``.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile
from pathlib import Path

try:
    from pypdf import PdfReader, PdfWriter
except ImportError as exc:  # pragma: no cover - dependency check
    sys.stderr.write(
        "Error: pypdf is required (pip install pypdf). "
        f"Import failed: {exc}\n"
    )
    raise SystemExit(1)


class OrganizeError(Exception):
    """User-facing error for invalid input, ranges, or output paths."""


# ---------------------------------------------------------------------------
# Range parsing
# ---------------------------------------------------------------------------


def _parse_range_token(token: str, page_count: int) -> list[int]:
    """Parse one range token ('3', '2-5', '4-') into 0-based page indices."""
    token = token.strip()
    if not token:
        raise OrganizeError("Empty page range token")
    if "-" in token:
        start_text, sep, end_text = token.partition("-")
        if "-" in end_text:
            raise OrganizeError(f"Invalid page range '{token}'")
        if not start_text.isdigit():
            raise OrganizeError(
                f"Invalid page range '{token}': ranges are 1-based, e.g. 2-5 or 4-"
            )
        start = int(start_text)
        end = page_count if end_text == "" else (int(end_text) if end_text.isdigit() else None)
        if end is None:
            raise OrganizeError(f"Invalid page range '{token}'")
    else:
        if not token.isdigit():
            raise OrganizeError(f"Invalid page number '{token}': expected a 1-based page number")
        start = end = int(token)

    if start < 1 or end < 1:
        raise OrganizeError(f"Invalid page range '{token}': pages are numbered from 1")
    if start > end:
        raise OrganizeError(f"Invalid page range '{token}': start page is after end page")
    if page_count == 0:
        raise OrganizeError("PDF has no pages")
    if start > page_count or end > page_count:
        raise OrganizeError(
            f"Page range '{token}' is out of bounds: document has {page_count} page(s)"
        )
    return list(range(start - 1, end))


def parse_page_ranges(spec: str, page_count: int) -> list[int]:
    """Parse a 1-based page selection such as ``1,3-5,8-`` into 0-based indices.

    Order and duplicates are preserved, which matters for ``extract``.
    """
    if not isinstance(spec, str) or not spec.strip():
        raise OrganizeError("Page selection must not be empty")
    indices: list[int] = []
    for token in spec.split(","):
        indices.extend(_parse_range_token(token, page_count))
    return indices


# ---------------------------------------------------------------------------
# Reader / writer helpers
# ---------------------------------------------------------------------------


def _open_reader(path: Path, password: str | None = None) -> PdfReader:
    path = Path(path)
    if not path.is_file():
        raise OrganizeError(f"File not found: {path}")
    try:
        reader = PdfReader(str(path))
    except Exception as exc:
        raise OrganizeError(f"Cannot read PDF '{path}': {exc}") from exc

    if reader.is_encrypted:
        if password is None:
            raise OrganizeError(f"'{path}' is encrypted; pass --password")
        try:
            decrypted = reader.decrypt(password)
        except Exception as exc:
            raise OrganizeError(f"Cannot decrypt '{path}': {exc}") from exc
        if not decrypted:
            raise OrganizeError(f"Incorrect password for '{path}'")
    return reader


def _copy_metadata(reader: PdfReader, writer: PdfWriter) -> None:
    try:
        metadata = reader.metadata
    except Exception:
        metadata = None
    if not metadata:
        return
    try:
        cleaned = {str(key): str(value) for key, value in metadata.items() if value is not None}
    except Exception:
        return
    if cleaned:
        try:
            writer.add_metadata(cleaned)
        except Exception:
            pass


def _write_atomic(writer: PdfWriter, output: Path) -> None:
    output = Path(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{output.stem}.", suffix=".tmp", dir=str(output.parent))
    os.close(fd)
    tmp_path = Path(tmp_name)
    try:
        with open(tmp_path, "wb") as handle:
            writer.write(handle)
        os.replace(tmp_path, output)
    except Exception:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _same_file(a: Path, b: Path) -> bool:
    return Path(a).resolve() == Path(b).resolve()


def _count_outline(items) -> int:
    total = 0
    try:
        for item in items or []:
            if isinstance(item, list):
                total += _count_outline(item)
            else:
                total += 1
    except Exception:
        return total
    return total


# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------


def pdf_info(input_pdf: Path | str, password: str | None = None) -> dict:
    """Return page count, metadata, outline count, and page geometry."""
    input_pdf = Path(input_pdf)
    reader = _open_reader(input_pdf, password)
    pages = []
    for number, page in enumerate(reader.pages, 1):
        box = page.mediabox
        pages.append(
            {
                "page": number,
                "width_pt": round(float(box.width), 2),
                "height_pt": round(float(box.height), 2),
                "rotation": int(page.rotation or 0),
            }
        )

    metadata: dict[str, str] = {}
    try:
        raw_metadata = reader.metadata
        if raw_metadata:
            metadata = {
                str(key).lstrip("/"): str(value)
                for key, value in raw_metadata.items()
                if value is not None
            }
    except Exception:
        metadata = {}

    try:
        outline_items = _count_outline(reader.outline)
    except Exception:
        outline_items = 0

    return {
        "file": str(input_pdf),
        "pages": len(reader.pages),
        "encrypted": bool(reader.is_encrypted),
        "metadata": metadata,
        "outline_items": outline_items,
        "page_info": pages,
    }


def merge_pdfs(
    inputs: list[Path | str],
    output: Path | str,
    *,
    password: str | None = None,
    bookmarks: bool = True,
) -> dict:
    """Merge PDFs in order, adding one top-level bookmark per input file."""
    inputs = [Path(p) for p in inputs]
    output = Path(output)
    if not inputs:
        raise OrganizeError("At least one input PDF is required")
    for src in inputs:
        if _same_file(src, output):
            raise OrganizeError(f"Output path must not overwrite an input PDF: {src}")

    writer = PdfWriter()
    total_pages = 0
    inputs_info = []
    metadata_copied = False

    for src in inputs:
        reader = _open_reader(src, password)
        count = len(reader.pages)
        if count == 0:
            raise OrganizeError(f"'{src}' has no pages")
        start_index = total_pages
        for page in reader.pages:
            writer.add_page(page)
            total_pages += 1
        if bookmarks:
            writer.add_outline_item(title=src.stem, page_number=start_index)
        if not metadata_copied:
            _copy_metadata(reader, writer)
            metadata_copied = True
        inputs_info.append({"file": str(src), "pages": count, "start_page": start_index + 1})

    _write_atomic(writer, output)
    return {
        "output": str(output),
        "pages": total_pages,
        "bookmarks": len(inputs) if bookmarks else 0,
        "inputs": inputs_info,
    }


def split_pdf(
    input_pdf: Path | str,
    output_dir: Path | str,
    *,
    every: int | None = None,
    ranges: str | None = None,
    prefix: str | None = None,
    overwrite: bool = False,
    password: str | None = None,
) -> dict:
    """Split a PDF into chunks by fixed page count or explicit ranges."""
    input_pdf = Path(input_pdf)
    output_dir = Path(output_dir)
    if every is not None and ranges is not None:
        raise OrganizeError("Use either --every or --ranges, not both")
    if every is not None and every < 1:
        raise OrganizeError("--every must be at least 1")
    if ranges is not None and not ranges.strip():
        raise OrganizeError("--ranges must not be empty")

    prefix = prefix if prefix is not None else input_pdf.stem
    if not prefix or Path(prefix).name != prefix or any(sep in prefix for sep in ("/", "\\")):
        raise OrganizeError("--prefix must be a plain file name without path separators")

    reader = _open_reader(input_pdf, password)
    page_count = len(reader.pages)
    if page_count == 0:
        raise OrganizeError(f"'{input_pdf}' has no pages")

    chunks: list[list[int]] = []
    if ranges is not None:
        for token in ranges.split(","):
            chunks.append(_parse_range_token(token, page_count))
    else:
        step = every if every is not None else 1
        chunks = [list(range(start, min(start + step, page_count))) for start in range(0, page_count, step)]

    planned = []
    for chunk in chunks:
        start, end = chunk[0] + 1, chunk[-1] + 1
        filename = f"{prefix}-p{start}.pdf" if start == end else f"{prefix}-p{start}-{end}.pdf"
        target = output_dir / filename
        planned.append((chunk, target))

    existing = [str(target) for _, target in planned if target.exists()]
    if existing and not overwrite:
        raise OrganizeError(
            "Refusing to overwrite existing file(s): "
            + ", ".join(existing)
            + " (pass --overwrite to replace)"
        )

    output_dir.mkdir(parents=True, exist_ok=True)
    files = []
    for chunk, target in planned:
        writer = PdfWriter()
        for index in chunk:
            writer.add_page(reader.pages[index])
        _copy_metadata(reader, writer)
        _write_atomic(writer, target)
        files.append(
            {
                "file": str(target),
                "page_count": len(chunk),
                "first_page": chunk[0] + 1,
                "last_page": chunk[-1] + 1,
            }
        )

    return {
        "source": str(input_pdf),
        "output_dir": str(output_dir),
        "total_pages": page_count,
        "files": files,
    }


def extract_pages(
    input_pdf: Path | str,
    output: Path | str,
    pages_spec: str,
    *,
    rotate: int | None = None,
    password: str | None = None,
) -> dict:
    """Write selected pages (in the requested order) to a new PDF."""
    input_pdf = Path(input_pdf)
    output = Path(output)
    if _same_file(input_pdf, output):
        raise OrganizeError("Output path must differ from the input PDF")
    if rotate is not None and rotate not in (90, 180, 270):
        raise OrganizeError("--rotate must be one of 90, 180, 270")

    reader = _open_reader(input_pdf, password)
    page_count = len(reader.pages)
    indices = parse_page_ranges(pages_spec, page_count)

    writer = PdfWriter()
    for index in indices:
        page = reader.pages[index]
        if rotate is not None:
            page.rotate(rotate)
        writer.add_page(page)
    _copy_metadata(reader, writer)
    _write_atomic(writer, output)

    return {
        "output": str(output),
        "source": str(input_pdf),
        "page_count": len(indices),
        "pages": [index + 1 for index in indices],
        "rotate": rotate,
    }


def rotate_pdf(
    input_pdf: Path | str,
    output: Path | str,
    angle: int,
    *,
    pages_spec: str | None = None,
    password: str | None = None,
) -> dict:
    """Rotate selected pages (or all pages) clockwise by 90, 180, or 270 degrees."""
    input_pdf = Path(input_pdf)
    output = Path(output)
    if _same_file(input_pdf, output):
        raise OrganizeError("Output path must differ from the input PDF")
    if angle not in (90, 180, 270, -90, -180, -270):
        raise OrganizeError("--angle must be one of 90, 180, 270, -90, -180, -270")
    normalized_angle = angle % 360  # store a positive /Rotate value (e.g. -90 -> 270)

    reader = _open_reader(input_pdf, password)
    page_count = len(reader.pages)
    if pages_spec is None:
        selected = list(range(page_count))
    else:
        selected = parse_page_ranges(pages_spec, page_count)
    selected_set = set(selected)

    writer = PdfWriter()
    for index in range(page_count):
        page = reader.pages[index]
        if index in selected_set:
            page.rotate(normalized_angle)
        writer.add_page(page)
    _copy_metadata(reader, writer)
    _write_atomic(writer, output)

    return {
        "output": str(output),
        "source": str(input_pdf),
        "page_count": page_count,
        "rotated_pages": sorted(index + 1 for index in selected_set),
        "angle": normalized_angle,
    }


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _format_human(command: str, result: dict) -> str:
    lines: list[str] = []
    if command == "info":
        lines.append(f"File: {result['file']}")
        lines.append(f"Pages: {result['pages']}")
        lines.append(f"Encrypted: {'yes' if result['encrypted'] else 'no'}")
        for key in ("Title", "Author", "Subject", "Creator", "Producer", "CreationDate", "ModDate"):
            if key in result["metadata"]:
                lines.append(f"{key}: {result['metadata'][key]}")
        lines.append(f"Outline items: {result['outline_items']}")
        for page in result["page_info"]:
            lines.append(
                f"Page {page['page']}: {page['width_pt']:g} x {page['height_pt']:g} pt, "
                f"rotation {page['rotation']}"
            )
    elif command == "merge":
        lines.append(
            f"Merged {len(result['inputs'])} PDF(s) into {result['output']} "
            f"({result['pages']} page(s), {result['bookmarks']} bookmark(s))"
        )
        for item in result["inputs"]:
            lines.append(f"  {item['file']}: {item['pages']} page(s), starting at page {item['start_page']}")
    elif command == "split":
        lines.append(f"Split {result['source']} ({result['total_pages']} page(s)) into {len(result['files'])} file(s):")
        for item in result["files"]:
            lines.append(
                f"  {item['file']} (pages {item['first_page']}-{item['last_page']}, {item['page_count']} page(s))"
            )
    elif command == "extract":
        lines.append(
            f"Wrote {result['output']} ({result['page_count']} page(s): "
            + ", ".join(str(p) for p in result["pages"])
            + ")"
        )
        if result.get("rotate"):
            lines.append(f"Rotated all extracted pages by {result['rotate']} degrees")
    elif command == "rotate":
        lines.append(
            f"Wrote {result['output']} ({result['page_count']} page(s)); rotated page(s) "
            + ", ".join(str(p) for p in result["rotated_pages"])
            + f" by {result['angle']} degrees"
        )
    return "\n".join(lines)


def _add_common(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--password", default=None, help="Password for encrypted input PDF(s)")
    parser.add_argument("--json", action="store_true", help="Print a machine-readable JSON result")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Organize PDF files: info, merge, split, extract, and rotate (pypdf only).",
        epilog="Page ranges are 1-based and inclusive, e.g. '1,3-5,8-'.",
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    info = subparsers.add_parser("info", help="Show page count, metadata, outline, and page sizes")
    info.add_argument("input", type=Path, help="Input PDF")
    _add_common(info)

    merge = subparsers.add_parser("merge", help="Merge PDFs in order with one bookmark per input")
    merge.add_argument("output", type=Path, help="Output PDF path")
    merge.add_argument("inputs", nargs="+", type=Path, help="Input PDFs in merge order")
    merge.add_argument("--no-bookmarks", action="store_true", help="Do not add top-level bookmarks")
    _add_common(merge)

    split = subparsers.add_parser("split", help="Split a PDF into chunks")
    split.add_argument("input", type=Path, help="Input PDF")
    split.add_argument("--output-dir", type=Path, required=True, help="Directory for split files")
    split.add_argument("--every", type=int, default=None, help="Pages per file (default: 1 if --ranges omitted)")
    split.add_argument("--ranges", default=None, help="Comma-separated ranges, each emitted as one file")
    split.add_argument("--prefix", default=None, help="Output filename prefix (default: input stem)")
    split.add_argument("--overwrite", action="store_true", help="Overwrite existing split files")
    _add_common(split)

    extract = subparsers.add_parser("extract", help="Extract selected pages in the given order")
    extract.add_argument("input", type=Path, help="Input PDF")
    extract.add_argument("-o", "--output", type=Path, required=True, help="Output PDF path")
    extract.add_argument("--pages", required=True, help="Pages to extract, e.g. '1,3-5'")
    extract.add_argument("--rotate", type=int, default=None, choices=[90, 180, 270], help="Rotate extracted pages")
    _add_common(extract)

    rotate = subparsers.add_parser("rotate", help="Rotate selected pages of a PDF")
    rotate.add_argument("input", type=Path, help="Input PDF")
    rotate.add_argument("-o", "--output", type=Path, required=True, help="Output PDF path")
    rotate.add_argument("--angle", type=int, required=True, choices=[90, 180, 270, -90, -180, -270], help="Clockwise rotation in degrees")
    rotate.add_argument("--pages", default=None, help="Pages to rotate (default: all pages)")
    _add_common(rotate)

    return parser


def run_command(args: argparse.Namespace) -> dict:
    if args.command == "info":
        return pdf_info(args.input, password=args.password)
    if args.command == "merge":
        return merge_pdfs(
            args.inputs,
            args.output,
            password=args.password,
            bookmarks=not args.no_bookmarks,
        )
    if args.command == "split":
        return split_pdf(
            args.input,
            args.output_dir,
            every=args.every,
            ranges=args.ranges,
            prefix=args.prefix,
            overwrite=args.overwrite,
            password=args.password,
        )
    if args.command == "extract":
        return extract_pages(
            args.input,
            args.output,
            args.pages,
            rotate=args.rotate,
            password=args.password,
        )
    if args.command == "rotate":
        return rotate_pdf(
            args.input,
            args.output,
            args.angle,
            pages_spec=args.pages,
            password=args.password,
        )
    raise OrganizeError(f"Unknown command: {args.command}")


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        result = run_command(args)
    except (OrganizeError, ValueError, OSError) as exc:
        if getattr(args, "json", False):
            print(json.dumps({"error": str(exc)}, ensure_ascii=False))
        else:
            print(f"Error: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(_format_human(args.command, result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
