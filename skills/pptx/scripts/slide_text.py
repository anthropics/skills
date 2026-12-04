"""Print each slide of a .pptx, .pptm, .potx or .ppsx as markdown under `<!-- Slide number: N -->`.

Title, text, tables, chart data, picture alt text and speaker notes; shapes top to bottom.

Usage: python slide_text.py deck.pptx
"""

import os
import re
import sys
import zipfile

from pptx.package import Package

_A_NS = "http://schemas.openxmlformats.org/drawingml/2006/main"
_P_NS = "http://schemas.openxmlformats.org/presentationml/2006/main"
_MC_NS = "http://schemas.openxmlformats.org/markup-compatibility/2006"
_MATH_NS = "http://schemas.openxmlformats.org/officeDocument/2006/math"
_OLE_URI = "http://schemas.openxmlformats.org/presentationml/2006/ole"
_SHAPE_TAGS = frozenset(f"{{{_P_NS}}}{name}" for name in ("sp", "grpSp", "graphicFrame", "cxnSp", "pic"))
_MATH_TAGS = frozenset((f"{{{_MATH_NS}}}oMath", f"{{{_MATH_NS}}}oMathPara"))


def _position(shape):
    try:
        return (shape.top or 0, shape.left or 0)
    except Exception:
        return (0, 0)


def _one_line(text) -> str:
    return " ".join(str(text).split())


def _table(rows) -> list[str]:
    lines = ["| " + " | ".join(_one_line(c).replace("|", "\\|") for c in r) + " |" for r in rows]
    if lines:
        lines.insert(1, "|" + " --- |" * len(rows[0]))
    return lines


def _chart(chart) -> list[str]:
    heading = "### Chart"
    try:
        if chart.has_title and chart.chart_title.has_text_frame:
            heading += ": " + _one_line(chart.chart_title.text_frame.text)
        categories = [c.label for c in chart.plots[0].categories]
        series = [(s.name, list(s.values)) for s in chart.series]
    except Exception as e:
        return [
            heading,
            f"[chart data not readable ({type(e).__name__}): render the slide to see it]",
        ]
    rows = [["Category", *(name for name, _ in series)]]
    for i, category in enumerate(categories):
        rows.append([category, *(v[i] if i < len(v) else "" for _, v in series)])
    return [heading, "", *_table(rows)]


def _equation_marker(element) -> str:
    text = _one_line("".join(node.text or "" for node in element.iter(f"{{{_MATH_NS}}}t")))
    if text:
        return f"[equation: {text}]"
    return "[equation: render the slide to see it]"


def _paragraph_text(paragraph) -> str:
    parts: list[str] = []
    for child in paragraph:
        tag = child.tag
        if tag in (f"{{{_A_NS}}}r", f"{{{_A_NS}}}fld"):
            t = child.find(f"{{{_A_NS}}}t")
            if t is not None and t.text:
                parts.append(t.text)
        elif tag == f"{{{_A_NS}}}br":
            parts.append("\n")
        elif tag.endswith("}m") or tag in _MATH_TAGS:
            parts.append(_equation_marker(child))
    return "".join(parts)


def _text_frame_text(text_frame) -> str:
    paragraphs = text_frame._txBody.findall(f"{{{_A_NS}}}p")
    return "\n".join(_paragraph_text(p) for p in paragraphs).replace("\v", "\n")


def _ole_marker(element) -> list[str]:
    graphic_data = element.find(f".//{{{_A_NS}}}graphicData")
    ole_obj = element.find(f".//{{{_P_NS}}}oleObj")
    is_ole = ole_obj is not None or (graphic_data is not None and graphic_data.get("uri") == _OLE_URI)
    if not is_ole:
        return []
    prog_id = _one_line(ole_obj.get("progId", "")) if ole_obj is not None else ""
    if prog_id:
        return [f"[embedded object ({prog_id}): render the slide to see it]"]
    return ["[embedded object: render the slide to see it]"]


def _shape(shape) -> list[str]:
    tag = shape._element.tag
    if tag.endswith("}grpSp"):
        return _shapes(shape.shapes)
    if tag.endswith("}pic"):
        alt = _one_line(shape._element._nvXxPr.cNvPr.get("descr", ""))
        return [f"![{alt}]({shape.name})"]
    if getattr(shape, "has_table", False):
        return ["", *_table([[c.text for c in r.cells] for r in shape.table.rows]), ""]
    if getattr(shape, "has_chart", False):
        return ["", *_chart(shape.chart), ""]
    if tag.endswith("}graphicFrame"):
        return _ole_marker(shape._element)
    if shape.has_text_frame:
        text = _text_frame_text(shape.text_frame)
        if text.strip():
            is_title = shape.is_placeholder and shape.placeholder_format.idx == 0
            return ["# " + text.lstrip() if is_title else text]
    return []


def _alternate_content_members(shapes) -> list:
    element = getattr(shapes, "_element", None)
    shape_factory = getattr(shapes, "_shape_factory", None)
    if element is None or shape_factory is None:
        return []
    members = []
    for alt in element.findall(f"{{{_MC_NS}}}AlternateContent"):
        branch = alt.find(f"{{{_MC_NS}}}Choice")
        candidates = [c for c in branch if c.tag in _SHAPE_TAGS] if branch is not None else []
        if not candidates:
            fallback = alt.find(f"{{{_MC_NS}}}Fallback")
            candidates = [c for c in fallback if c.tag in _SHAPE_TAGS] if fallback is not None else []
        for child in candidates:
            try:
                members.append(shape_factory(child))
            except Exception as e:
                members.append(e)
    return members


def _members(shapes) -> list:
    try:
        members = list(shapes)
    except Exception:
        members = []
        for i in range(len(shapes)):
            try:
                members.append(shapes[i])
            except Exception as e:
                members.append(e)
    members.extend(_alternate_content_members(shapes))
    return members


def _shapes(shapes) -> list[str]:
    lines = []
    for shape in sorted(_members(shapes), key=_position):
        try:
            if isinstance(shape, Exception):
                raise shape
            lines += _shape(shape)
        except Exception as e:
            lines.append(f"[shape not readable ({type(e).__name__}): render the slide to see it]")
    return lines


def slide_text(slide, number: int) -> str:
    lines = [f"<!-- Slide number: {number} -->", *_shapes(slide.shapes)]
    try:
        notes = slide.notes_slide.notes_text_frame if slide.has_notes_slide else None
        if notes is not None and notes.text.strip():
            lines += ["", "### Notes:", notes.text.replace("\v", "\n")]
    except Exception as e:
        lines += ["", f"[notes not readable ({type(e).__name__})]"]
    return re.sub(r"\n{3,}", "\n\n", "\n".join(lines).strip())


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit("Usage: python slide_text.py deck.pptx")
    path = sys.argv[1]
    if not os.path.isfile(path):
        sys.exit(f"Error: {path} {'is not a file' if os.path.exists(path) else 'does not exist'}")
    if not zipfile.is_zipfile(path):
        sys.exit(
            f"Error: {path} is corrupt, password-protected, or an old .ppt (not a zip archive)"
        )
    try:
        deck = getattr(Package.open(path).main_document_part, "presentation", None)
    except Exception as e:
        sys.exit(f"Error: cannot read {path}: {e}")
    if deck is None:
        sys.exit(f"Error: {path} is not a .pptx, .pptm, .potx or .ppsx file")
    sys.stdout.reconfigure(errors="replace")
    try:
        blocks = [slide_text(s, n) for n, s in enumerate(deck.slides, 1)]
        print("\n\n".join(blocks) or "[no slides; layouts and masters are not printed]", flush=True)
    except BrokenPipeError:
        os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())


if __name__ == "__main__":
    main()
