"""Tests for skills/pptx/scripts/replace_text.py."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest
from pptx import Presentation
from pptx.dml.color import RGBColor
from pptx.util import Inches

PPTX_SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
if str(PPTX_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(PPTX_SCRIPTS))

import replace_text as rt  # noqa: E402


# ---------------------------------------------------------------------------
# Builders / inspection helpers
# ---------------------------------------------------------------------------


def add_textbox(slide, name: str, runs: list[tuple[str, dict]], *, top: float = 2.0):
    box = slide.shapes.add_textbox(Inches(1), Inches(top), Inches(6), Inches(1))
    box.name = name
    paragraph = box.text_frame.paragraphs[0]
    for text, fmt in runs:
        run = paragraph.add_run()
        run.text = text
        if fmt.get("bold"):
            run.font.bold = True
        if fmt.get("italic"):
            run.font.italic = True
        if fmt.get("underline"):
            run.font.underline = True
        if "color" in fmt:
            run.font.color.rgb = RGBColor(*fmt["color"])
    return box


def deck_with_runs(path: Path, runs: list[tuple[str, dict]]) -> Path:
    prs = Presentation()
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    add_textbox(slide, "Runs", runs)
    prs.save(str(path))
    return path


def shape_by_name(slide, name: str):
    def walk(shapes):
        for shape in shapes:
            if shape.name == name:
                return shape
            if shape.shape_type == 6:  # GROUP
                found = walk(shape.shapes)
                if found is not None:
                    return found
        return None

    found = walk(slide.shapes)
    assert found is not None, f"shape {name!r} not found"
    return found


def make_full_deck(path: Path) -> Path:
    prs = Presentation()
    # Slide 1: title, multi-run textbox, merged table, group shape, notes.
    s1 = prs.slides.add_slide(prs.slide_layouts[5])
    s1.shapes.title.text = "Q3 Results"

    add_textbox(
        s1,
        "BodyBox",
        [
            ("Hello ", {"bold": True}),
            ("Q3", {"italic": True, "color": (0xFF, 0, 0)}),
            (" world", {"underline": True}),
        ],
    )

    table_shape = s1.shapes.add_table(3, 2, Inches(1), Inches(3), Inches(5), Inches(1.2))
    table_shape.name = "DataTable"
    table = table_shape.table
    table.cell(0, 0).merge(table.cell(0, 1))
    table.cell(0, 0).text = "Q3 merged"
    table.cell(1, 0).text = "Q3 a"
    table.cell(1, 1).text = "Q3 b"

    group = s1.shapes.add_group_shape()
    group.name = "Group1"
    child = group.shapes.add_textbox(Inches(1), Inches(4.5), Inches(3), Inches(0.6))
    child.name = "GroupBox"
    child.text_frame.text = "Q3 in group"

    s1.notes_slide.notes_text_frame.text = "Q3 speaker note"

    # Slide 2 and 3.
    s2 = prs.slides.add_slide(prs.slide_layouts[5])
    s2.shapes.title.text = "Q3 Overview"
    add_textbox(s2, "CaseBox", [("Q3 and q3", {})])
    s3 = prs.slides.add_slide(prs.slide_layouts[5])
    s3.shapes.title.text = "Q3 Final"

    prs.save(str(path))
    return path


def slide_texts(path: Path) -> list[dict]:
    prs = Presentation(str(path))
    result = []
    for slide in prs.slides:
        info = {"title": slide.shapes.title.text if slide.shapes.title is not None else None}
        for name in ("BodyBox", "CaseBox"):
            shape = shape_by_name(slide, name) if any(
                sh.name == name for sh in slide.shapes
            ) else None
            if shape is not None:
                info[name] = [p.text for p in shape.text_frame.paragraphs]
        result.append(info)
    return result


# ---------------------------------------------------------------------------
# Range / scope parsing
# ---------------------------------------------------------------------------


def test_parse_slide_selection():
    assert rt.parse_slide_selection("1", 5) == {0}
    assert rt.parse_slide_selection("2-4", 5) == {1, 2, 3}
    assert rt.parse_slide_selection("4-", 5) == {3, 4}
    assert rt.parse_slide_selection("1,3-4,1", 5) == {0, 2, 3}


@pytest.mark.parametrize("spec", ["", "  ", "0", "6", "4-2", "a", "1--2", "1,,2", "1-6"])
def test_parse_slide_selection_rejects_invalid(spec: str):
    with pytest.raises(rt.ReplaceError):
        rt.parse_slide_selection(spec, 5)


def test_parse_scopes():
    assert rt.parse_scopes("slides,tables,notes") == {"slides", "tables", "notes"}
    assert rt.parse_scopes(" Notes , slides ") == {"notes", "slides"}
    with pytest.raises(rt.ReplaceError):
        rt.parse_scopes("")
    with pytest.raises(rt.ReplaceError):
        rt.parse_scopes("charts")


# ---------------------------------------------------------------------------
# Run formatting preservation
# ---------------------------------------------------------------------------


def test_replace_inside_single_run_preserves_formatting(tmp_path: Path):
    deck = deck_with_runs(
        tmp_path / "deck.pptx",
        [
            ("Hello ", {"bold": True}),
            ("Q3", {"italic": True, "color": (0xFF, 0, 0)}),
            (" world", {"underline": True}),
        ],
    )
    result = rt.replace_text_in_presentation(deck, "Q3", "Q4")
    assert result["total_replacements"] == 1
    assert result["changed_paragraphs"] == 1
    assert result["written"] is True

    prs = Presentation(str(deck))
    runs = shape_by_name(prs.slides[0], "Runs").text_frame.paragraphs[0].runs
    assert [r.text for r in runs] == ["Hello ", "Q4", " world"]
    assert runs[0].font.bold is True
    assert runs[1].font.italic is True
    assert runs[1].font.color.rgb == RGBColor(0xFF, 0, 0)
    assert runs[2].font.underline is True


def test_replace_spanning_runs_uses_start_run_formatting(tmp_path: Path):
    deck = deck_with_runs(
        tmp_path / "deck.pptx",
        [
            ("The ", {}),
            ("qu", {"bold": True}),
            ("ick", {"italic": True}),
            (" fox", {"underline": True}),
        ],
    )
    result = rt.replace_text_in_presentation(deck, "quick", "slow")
    assert result["total_replacements"] == 1

    prs = Presentation(str(deck))
    paragraph = shape_by_name(prs.slides[0], "Runs").text_frame.paragraphs[0]
    assert paragraph.text == "The slow fox"
    texts = [r.text for r in paragraph.runs]
    assert texts == ["The ", "slow", "", " fox"]
    assert paragraph.runs[1].font.bold is True
    assert paragraph.runs[1].font.italic is not True
    assert paragraph.runs[3].font.underline is True


def test_match_starting_in_first_run_and_ending_in_second(tmp_path: Path):
    deck = deck_with_runs(
        tmp_path / "deck.pptx",
        [
            ("The quick ", {"bold": True}),
            ("brown fox", {"italic": True}),
        ],
    )
    result = rt.replace_text_in_presentation(deck, "quick brown", "slow")
    assert result["total_replacements"] == 1

    paragraph = shape_by_name(Presentation(str(deck)).slides[0], "Runs").text_frame.paragraphs[0]
    assert [r.text for r in paragraph.runs] == ["The slow", " fox"]
    assert paragraph.runs[0].font.bold is True
    assert paragraph.runs[1].font.italic is True
    assert paragraph.text == "The slow fox"


def test_match_across_three_runs(tmp_path: Path):
    deck = deck_with_runs(
        tmp_path / "deck.pptx",
        [("A", {"bold": True}), ("B", {"italic": True}), ("C", {"underline": True}), ("D", {})],
    )
    result = rt.replace_text_in_presentation(deck, "ABC", "X")
    assert result["total_replacements"] == 1
    paragraph = shape_by_name(Presentation(str(deck)).slides[0], "Runs").text_frame.paragraphs[0]
    assert [r.text for r in paragraph.runs] == ["X", "", "", "D"]
    assert paragraph.runs[0].font.bold is True
    assert paragraph.text == "XD"


def test_multiple_matches_in_one_run(tmp_path: Path):
    deck = deck_with_runs(tmp_path / "deck.pptx", [("Q3 and Q3 and Q3", {})])
    result = rt.replace_text_in_presentation(deck, "Q3", "Q4")
    assert result["total_replacements"] == 3
    paragraph = shape_by_name(Presentation(str(deck)).slides[0], "Runs").text_frame.paragraphs[0]
    assert paragraph.text == "Q4 and Q4 and Q4"


def test_replace_delete_and_insert_changes_length(tmp_path: Path):
    deck = deck_with_runs(
        tmp_path / "deck.pptx",
        [("Remove ", {}), ("draft ", {"bold": True}), ("text", {"italic": True})],
    )
    rt.replace_text_in_presentation(deck, "draft ", "")
    paragraph = shape_by_name(Presentation(str(deck)).slides[0], "Runs").text_frame.paragraphs[0]
    assert paragraph.text == "Remove text"
    assert [r.text for r in paragraph.runs] == ["Remove ", "", "text"]
    assert paragraph.runs[2].font.italic is True

    rt.replace_text_in_presentation(deck, "Remove", "Keep a much longer prefix for ")
    paragraph = shape_by_name(Presentation(str(deck)).slides[0], "Runs").text_frame.paragraphs[0]
    assert paragraph.text == "Keep a much longer prefix for  text"


def test_line_break_is_not_matched_across(tmp_path: Path):
    prs = Presentation()
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    box = slide.shapes.add_textbox(Inches(1), Inches(1), Inches(4), Inches(1))
    box.text_frame.text = "Hello\vWorld"
    path = tmp_path / "linebreak.pptx"
    prs.save(str(path))

    result = rt.replace_text_in_presentation(path, "HelloWorld", "X")
    assert result["total_replacements"] == 0
    paragraph = Presentation(str(path)).slides[0].shapes[0].text_frame.paragraphs[0]
    assert paragraph.text == "Hello\x0bWorld"

    result = rt.replace_text_in_presentation(path, "Hello", "Hi")
    assert result["total_replacements"] == 1
    result = rt.replace_text_in_presentation(path, "World", "Earth")
    assert result["total_replacements"] == 1
    paragraph = Presentation(str(path)).slides[0].shapes[0].text_frame.paragraphs[0]
    assert paragraph.text == "Hi\x0bEarth"


# ---------------------------------------------------------------------------
# Tables, notes, groups, scopes
# ---------------------------------------------------------------------------


def test_table_merged_cells_counted_once(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    result = rt.replace_text_in_presentation(deck, "Q3", "Q4")
    table_changes = [c for c in result["changes"] if c["kind"] == "table"]
    assert len(table_changes) == 3  # merged [1,1], [2,1], [2,2]
    assert sum(c["replacements"] for c in table_changes) == 3
    assert any(c["location"] == "DataTable [1,1]" for c in table_changes)

    slide = Presentation(str(deck)).slides[0]
    table = shape_by_name(slide, "DataTable").table
    assert table.cell(0, 0).text == "Q4 merged"
    assert table.cell(0, 1).text == ""
    assert table.cell(1, 0).text == "Q4 a"
    assert table.cell(1, 1).text == "Q4 b"


def test_notes_are_replaced_and_respect_scope(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    rt.replace_text_in_presentation(deck, "Q3", "Q4")
    slide = Presentation(str(deck)).slides[0]
    assert slide.notes_slide.notes_text_frame.text == "Q4 speaker note"

    fresh = make_full_deck(tmp_path / "fresh.pptx")
    result = rt.replace_text_in_presentation(fresh, "Q3", "Q4", scopes={"slides", "tables"})
    assert result["total_replacements"] == 9  # title, body, 3 table cells, group, slides 2-3
    slide = Presentation(str(fresh)).slides[0]
    assert slide.notes_slide.notes_text_frame.text == "Q3 speaker note"
    assert slide.shapes.title.text == "Q4 Results"


def test_group_shape_is_replaced(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    result = rt.replace_text_in_presentation(deck, "Q3 in group", "Q4 in group")
    assert result["total_replacements"] == 1
    assert result["changes"][0]["location"] == "GroupBox"
    slide = Presentation(str(deck)).slides[0]
    child = shape_by_name(slide, "GroupBox")
    assert child.text_frame.text == "Q4 in group"


def test_scope_slides_only_skips_tables_notes_and_other_slides(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    result = rt.replace_text_in_presentation(deck, "Q3", "Q4", scopes={"slides"})
    assert all(c["kind"] == "shape" for c in result["changes"])
    slide = Presentation(str(deck)).slides[0]
    assert slide.shapes.title.text == "Q4 Results"
    assert shape_by_name(slide, "BodyBox").text_frame.text.startswith("Hello Q4")
    assert shape_by_name(slide, "DataTable").table.cell(0, 0).text == "Q3 merged"
    assert slide.notes_slide.notes_text_frame.text == "Q3 speaker note"


# ---------------------------------------------------------------------------
# Regex mode
# ---------------------------------------------------------------------------


def test_regex_backrefs_and_ignore_case(tmp_path: Path):
    prs = Presentation()
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    add_textbox(slide, "Box", [("Q3 and q4 and Q5", {})])
    path = tmp_path / "regex.pptx"
    prs.save(str(path))

    result = rt.replace_text_in_presentation(path, r"Q(\d)", r"FY\1", regex=True)
    assert result["total_replacements"] == 2
    box = shape_by_name(Presentation(str(path)).slides[0], "Box")
    assert box.text_frame.text == "FY3 and q4 and FY5"

    # Without --ignore-case, only the remaining lowercase q4 matches.
    result = rt.replace_text_in_presentation(path, r"q(\d)", r"FY\1", regex=True)
    assert result["total_replacements"] == 1
    box = shape_by_name(Presentation(str(path)).slides[0], "Box")
    assert box.text_frame.text == "FY3 and FY4 and FY5"

    # Fresh deck: --ignore-case matches both Q and q.
    prs = Presentation()
    slide = prs.slides.add_slide(prs.slide_layouts[6])
    add_textbox(slide, "Box", [("Q3 and q4 and Q5", {})])
    path2 = tmp_path / "regex-icase.pptx"
    prs.save(str(path2))
    result = rt.replace_text_in_presentation(path2, r"q(\d)", r"FY\1", regex=True, ignore_case=True)
    assert result["total_replacements"] == 3
    box = shape_by_name(Presentation(str(path2)).slides[0], "Box")
    assert box.text_frame.text == "FY3 and FY4 and FY5"


def test_literal_mode_escapes_regex_metacharacters(tmp_path: Path):
    deck = deck_with_runs(tmp_path / "deck.pptx", [("version 1.0 and 1x0", {})])
    result = rt.replace_text_in_presentation(deck, "1.0", "2.0")
    assert result["total_replacements"] == 1
    paragraph = shape_by_name(Presentation(str(deck)).slides[0], "Runs").text_frame.paragraphs[0]
    assert paragraph.text == "version 2.0 and 1x0"


def test_regex_zero_width_match_inserts_text(tmp_path: Path):
    deck = deck_with_runs(tmp_path / "deck.pptx", [("cat", {})])
    result = rt.replace_text_in_presentation(deck, r"\b", "|", regex=True)
    assert result["total_replacements"] == 2
    paragraph = shape_by_name(Presentation(str(deck)).slides[0], "Runs").text_frame.paragraphs[0]
    assert paragraph.text == "|cat|"


def test_regex_zero_width_across_runs(tmp_path: Path):
    deck = deck_with_runs(tmp_path / "deck.pptx", [("foo", {"bold": True}), ("bar", {"italic": True})])
    result = rt.replace_text_in_presentation(deck, r"\b", "/", regex=True)
    assert result["total_replacements"] == 2
    paragraph = shape_by_name(Presentation(str(deck)).slides[0], "Runs").text_frame.paragraphs[0]
    assert paragraph.text == "/foobar/"
    assert paragraph.runs[1].font.italic is True


@pytest.mark.parametrize(
    ("find", "replace"),
    [
        ("(", "x"),
        ("[a-", "x"),
        (r"(a)", r"\2"),
    ],
)
def test_invalid_regex_or_backreference_raises(tmp_path: Path, find: str, replace: str):
    deck = deck_with_runs(tmp_path / "deck.pptx", [("abc", {})])
    with pytest.raises(rt.ReplaceError):
        rt.replace_text_in_presentation(deck, find, replace, regex=True)


def test_empty_find_is_rejected(tmp_path: Path):
    deck = deck_with_runs(tmp_path / "deck.pptx", [("abc", {})])
    with pytest.raises(rt.ReplaceError, match="--find"):
        rt.replace_text_in_presentation(deck, "", "x")


# ---------------------------------------------------------------------------
# Slide selection, dry run, output paths
# ---------------------------------------------------------------------------


def test_slide_selection_limits_edits(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    result = rt.replace_text_in_presentation(deck, "Q3", "Q4", slides_spec="2-3")
    assert result["slides"] == [2, 3]
    assert result["total_replacements"] == 3  # title + CaseBox + title

    prs = Presentation(str(deck))
    assert prs.slides[0].shapes.title.text == "Q3 Results"
    assert prs.slides[1].shapes.title.text == "Q4 Overview"
    assert shape_by_name(prs.slides[1], "CaseBox").text_frame.text == "Q4 and q3"
    assert prs.slides[2].shapes.title.text == "Q4 Final"


def test_dry_run_does_not_modify_file(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    original = deck.read_bytes()
    result = rt.replace_text_in_presentation(deck, "Q3", "Q4", dry_run=True)
    assert result["total_replacements"] > 0
    assert result["dry_run"] is True
    assert result["written"] is False
    assert result["output"] is None
    assert deck.read_bytes() == original


def test_output_file_leaves_input_untouched(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    original = deck.read_bytes()
    out = tmp_path / "out" / "updated.pptx"
    result = rt.replace_text_in_presentation(deck, "Q3", "Q4", output_path=out)
    assert result["written"] is True
    assert result["output"] == str(out)
    assert deck.read_bytes() == original
    assert out.is_file()
    assert Presentation(str(out)).slides[0].shapes.title.text == "Q4 Results"


def test_in_place_default_and_no_matches_skip_rewrite(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    result = rt.replace_text_in_presentation(deck, "Q3", "Q4")
    assert result["written"] is True
    assert result["output"] == str(deck)

    before = deck.read_bytes()
    result = rt.replace_text_in_presentation(deck, "not-present", "x")
    assert result["total_replacements"] == 0
    assert result["written"] is False
    assert deck.read_bytes() == before


def test_output_copied_even_with_no_matches(tmp_path: Path):
    deck = make_full_deck(tmp_path / "deck.pptx")
    out = tmp_path / "copy.pptx"
    result = rt.replace_text_in_presentation(deck, "not-present", "x", output_path=out)
    assert result["total_replacements"] == 0
    assert result["written"] is True
    assert out.is_file()
    assert slide_texts(out) == slide_texts(deck)


def test_missing_or_invalid_deck(tmp_path: Path):
    with pytest.raises(rt.ReplaceError, match="File not found"):
        rt.replace_text_in_presentation(tmp_path / "missing.pptx", "a", "b")
    bogus = tmp_path / "bogus.pptx"
    bogus.write_text("not a pptx", encoding="utf-8")
    with pytest.raises(rt.ReplaceError, match="Cannot open presentation"):
        rt.replace_text_in_presentation(bogus, "a", "b")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def test_cli_json_output(tmp_path: Path, capsys):
    deck = make_full_deck(tmp_path / "deck.pptx")
    out = tmp_path / "cli-out.pptx"
    rc = rt.main([str(deck), "--find", "Q3", "--replace", "Q4", "-o", str(out), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert data["total_replacements"] == 10
    assert data["written"] is True
    assert data["output"] == str(out)
    assert [c["slide"] for c in data["changes"]][0] == 1
    assert Presentation(str(out)).slides[0].shapes.title.text == "Q4 Results"


def test_cli_human_output(tmp_path: Path, capsys):
    deck = make_full_deck(tmp_path / "deck.pptx")
    rc = rt.main([str(deck), "--find", "Q3", "--replace", "Q4", "--slides", "1", "--scope", "slides", "--dry-run"])
    text = capsys.readouterr().out
    assert rc == 0
    assert "Replaced 3 occurrence(s)" in text
    assert "(dry run)" in text
    assert "Dry run: no file was written" in text
    assert Presentation(str(deck)).slides[0].shapes.title.text == "Q3 Results"


def test_cli_errors_json_and_stderr(tmp_path: Path, capsys):
    deck = make_full_deck(tmp_path / "deck.pptx")
    rc = rt.main([str(tmp_path / "missing.pptx"), "--find", "a", "--replace", "b", "--json"])
    assert rc == 1
    assert "File not found" in json.loads(capsys.readouterr().out)["error"]

    rc = rt.main([str(deck), "--find", "Q3", "--replace", "Q4", "--slides", "99"])
    assert rc == 1
    assert "out of bounds" in capsys.readouterr().err

    rc = rt.main([str(deck), "--find", "Q3", "--replace", "Q4", "--scope", "charts"])
    assert rc == 1
    assert "Unknown --scope" in capsys.readouterr().err


def test_direct_script_execution(tmp_path: Path):
    import subprocess

    deck = make_full_deck(tmp_path / "deck.pptx")
    out = tmp_path / "direct.pptx"
    script = PPTX_SCRIPTS / "replace_text.py"
    result = subprocess.run(
        [sys.executable, str(script), str(deck), "--find", "Q3", "--replace", "Q4", "-o", str(out), "--json"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert result.returncode == 0, result.stderr
    data = json.loads(result.stdout)
    assert data["total_replacements"] == 10
    assert out.is_file()
