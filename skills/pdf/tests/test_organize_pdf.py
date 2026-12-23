"""Tests for skills/pdf/scripts/organize_pdf.py."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest
from pypdf import PdfReader, PdfWriter

PDF_SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
if str(PDF_SCRIPTS) not in sys.path:
    sys.path.insert(0, str(PDF_SCRIPTS))

import organize_pdf as op  # noqa: E402


# ---------------------------------------------------------------------------
# Fixtures / helpers
# ---------------------------------------------------------------------------


def make_pdf(
    path: Path,
    heights: list[float],
    *,
    title: str | None = None,
    outline: list[tuple[int, str]] | None = None,
    password: str | None = None,
    width: float = 600,
) -> Path:
    writer = PdfWriter()
    for height in heights:
        writer.add_blank_page(width=width, height=height)
    if title is not None:
        writer.add_metadata({"/Title": title, "/Author": "Test Author"})
    for page_index, label in outline or []:
        writer.add_outline_item(title=label, page_number=page_index)
    if password is not None:
        writer.encrypt(password)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "wb") as handle:
        writer.write(handle)
    return path


def heights(path: Path, password: str | None = None) -> list[float]:
    reader = PdfReader(str(path))
    if reader.is_encrypted and password is not None:
        reader.decrypt(password)
    return [float(page.mediabox.height) for page in reader.pages]


def rotations(path: Path) -> list[int]:
    reader = PdfReader(str(path))
    return [int(page.rotation) for page in reader.pages]


def outline_titles(path: Path) -> list[str]:
    reader = PdfReader(str(path))
    titles: list[str] = []

    def walk(items):
        for item in items:
            if isinstance(item, list):
                walk(item)
            else:
                titles.append(item.title)

    walk(reader.outline)
    return titles


@pytest.fixture
def three_page_pdf(tmp_path: Path) -> Path:
    return make_pdf(
        tmp_path / "doc.pdf",
        [701, 702, 703],
        title="Doc Title",
        outline=[(0, "First"), (2, "Last")],
    )


@pytest.fixture
def five_page_pdf(tmp_path: Path) -> Path:
    return make_pdf(tmp_path / "five.pdf", [701, 702, 703, 704, 705], title="Five Pages")


# ---------------------------------------------------------------------------
# Page range parsing
# ---------------------------------------------------------------------------


def test_parse_page_ranges_basic():
    assert op.parse_page_ranges("1", 5) == [0]
    assert op.parse_page_ranges("2-4", 5) == [1, 2, 3]
    assert op.parse_page_ranges("4-", 5) == [3, 4]
    assert op.parse_page_ranges("5-", 5) == [4]
    assert op.parse_page_ranges("1,3-4,2", 5) == [0, 2, 3, 1]
    assert op.parse_page_ranges("2, 2, 2", 5) == [1, 1, 1]


@pytest.mark.parametrize(
    "spec",
    ["", "   ", "0", "6", "5-3", "1-6", "a", "1--2", "-2", "1-2-3", "1,,2"],
)
def test_parse_page_ranges_rejects_invalid(spec: str):
    with pytest.raises(op.OrganizeError):
        op.parse_page_ranges(spec, 5)


def test_parse_page_ranges_empty_document():
    with pytest.raises(op.OrganizeError):
        op.parse_page_ranges("1", 0)


# ---------------------------------------------------------------------------
# info
# ---------------------------------------------------------------------------


def test_pdf_info_full(three_page_pdf: Path):
    info = op.pdf_info(three_page_pdf)
    assert info["pages"] == 3
    assert info["encrypted"] is False
    assert info["metadata"]["Title"] == "Doc Title"
    assert info["metadata"]["Author"] == "Test Author"
    assert info["outline_items"] == 2
    assert [p["height_pt"] for p in info["page_info"]] == [701.0, 702.0, 703.0]
    assert [p["rotation"] for p in info["page_info"]] == [0, 0, 0]
    assert info["page_info"][0]["width_pt"] == 600.0
    assert [p["page"] for p in info["page_info"]] == [1, 2, 3]


def test_pdf_info_no_metadata_or_outline(tmp_path: Path):
    path = make_pdf(tmp_path / "plain.pdf", [500, 500])
    info = op.pdf_info(path)
    assert info["pages"] == 2
    assert info["outline_items"] == 0
    assert info["metadata"].get("Title") is None


def test_pdf_info_cli_human_and_json(three_page_pdf: Path, capsys):
    rc = op.main(["info", str(three_page_pdf)])
    out = capsys.readouterr().out
    assert rc == 0
    assert "Pages: 3" in out
    assert "Title: Doc Title" in out
    assert "Outline items: 2" in out
    assert "Page 1: 600 x 701 pt, rotation 0" in out

    rc = op.main(["info", str(three_page_pdf), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert data["pages"] == 3
    assert data["outline_items"] == 2


def test_missing_file_errors(tmp_path: Path, capsys):
    rc = op.main(["info", str(tmp_path / "missing.pdf")])
    assert rc == 1
    assert "File not found" in capsys.readouterr().err

    rc = op.main(["info", str(tmp_path / "missing.pdf"), "--json"])
    assert rc == 1
    data = json.loads(capsys.readouterr().out)
    assert "File not found" in data["error"]


def test_not_a_pdf_errors(tmp_path: Path):
    bogus = tmp_path / "bogus.pdf"
    bogus.write_text("not a pdf", encoding="utf-8")
    with pytest.raises(op.OrganizeError):
        op.pdf_info(bogus)


# ---------------------------------------------------------------------------
# Encrypted inputs
# ---------------------------------------------------------------------------


def test_encrypted_pdf_requires_correct_password(tmp_path: Path):
    encrypted = make_pdf(tmp_path / "locked.pdf", [701, 702], password="secret", title="Locked")

    with pytest.raises(op.OrganizeError, match="encrypted"):
        op.pdf_info(encrypted)
    with pytest.raises(op.OrganizeError, match="Incorrect password"):
        op.pdf_info(encrypted, password="wrong")

    info = op.pdf_info(encrypted, password="secret")
    assert info["pages"] == 2
    assert info["encrypted"] is True
    assert info["metadata"]["Title"] == "Locked"


def test_merge_encrypted_input(tmp_path: Path):
    locked = make_pdf(tmp_path / "locked.pdf", [801], password="secret")
    open_pdf = make_pdf(tmp_path / "open.pdf", [901])
    out = tmp_path / "merged.pdf"

    with pytest.raises(op.OrganizeError):
        op.merge_pdfs([locked, open_pdf], out)

    result = op.merge_pdfs([locked, open_pdf], out, password="secret")
    assert result["pages"] == 2
    assert heights(out) == [801.0, 901.0]


# ---------------------------------------------------------------------------
# merge
# ---------------------------------------------------------------------------


def test_merge_order_bookmarks_and_metadata(tmp_path: Path):
    first = make_pdf(tmp_path / "first.pdf", [701, 702, 703], title="First Doc")
    second = make_pdf(tmp_path / "second.pdf", [801, 802], title="Second Doc")
    out = tmp_path / "merged.pdf"

    result = op.merge_pdfs([first, second], out)
    assert result["output"] == str(out)
    assert result["pages"] == 5
    assert result["bookmarks"] == 2
    assert result["inputs"] == [
        {"file": str(first), "pages": 3, "start_page": 1},
        {"file": str(second), "pages": 2, "start_page": 4},
    ]
    assert heights(out) == [701.0, 702.0, 703.0, 801.0, 802.0]
    assert outline_titles(out) == ["first", "second"]
    assert PdfReader(str(out)).metadata.title == "First Doc"

    # Bookmarks point at the right pages.
    reader = PdfReader(str(out))
    bookmark_pages = [reader.get_destination_page_number(dest) for dest in reader.outline]
    assert bookmark_pages == [0, 3]
    assert [float(reader.pages[i].mediabox.height) for i in bookmark_pages] == [701.0, 801.0]


def test_merge_without_bookmarks(tmp_path: Path):
    first = make_pdf(tmp_path / "a.pdf", [701])
    second = make_pdf(tmp_path / "b.pdf", [702])
    out = tmp_path / "merged.pdf"
    result = op.merge_pdfs([first, second], out, bookmarks=False)
    assert result["bookmarks"] == 0
    assert outline_titles(out) == []


def test_merge_refuses_to_overwrite_input(tmp_path: Path):
    first = make_pdf(tmp_path / "a.pdf", [701])
    second = make_pdf(tmp_path / "b.pdf", [702])
    original = first.read_bytes()
    with pytest.raises(op.OrganizeError, match="must not overwrite an input"):
        op.merge_pdfs([first, second], first)
    assert first.read_bytes() == original


def test_merge_cli_json(tmp_path: Path, capsys):
    first = make_pdf(tmp_path / "a.pdf", [701, 702])
    second = make_pdf(tmp_path / "b.pdf", [703])
    out = tmp_path / "sub" / "out.pdf"
    rc = op.main(["merge", str(out), str(first), str(second), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert data["pages"] == 3
    assert data["bookmarks"] == 2
    assert out.is_file()


def test_merge_cli_human(tmp_path: Path, capsys):
    first = make_pdf(tmp_path / "a.pdf", [701])
    second = make_pdf(tmp_path / "b.pdf", [702])
    out = tmp_path / "out.pdf"
    rc = op.main(["merge", str(out), str(first), str(second), "--no-bookmarks"])
    text = capsys.readouterr().out
    assert rc == 0
    assert "Merged 2 PDF(s)" in text
    assert "2 page(s), 0 bookmark(s)" in text


# ---------------------------------------------------------------------------
# split
# ---------------------------------------------------------------------------


def test_split_every_n_pages(five_page_pdf: Path, tmp_path: Path):
    out_dir = tmp_path / "parts"
    result = op.split_pdf(five_page_pdf, out_dir, every=2)
    assert result["total_pages"] == 5
    files = [Path(item["file"]) for item in result["files"]]
    assert [f.name for f in files] == ["five-p1-2.pdf", "five-p3-4.pdf", "five-p5.pdf"]
    assert [heights(f) for f in files] == [[701.0, 702.0], [703.0, 704.0], [705.0]]
    assert result["files"][0] == {
        "file": str(out_dir / "five-p1-2.pdf"),
        "page_count": 2,
        "first_page": 1,
        "last_page": 2,
    }
    assert PdfReader(str(files[0])).metadata.title == "Five Pages"


def test_split_default_is_one_page_per_file(five_page_pdf: Path, tmp_path: Path):
    out_dir = tmp_path / "single"
    result = op.split_pdf(five_page_pdf, out_dir)
    names = [Path(item["file"]).name for item in result["files"]]
    assert names == [f"five-p{i}.pdf" for i in range(1, 6)]
    assert [heights(out_dir / name) for name in names] == [[h] for h in (701.0, 702.0, 703.0, 704.0, 705.0)]


def test_split_explicit_ranges_and_prefix(five_page_pdf: Path, tmp_path: Path):
    out_dir = tmp_path / "ranges"
    result = op.split_pdf(five_page_pdf, out_dir, ranges="1-2,4-5", prefix="part")
    files = [Path(item["file"]) for item in result["files"]]
    assert [f.name for f in files] == ["part-p1-2.pdf", "part-p4-5.pdf"]
    assert [heights(f) for f in files] == [[701.0, 702.0], [704.0, 705.0]]
    assert result["files"][1]["first_page"] == 4
    assert result["files"][1]["last_page"] == 5


def test_split_refuses_overwrite_without_flag(five_page_pdf: Path, tmp_path: Path):
    out_dir = tmp_path / "parts"
    op.split_pdf(five_page_pdf, out_dir, every=3)
    first = out_dir / "five-p1-3.pdf"
    mtime = first.stat().st_mtime_ns

    with pytest.raises(op.OrganizeError, match="Refusing to overwrite"):
        op.split_pdf(five_page_pdf, out_dir, every=3)
    assert first.stat().st_mtime_ns == mtime

    result = op.split_pdf(five_page_pdf, out_dir, every=3, overwrite=True)
    assert len(result["files"]) == 2


def test_split_validation_errors(five_page_pdf: Path, tmp_path: Path):
    with pytest.raises(op.OrganizeError, match="not both"):
        op.split_pdf(five_page_pdf, tmp_path / "x", every=2, ranges="1-2")
    with pytest.raises(op.OrganizeError, match="at least 1"):
        op.split_pdf(five_page_pdf, tmp_path / "x", every=0)
    with pytest.raises(op.OrganizeError, match="prefix"):
        op.split_pdf(five_page_pdf, tmp_path / "x", prefix="../evil")
    with pytest.raises(op.OrganizeError, match="out of bounds"):
        op.split_pdf(five_page_pdf, tmp_path / "x", ranges="1-9")


def test_split_cli_json(five_page_pdf: Path, tmp_path: Path, capsys):
    out_dir = tmp_path / "cli-split"
    rc = op.main(["split", str(five_page_pdf), "--output-dir", str(out_dir), "--every", "2", "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert [Path(f["file"]).name for f in data["files"]] == [
        "five-p1-2.pdf",
        "five-p3-4.pdf",
        "five-p5.pdf",
    ]
    assert all(Path(f["file"]).is_file() for f in data["files"])


# ---------------------------------------------------------------------------
# extract
# ---------------------------------------------------------------------------


def test_extract_preserves_requested_order_and_duplicates(five_page_pdf: Path, tmp_path: Path):
    out = tmp_path / "selected.pdf"
    result = op.extract_pages(five_page_pdf, out, "4,1,1-2")
    assert result["page_count"] == 4
    assert result["pages"] == [4, 1, 1, 2]
    assert heights(out) == [704.0, 701.0, 701.0, 702.0]
    assert PdfReader(str(out)).metadata.title == "Five Pages"
    # Source is untouched.
    assert heights(five_page_pdf) == [701.0, 702.0, 703.0, 704.0, 705.0]


def test_extract_with_rotation(five_page_pdf: Path, tmp_path: Path):
    out = tmp_path / "rotated-extract.pdf"
    result = op.extract_pages(five_page_pdf, out, "2-3", rotate=90)
    assert result["rotate"] == 90
    assert heights(out) == [702.0, 703.0]
    assert rotations(out) == [90, 90]


def test_extract_refuses_same_input_output(five_page_pdf: Path):
    with pytest.raises(op.OrganizeError, match="must differ"):
        op.extract_pages(five_page_pdf, five_page_pdf, "1-2")


def test_extract_invalid_rotate(five_page_pdf: Path, tmp_path: Path):
    with pytest.raises(op.OrganizeError, match="--rotate"):
        op.extract_pages(five_page_pdf, tmp_path / "x.pdf", "1", rotate=45)


def test_extract_cli_human(five_page_pdf: Path, tmp_path: Path, capsys):
    out = tmp_path / "cli-extract.pdf"
    rc = op.main(["extract", str(five_page_pdf), "--pages", "1,3-4", "-o", str(out), "--rotate", "180"])
    text = capsys.readouterr().out
    assert rc == 0
    assert "Wrote" in text and "1, 3, 4" in text
    assert "Rotated all extracted pages by 180 degrees" in text
    assert rotations(out) == [180, 180, 180]


# ---------------------------------------------------------------------------
# rotate
# ---------------------------------------------------------------------------


def test_rotate_selected_pages(five_page_pdf: Path, tmp_path: Path):
    out = tmp_path / "rotated.pdf"
    result = op.rotate_pdf(five_page_pdf, out, 90, pages_spec="2-3,5")
    assert result["page_count"] == 5
    assert result["rotated_pages"] == [2, 3, 5]
    assert rotations(out) == [0, 90, 90, 0, 90]
    assert heights(out) == [701.0, 702.0, 703.0, 704.0, 705.0]


def test_rotate_all_pages_negative_angle(five_page_pdf: Path, tmp_path: Path):
    out = tmp_path / "rotated-all.pdf"
    result = op.rotate_pdf(five_page_pdf, out, -90)
    assert result["rotated_pages"] == [1, 2, 3, 4, 5]
    assert rotations(out) == [270] * 5


def test_rotate_accumulates_existing_rotation(five_page_pdf: Path, tmp_path: Path):
    once = tmp_path / "once.pdf"
    twice = tmp_path / "twice.pdf"
    op.rotate_pdf(five_page_pdf, once, 90, pages_spec="1")
    op.rotate_pdf(once, twice, 180, pages_spec="1")
    assert rotations(twice) == [270, 0, 0, 0, 0]


def test_rotate_validation_errors(five_page_pdf: Path, tmp_path: Path):
    with pytest.raises(op.OrganizeError, match="must differ"):
        op.rotate_pdf(five_page_pdf, five_page_pdf, 90)
    with pytest.raises(op.OrganizeError, match="--angle"):
        op.rotate_pdf(five_page_pdf, tmp_path / "x.pdf", 45)
    with pytest.raises(op.OrganizeError, match="out of bounds"):
        op.rotate_pdf(five_page_pdf, tmp_path / "x.pdf", 90, pages_spec="9")


def test_rotate_cli_json(five_page_pdf: Path, tmp_path: Path, capsys):
    out = tmp_path / "cli-rot.pdf"
    rc = op.main(["rotate", str(five_page_pdf), "--pages", "2", "--angle", "270", "-o", str(out), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert data["rotated_pages"] == [2]
    assert data["angle"] == 270
    assert rotations(out) == [0, 270, 0, 0, 0]


def test_direct_script_execution(tmp_path: Path):
    """The CLI works as a standalone script: python organize_pdf.py ..."""
    import subprocess

    source = make_pdf(tmp_path / "src.pdf", [701, 702])
    out = tmp_path / "out.pdf"
    script = PDF_SCRIPTS / "organize_pdf.py"
    result = subprocess.run(
        [sys.executable, str(script), "merge", str(out), str(source), "--json"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert result.returncode == 0, result.stderr
    data = json.loads(result.stdout)
    assert data["pages"] == 2
    assert heights(out) == [701.0, 702.0]


def test_atomic_writes_leave_no_temp_files(five_page_pdf: Path, tmp_path: Path):
    out_dir = tmp_path / "atomic"
    op.split_pdf(five_page_pdf, out_dir, every=2)
    assert not [p for p in out_dir.iterdir() if p.suffix == ".tmp"]
    out = tmp_path / "atomic" / "extract.pdf"
    op.extract_pages(five_page_pdf, out, "1")
    assert not [p for p in out.parent.iterdir() if p.suffix == ".tmp"]
