"""Regression test for https://github.com/anthropics/skills/issues/2285.

fill_fillable_fields.py used to set /NeedAppearances true unconditionally,
which makes poppler-based renderers (pdftoppm, pdftocairo) draw a selected
radio button or checkbox without its selection mark. The fix only sets the
flag for forms without button fields.

Run manually from this directory:
    python test_fill_fillable_fields.py

Requires: pypdf, reportlab, Pillow, and pdftoppm on PATH.
"""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from PIL import Image
from pypdf import PdfReader
from reportlab.lib.pagesizes import letter
from reportlab.pdfgen import canvas

from extract_form_field_info import get_field_info
from fill_fillable_fields import fill_pdf_fields

DPI = 150
SCALE = DPI / 72.0
PAGE_H_PX = int(792 * SCALE)


def build_form(path, with_buttons=True):
    c = canvas.Canvas(str(path), pagesize=letter)
    if with_buttons:
        for value, y in (("a", 650), ("b", 620), ("c", 590)):
            c.acroForm.radio(name="choice", tooltip="choice", value=value,
                             x=100, y=y, buttonStyle="circle",
                             shape="circle", size=14, selected=False)
        c.acroForm.checkbox(name="agree", tooltip="agree", x=100, y=540,
                            size=14)
    c.acroForm.textfield(name="fullname", tooltip="fullname", x=100, y=500,
                         width=200, height=20)
    c.showPage()
    c.save()


def centre_darkness(image, x_pt, y_pt, half=4):
    cx = int((x_pt + 7) * SCALE)
    cy = PAGE_H_PX - int((y_pt + 7) * SCALE)
    box = image.crop((cx - half, cy - half, cx + half + 1, cy + half + 1))
    px = list(box.getdata())
    return sum(1 for p in px if p < 128) / len(px)


def render(pdf_path, out_prefix):
    subprocess.run(["pdftoppm", "-png", "-r", str(DPI), "-f", "1", "-l", "1",
                    str(pdf_path), str(out_prefix)],
                   check=True, capture_output=True)
    return Image.open(f"{out_prefix}-1.png").convert("L")


def test_button_form(tmp):
    """Selected radio + checkbox must render with their marks."""
    form = tmp / "form.pdf"
    build_form(form, with_buttons=True)
    info = get_field_info(PdfReader(str(form)))
    by_id = {f["field_id"]: f for f in info}
    fill = [
        {"field_id": "choice", "page": 1,
         "value": by_id["choice"]["radio_options"][1]["value"]},
        {"field_id": "agree", "page": 1,
         "value": by_id["agree"]["checked_value"]},
        {"field_id": "fullname", "page": 1, "value": "Ada Lovelace"},
    ]
    fill_json = tmp / "fill.json"
    fill_json.write_text(json.dumps(fill))
    out = tmp / "filled.pdf"
    fill_pdf_fields(str(form), str(fill_json), str(out))

    reader = PdfReader(str(out))
    need_appearances = reader.trailer["/Root"]["/AcroForm"].get("/NeedAppearances")
    # pypdf returns a BooleanObject, so compare by value, not identity.
    assert need_appearances == False, (
        f"expected /NeedAppearances false for button form, got {need_appearances}")

    img = render(out, tmp / "page")
    # Selected radio ("b" at y=620) must show a dark mark; unselected ("a")
    # shows only its outline.
    assert centre_darkness(img, 100, 620) >= 0.15, "selected radio has no mark"
    assert centre_darkness(img, 100, 620) > centre_darkness(img, 100, 650), \
        "selected radio is not darker than unselected radio"
    assert centre_darkness(img, 100, 540) >= 0.15, "checkbox has no check mark"


def test_text_only_form(tmp):
    """Text-only forms keep the old behaviour (/NeedAppearances true)."""
    form = tmp / "text_form.pdf"
    build_form(form, with_buttons=False)
    fill_json = tmp / "text_fill.json"
    fill_json.write_text(json.dumps(
        [{"field_id": "fullname", "page": 1, "value": "Ada Lovelace"}]))
    out = tmp / "text_filled.pdf"
    fill_pdf_fields(str(form), str(fill_json), str(out))

    reader = PdfReader(str(out))
    need_appearances = reader.trailer["/Root"]["/AcroForm"].get("/NeedAppearances")
    # pypdf returns a BooleanObject, so compare by value, not identity.
    assert need_appearances == True, (
        f"expected /NeedAppearances true for text-only form, got {need_appearances}")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        test_button_form(tmp)
        print("PASS: button form renders selected radio + checkbox")
        test_text_only_form(tmp)
        print("PASS: text-only form keeps /NeedAppearances true")
    print("All regression checks passed.")


if __name__ == "__main__":
    main()
