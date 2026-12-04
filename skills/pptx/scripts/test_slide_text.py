import sys
import tempfile
import unittest
import zipfile
from pathlib import Path

from pptx import Presentation
from pptx.enum.shapes import PROG_ID
from pptx.package import Package
from pptx.util import Inches

sys.path.insert(0, str(Path(__file__).resolve().parent))
import slide_text


MATH_XML = (
    '<a14:m><m:oMathPara xmlns:m="http://schemas.openxmlformats.org/officeDocument/2006/math">'
    "<m:oMath><m:r><m:t>E=mc^2</m:t></m:r></m:oMath></m:oMathPara></a14:m>"
)

EMPTY_MATH_XML = (
    '<a14:m><m:oMathPara xmlns:m="http://schemas.openxmlformats.org/officeDocument/2006/math">'
    "<m:oMath/></m:oMathPara></a14:m>"
)


def _textbox_xml(sid: int, y: int, body: str) -> str:
    return (
        f'<p:sp><p:nvSpPr><p:cNvPr id="{sid}" name="TextBox {sid}"/>'
        "<p:cNvSpPr txBox=\"1\"/><p:nvPr/></p:nvSpPr>"
        f'<p:spPr><a:xfrm><a:off x="914400" y="{y}"/><a:ext cx="3657600" cy="457200"/></a:xfrm>'
        '<a:prstGeom prst="rect"><a:avLst/></a:prstGeom></p:spPr>'
        f"<p:txBody><a:bodyPr/><a:lstStyle/><a:p>{body}</a:p></p:txBody></p:sp>"
    )


def _alt_content_xml(sid: int, y: int, body: str) -> str:
    return (
        '<mc:AlternateContent xmlns:mc="http://schemas.openxmlformats.org/markup-compatibility/2006">'
        '<mc:Choice xmlns:a14="http://schemas.microsoft.com/office/drawing/2010/main" Requires="a14">'
        + _textbox_xml(sid, y, body)
        + "</mc:Choice><mc:Fallback>"
        + _textbox_xml(sid, y, "<a:r><a:t>[picture of the equation]</a:t></a:r>")
        + "</mc:Fallback></mc:AlternateContent>"
    )


def _inject_slide_xml(base_pptx: Path, out_pptx: Path, extra_shapes_xml: str) -> None:
    with zipfile.ZipFile(base_pptx) as zi, zipfile.ZipFile(out_pptx, "w") as zo:
        for item in zi.infolist():
            data = zi.read(item)
            if item.filename == "ppt/slides/slide1.xml":
                data = data.decode().replace("</p:spTree>", extra_shapes_xml + "</p:spTree>").encode()
            zo.writestr(item, data)


class SlideTextEquationsAndOleTests(unittest.TestCase):
    def test_equation_only_and_inline_equation_in_alternate_content(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            base_pptx = tmp_path / "base.pptx"
            eq_pptx = tmp_path / "equation.pptx"

            prs = Presentation()
            slide = prs.slides.add_slide(prs.slide_layouts[5])
            slide.shapes.title.text = "Results"
            prs.save(base_pptx)

            shapes_xml = _alt_content_xml(10, 1828800, MATH_XML) + _alt_content_xml(
                11, 2743200, "<a:r><a:t>Energy: </a:t></a:r>" + MATH_XML
            )
            _inject_slide_xml(base_pptx, eq_pptx, shapes_xml)

            deck = Package.open(str(eq_pptx)).main_document_part.presentation
            output = slide_text.slide_text(deck.slides[0], 1)

            self.assertIn("# Results", output)
            self.assertIn("[equation: E=mc^2]", output)
            self.assertIn("Energy: [equation: E=mc^2]", output)
            self.assertNotIn("[picture of the equation]", output)

    def test_equation_without_math_text_emits_fallback_marker(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            base_pptx = tmp_path / "base.pptx"
            eq_pptx = tmp_path / "empty_eq.pptx"

            prs = Presentation()
            slide = prs.slides.add_slide(prs.slide_layouts[5])
            slide.shapes.title.text = "Formula"
            prs.save(base_pptx)

            _inject_slide_xml(base_pptx, eq_pptx, _alt_content_xml(12, 1828800, EMPTY_MATH_XML))

            deck = Package.open(str(eq_pptx)).main_document_part.presentation
            output = slide_text.slide_text(deck.slides[0], 1)

            self.assertIn("[equation: render the slide to see it]", output)

    def test_embedded_ole_object_emits_marker_with_prog_id(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            base_pptx = tmp_path / "base.pptx"
            ole_pptx = tmp_path / "ole.pptx"

            prs = Presentation()
            slide = prs.slides.add_slide(prs.slide_layouts[5])
            slide.shapes.title.text = "Results"
            prs.save(base_pptx)

            slide.shapes.add_ole_object(str(base_pptx), PROG_ID.PPTX, Inches(1), Inches(2))
            prs.save(ole_pptx)

            deck = Package.open(str(ole_pptx)).main_document_part.presentation
            output = slide_text.slide_text(deck.slides[0], 1)

            self.assertIn("# Results", output)
            self.assertIn("[embedded object (PowerPoint.Show.12): render the slide to see it]", output)

    def test_regular_text_and_title_unchanged(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            deck_path = Path(tmp) / "plain.pptx"
            prs = Presentation()
            slide = prs.slides.add_slide(prs.slide_layouts[1])
            slide.shapes.title.text = "Overview"
            slide.placeholders[1].text = "First line\vSecond line"
            prs.save(deck_path)

            deck = Package.open(str(deck_path)).main_document_part.presentation
            output = slide_text.slide_text(deck.slides[0], 1)

            self.assertEqual(output, "<!-- Slide number: 1 -->\n# Overview\nFirst line\nSecond line")


if __name__ == "__main__":
    unittest.main()
