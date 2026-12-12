"""Exercise the PDF field info CLI using generated AcroForm templates."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from pypdf import PdfReader, PdfWriter
from pypdf.generic import ArrayObject, DictionaryObject, NameObject, NumberObject, TextStringObject


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "extract_form_field_info.py"


def write_template(path, left, choice=False):
    writer = PdfWriter()
    page = writer.add_blank_page(width=300, height=300)
    widget = DictionaryObject({
        NameObject("/Type"): NameObject("/Annot"),
        NameObject("/Subtype"): NameObject("/Widget"),
        NameObject("/FT"): NameObject("/Ch" if choice else "/Tx"),
        NameObject("/T"): TextStringObject("first_name"),
        NameObject("/Rect"): ArrayObject([NumberObject(n) for n in (left, 80, 240, 105)]),
        NameObject("/P"): page.indirect_reference,
    })
    if choice:
        widget[NameObject("/Opt")] = ArrayObject([
            ArrayObject([TextStringObject(value), TextStringObject(label)])
            for value, label in (("A", "First"), ("B", "Second"))
        ])
    annotation = writer.add_annotation(page, widget)
    writer.root_object[NameObject("/AcroForm")] = DictionaryObject({
        NameObject("/Fields"): ArrayObject([annotation.indirect_reference]),
    })
    writer.write(path)


class TemplateInfoTests(unittest.TestCase):
    def setUp(self):
        workspace = TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.workspace = Path(workspace.name)
        write_template(self.workspace / "form.pdf", left=50)

    def run_cli(self, *args, no_pdf_reader=False):
        env = os.environ.copy()
        if no_pdf_reader:
            stub = self.workspace / "pypdf.py"
            stub.write_text(
                'def PdfReader(*args):\n    raise AssertionError("Unexpected PDF parsing")\n',
                encoding="utf-8",
            )
            env["PYTHONPATH"] = str(self.workspace)
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args], cwd=self.workspace,
            env=env, capture_output=True, text=True,
        )

    def read_json(self, name):
        return json.loads((self.workspace / name).read_text(encoding="utf-8"))

    def export(self):
        result = self.run_cli("form.pdf", "template.json", "--export-template-info")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_default_and_identical_template_reuse(self):
        result = self.run_cli("form.pdf", "fresh.json")
        self.assertEqual(result.returncode, 0, result.stderr)
        original_fields = self.read_json("fresh.json")
        self.assertEqual(original_fields, [{
            "field_id": "first_name", "type": "text", "page": 1,
            "rect": [50, 80, 240, 105],
        }])
        self.export()
        self.assertEqual(self.read_json("template.json")["fields"], original_fields)
        shutil.copyfile(self.workspace / "form.pdf", self.workspace / "renamed.pdf")
        result = self.run_cli("renamed.pdf", "reused.json", "--reuse-template-info",
                              "template.json", no_pdf_reader=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.read_json("reused.json"), original_fields)

    def test_edited_fields_are_reused(self):
        self.export()
        template = self.read_json("template.json")
        template["fields"][0]["rect"][0] = 51
        (self.workspace / "template.json").write_text(json.dumps(template), encoding="utf-8")
        result = self.run_cli("form.pdf", "reused.json", "--reuse-template-info", "template.json")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.read_json("reused.json"), template["fields"])

    def test_same_field_name_but_different_layout_is_rejected(self):
        self.export()
        write_template(self.workspace / "similar.pdf", left=60)
        result = self.run_cli("similar.pdf", "reused.json", "--reuse-template-info", "template.json")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("does not match this PDF", result.stderr)
        self.assertFalse((self.workspace / "reused.json").exists())

    def test_opt_in_modes_do_not_replace_existing_paths(self):
        self.export()
        unrelated = self.workspace / "unrelated.json"
        unrelated.write_bytes(b"unrelated")
        original = {n: (self.workspace / n).read_bytes()
                    for n in ("form.pdf", "template.json", "unrelated.json")}
        for path in original:
            for flags in (("--export-template-info",), ("--reuse-template-info", "template.json")):
                with self.subTest(path=path, flags=flags):
                    result = self.run_cli("form.pdf", path, *flags)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual((self.workspace / path).read_bytes(), original[path])

    def run_fill(self, fields, *args, input_pdf="form.pdf", reuse=True):
        values_path = self.workspace / "values.json"
        values_path.write_text(json.dumps(fields), encoding="utf-8")
        env = os.environ.copy()
        if reuse:
            # Fail if the fill CLI tries to call the full extraction function again.
            (self.workspace / "sitecustomize.py").write_text(
                f"import sys\nsys.path.insert(0, {str(SCRIPT.parent)!r})\n"
                "import extract_form_field_info\n"
                "def unexpected_extraction(*args):\n"
                "    raise AssertionError('Unexpected field extraction')\n"
                "extract_form_field_info.get_field_info = unexpected_extraction\n",
                encoding="utf-8",
            )
            deps = env.get("PYTHONPATH")
            env["PYTHONPATH"] = str(self.workspace) + (os.pathsep + deps if deps else "")
            args = (*args, "--reuse-template-info", "template.json")
        return subprocess.run(
            [sys.executable, str(SCRIPT.with_name("fill_fillable_fields.py")),
             input_pdf, "values.json", *args], cwd=self.workspace,
            env=env, capture_output=True, text=True,
        )

    def test_fill_reuses_verified_info_and_writes_value(self):
        self.export()
        fields = [{"field_id": "first_name", "page": 1, "value": "Ada"}]
        for reuse, dest in ((False, "default.pdf"), (True, "filled.pdf")):
            with self.subTest(reuse=reuse):
                result = self.run_fill(fields, dest, reuse=reuse)
                self.assertEqual(result.returncode, 0, result.stderr)
                reader = PdfReader(self.workspace / dest)
                self.assertEqual(reader.get_fields()["first_name"]["/V"], "Ada")

    def test_fill_rejects_stale_cache_and_fabricated_targets(self):
        self.export()
        write_template(self.workspace / "similar.pdf", left=51)
        fields = [{"field_id": "first_name", "page": 1, "value": "Ada"}]
        result = self.run_fill(fields, "filled.pdf", input_pdf="similar.pdf")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("does not match this PDF", result.stderr)
        self.assertFalse((self.workspace / "filled.pdf").exists())

        template = self.read_json("template.json")
        for field_id, page in (("not_present", 1), ("first_name", 2)):
            template["fields"][0].update(field_id=field_id, page=page)
            (self.workspace / "template.json").write_text(json.dumps(template), encoding="utf-8")
            fields[0].update(field_id=field_id, page=page)
            result = self.run_fill(fields, "filled.pdf")
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((self.workspace / "filled.pdf").exists())

    def test_fill_uses_edited_choice_list_but_checks_actual_pdf_options(self):
        write_template(self.workspace / "form.pdf", left=50, choice=True)
        self.export()
        template = self.read_json("template.json")
        template["fields"][0]["choice_options"] = [
            {"value": "B", "text": "Second"}, {"value": "X", "text": "Nonexistent"},
        ]
        (self.workspace / "template.json").write_text(json.dumps(template), encoding="utf-8")

        for value in ("A", "X"):
            fields = [{"field_id": "first_name", "page": 1, "value": value}]
            result = self.run_fill(fields, "filled.pdf")
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((self.workspace / "filled.pdf").exists())
        fields[0]["value"] = "B"
        result = self.run_fill(fields, "filled.pdf")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(PdfReader(self.workspace / "filled.pdf").get_fields()["first_name"]["/V"], "B")

    def test_unknown_version_and_invalid_json_are_rejected(self):
        for content in ('{"schema_version": 2}', "{"):
            with self.subTest(content=content):
                (self.workspace / "template.json").write_text(content, encoding="utf-8")
                result = self.run_cli("form.pdf", "reused.json", "--reuse-template-info", "template.json")
                self.assertNotEqual(result.returncode, 0)
                self.assertFalse((self.workspace / "reused.json").exists())


if __name__ == "__main__":
    unittest.main()
