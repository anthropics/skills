"""Regression test for https://github.com/anthropics/skills/issues/2281.

thumbnail.py rendered slides only through LibreOffice (soffice + pdftoppm),
so visual QA could not use a closer renderer (ONLYOFFICE, PowerPoint, ...).
convert_to_images() now honours PPTX_RENDER_CMD: a shell-style command line
in which "{input}" is replaced with the .pptx path and "{output_dir}" with
the directory the command must write one image per slide into. When the
variable is unset, the LibreOffice path is unchanged.

Run manually from this directory:
    python test_thumbnail.py

Requires: Pillow (images) and defusedxml (thumbnail.py import).
"""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))

import thumbnail  # noqa: E402


def _make_image(path):
    Image.new("RGB", (10, 10), color="white").save(path, "JPEG")


def _write_render_script(path, body):
    path.write_text(
        "import sys\n"
        "from pathlib import Path\n"
        "from PIL import Image\n"
        f"{body}\n",
        encoding="utf-8",
    )


def _render_command(script):
    return f"{sys.executable} {script} {{input}} {{output_dir}}"


def test_custom_command_renders_slides():
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        script = tmp_path / "render.py"
        _write_render_script(
            script,
            "outdir = Path(sys.argv[2])\n"
            "for name in ('slide-1.jpg', 'slide-2.jpg', 'slide-10.jpg'):\n"
            "    Image.new('RGB', (10, 10), color='white').save(outdir / name, 'JPEG')\n",
        )
        outdir = tmp_path / "out"
        outdir.mkdir()
        old = os.environ.get(thumbnail.CUSTOM_RENDER_CMD_ENV_VAR)
        os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = _render_command(script)
        try:
            images = thumbnail.convert_to_images(Path("deck.pptx"), outdir)
        finally:
            if old is None:
                del os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR]
            else:
                os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = old
        assert [p.name for p in images] == ["slide-1.jpg", "slide-2.jpg", "slide-10.jpg"]


def test_custom_command_placeholders_substituted():
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        script = tmp_path / "render.py"
        seen = tmp_path / "seen.txt"
        _write_render_script(
            script,
            f"Path({str(seen)!r}).write_text(sys.argv[1] + chr(10) + sys.argv[2], encoding='utf-8')\n"
            "Image.new('RGB', (10, 10), color='white').save(Path(sys.argv[2]) / 'slide-1.jpg', 'JPEG')\n",
        )
        outdir = tmp_path / "out"
        outdir.mkdir()
        pptx = tmp_path / "deck.pptx"
        pptx.write_bytes(b"fake")
        old = os.environ.get(thumbnail.CUSTOM_RENDER_CMD_ENV_VAR)
        os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = _render_command(script)
        try:
            thumbnail.convert_to_images(pptx, outdir)
        finally:
            if old is None:
                del os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR]
            else:
                os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = old
        assert seen.read_text(encoding="utf-8").splitlines() == [str(pptx), str(outdir)]


def test_custom_command_failure_raises():
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        script = tmp_path / "render.py"
        _write_render_script(
            script,
            "print('boom', file=sys.stderr)\n"
            "sys.exit(3)\n",
        )
        outdir = tmp_path / "out"
        outdir.mkdir()
        old = os.environ.get(thumbnail.CUSTOM_RENDER_CMD_ENV_VAR)
        os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = _render_command(script)
        try:
            try:
                thumbnail.convert_to_images(Path("deck.pptx"), outdir)
            except RuntimeError as e:
                assert "Custom render command failed: boom" in str(e)
            else:
                raise AssertionError("expected RuntimeError")
        finally:
            if old is None:
                del os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR]
            else:
                os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = old


def test_custom_command_no_images_raises():
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        script = tmp_path / "render.py"
        _write_render_script(script, "pass\n")
        outdir = tmp_path / "out"
        outdir.mkdir()
        old = os.environ.get(thumbnail.CUSTOM_RENDER_CMD_ENV_VAR)
        os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = _render_command(script)
        try:
            try:
                thumbnail.convert_to_images(Path("deck.pptx"), outdir)
            except RuntimeError as e:
                assert "no slide images" in str(e)
            else:
                raise AssertionError("expected RuntimeError")
        finally:
            if old is None:
                del os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR]
            else:
                os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = old


def test_default_path_still_uses_soffice():
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        outdir = tmp_path / "out"
        outdir.mkdir()
        pptx = tmp_path / "deck.pptx"
        pptx.write_bytes(b"fake")
        calls = {}

        def fake_soffice(args, **kwargs):
            calls["soffice"] = args
            (outdir / "deck.pdf").write_bytes(b"%PDF-fake")
            return subprocess.CompletedProcess(args, 0, stdout="", stderr="")

        def fake_run(argv, **kwargs):
            calls["pdftoppm"] = argv
            _make_image(outdir / "slide-1.jpg")
            _make_image(outdir / "slide-2.jpg")
            return subprocess.CompletedProcess(argv, 0, stdout="", stderr="")

        real_soffice = thumbnail.run_soffice
        real_run = thumbnail.subprocess.run
        thumbnail.run_soffice = fake_soffice
        thumbnail.subprocess.run = fake_run
        old = os.environ.pop(thumbnail.CUSTOM_RENDER_CMD_ENV_VAR, None)
        try:
            images = thumbnail.convert_to_images(pptx, outdir)
        finally:
            thumbnail.run_soffice = real_soffice
            thumbnail.subprocess.run = real_run
            if old is not None:
                os.environ[thumbnail.CUSTOM_RENDER_CMD_ENV_VAR] = old
        assert [p.name for p in images] == ["slide-1.jpg", "slide-2.jpg"]
        assert calls["soffice"][:3] == ["--headless", "--convert-to", "pdf"]
        assert calls["pdftoppm"][0] == "pdftoppm"


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    failed = 0
    for test in tests:
        try:
            test()
        except Exception as e:  # noqa: BLE001 - report and keep going
            failed += 1
            print(f"FAIL {test.__name__}: {e!r}")
        else:
            print(f"PASS {test.__name__}")
    print(f"{len(tests) - failed}/{len(tests)} passed")
    sys.exit(1 if failed else 0)
