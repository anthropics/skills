"""Tests for skills/skill-creator/scripts/verify_skill.py."""

from __future__ import annotations

import contextlib
import io
import json
import stat
import sys
import zipfile
from pathlib import Path

import pytest

SKILL_CREATOR_DIR = Path(__file__).resolve().parents[1]
if str(SKILL_CREATOR_DIR) not in sys.path:
    sys.path.insert(0, str(SKILL_CREATOR_DIR))

from scripts.package_skill import package_skill  # noqa: E402
from scripts import verify_skill as vp  # noqa: E402

VALID_SKILL_MD = """---
name: my-skill
description: A test skill used to verify .skill archives.
---

# My Skill

Do the thing carefully.
"""


def make_skill_dir(root: Path, name: str = "my-skill") -> Path:
    skill_dir = root / name
    (skill_dir / "scripts").mkdir(parents=True)
    (skill_dir / "references").mkdir()
    (skill_dir / "SKILL.md").write_text(VALID_SKILL_MD.replace("my-skill", name), encoding="utf-8")
    (skill_dir / "scripts" / "run.py").write_text("print('hello')\n", encoding="utf-8")
    (skill_dir / "references" / "guide.md").write_text("# Guide\n", encoding="utf-8")
    return skill_dir


def make_zip(path: Path, entries: list[tuple[str, bytes | str]]) -> Path:
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as zf:
        for name, data in entries:
            zf.writestr(name, data)
    return path


def write_valid_archive(tmp_path: Path, name: str = "my-skill", filename: str | None = None) -> Path:
    skill_dir = make_skill_dir(tmp_path / "src", name)
    out_dir = tmp_path / "dist"
    with contextlib.redirect_stdout(io.StringIO()):
        archive = package_skill(skill_dir, out_dir)
    assert archive is not None
    if filename and archive.name != filename:
        renamed = archive.with_name(filename)
        archive.rename(renamed)
        archive = renamed
    return Path(archive)


def codes(issues) -> set[str]:
    return {issue.code for issue in issues}


# ---------------------------------------------------------------------------
# Valid archives
# ---------------------------------------------------------------------------


def test_packaged_skill_verifies(tmp_path: Path):
    archive = write_valid_archive(tmp_path)
    report = vp.verify_skill_archive(archive)
    assert report.valid, [e.to_dict() for e in report.errors]
    assert report.warnings == []
    assert report.name == "my-skill"
    assert report.sha256 is not None and len(report.sha256) == 64
    assert report.archive_bytes == archive.stat().st_size
    assert report.total_uncompressed > 0
    paths = {f["path"] for f in report.files}
    assert paths == {
        "my-skill/SKILL.md",
        "my-skill/scripts/run.py",
        "my-skill/references/guide.md",
    }


def test_cli_outputs_human_summary(tmp_path: Path, capsys):
    archive = write_valid_archive(tmp_path)
    rc = vp.main([str(archive)])
    out = capsys.readouterr().out
    assert rc == 0
    assert "OK" in out and "my-skill" in out
    assert "Result: VALID" in out
    assert "sha256" in out


def test_cli_json_output(tmp_path: Path, capsys):
    archive = write_valid_archive(tmp_path)
    rc = vp.main([str(archive), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert data["valid"] is True
    assert data["name"] == "my-skill"
    assert data["extracted_to"] is None
    assert len(data["files"]) == 3
    assert data["errors"] == []


def test_renamed_archive_only_warns(tmp_path: Path):
    archive = write_valid_archive(tmp_path, filename="renamed.skill")
    report = vp.verify_skill_archive(archive)
    assert report.valid
    assert codes(report.warnings) == {"name-stem-mismatch"}
    assert report.name == "my-skill"


# ---------------------------------------------------------------------------
# Layout and SKILL.md validation
# ---------------------------------------------------------------------------


def test_flat_archive_is_rejected(tmp_path: Path):
    archive = make_zip(
        tmp_path / "flat.skill",
        [("SKILL.md", VALID_SKILL_MD.replace("my-skill", "flat")), ("scripts/run.py", "x = 1\n")],
    )
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "missing-top-level-directory" in codes(report.errors)


def test_multiple_top_level_folders_rejected(tmp_path: Path):
    archive = make_zip(
        tmp_path / "multi.skill",
        [
            ("one/SKILL.md", VALID_SKILL_MD.replace("my-skill", "one")),
            ("two/SKILL.md", VALID_SKILL_MD.replace("my-skill", "two")),
        ],
    )
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "multiple-top-level-folders" in codes(report.errors)


def test_empty_archive_rejected(tmp_path: Path):
    archive = make_zip(tmp_path / "empty.skill", [])
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "empty-archive" in codes(report.errors)


def test_missing_skill_md_rejected(tmp_path: Path):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [("my-skill/scripts/run.py", "print('hi')\n")],
    )
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "skill-md-missing" in codes(report.errors)


def test_invalid_frontmatter_rejected(tmp_path: Path):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [("my-skill/SKILL.md", "---\nname: my-skill\ndescription: Uses <angle> brackets.\n---\n\nBody\n")],
    )
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "skill-md-invalid" in codes(report.errors)
    assert any("angle brackets" in e.message for e in report.errors)


def test_name_folder_mismatch_rejected(tmp_path: Path):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [("my-skill/SKILL.md", VALID_SKILL_MD.replace("name: my-skill", "name: other-skill"))],
    )
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "name-folder-mismatch" in codes(report.errors)


# ---------------------------------------------------------------------------
# Unsafe paths, symlinks, duplicates, artifacts, size limits
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "bad_name",
    [
        "../evil.txt",
        "my-skill/../../evil.txt",
        "/etc/passwd",
        "C:/Windows/evil.txt",
        "my-skill//double.txt",
        "./my-skill/relative.txt",
    ],
)
def test_unsafe_member_paths_rejected(tmp_path: Path, bad_name: str):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [
            ("my-skill/SKILL.md", VALID_SKILL_MD),
            (bad_name, "evil"),
        ],
    )
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "unsafe-path" in codes(report.errors)
    assert any(e.member == bad_name for e in report.errors if e.code == "unsafe-path")


@pytest.mark.parametrize(
    ("name", "expected_fragment"),
    [
        ("", "empty name"),
        ("my-skill/evil\x00.txt", "NUL"),
        ("my-skill\\..\\evil.txt", "backslash"),
        ("/abs.txt", "absolute"),
        ("C:/drive.txt", "drive letter"),
        ("a/../b.txt", "'..'"),
        ("a/./b.txt", "empty or '.'"),
        ("a//b.txt", "empty or '.'"),
    ],
)
def test_unsafe_member_reason_helper(name: str, expected_fragment: str):
    reason = vp._unsafe_member_reason(name)
    assert reason is not None and expected_fragment in reason


def test_unsafe_member_reason_accepts_normal_paths():
    assert vp._unsafe_member_reason("my-skill/SKILL.md") is None
    assert vp._unsafe_member_reason("my-skill/scripts/run.py") is None
    assert vp._unsafe_member_reason("my-skill/references/") is None


def test_symlink_member_rejected(tmp_path: Path):
    archive = tmp_path / "my-skill.skill"
    with zipfile.ZipFile(archive, "w") as zf:
        zf.writestr("my-skill/SKILL.md", VALID_SKILL_MD)
        link = zipfile.ZipInfo("my-skill/link")
        link.external_attr = (stat.S_IFLNK | 0o777) << 16
        zf.writestr(link, "/etc/passwd")
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "symlink-member" in codes(report.errors)


def test_duplicate_member_rejected(tmp_path: Path):
    archive = tmp_path / "my-skill.skill"
    with zipfile.ZipFile(archive, "w") as zf:
        zf.writestr("my-skill/SKILL.md", VALID_SKILL_MD)
        zf.writestr("my-skill/SKILL.md", VALID_SKILL_MD)
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "duplicate-member" in codes(report.errors)


@pytest.mark.parametrize(
    "artifact",
    [
        "my-skill/__pycache__/run.cpython-314.pyc",
        "my-skill/scripts/__pycache__/x.pyc",
        "my-skill/node_modules/pkg/index.js",
        "my-skill/.DS_Store",
        "my-skill/scripts/run.pyc",
        "my-skill/evals/evals.json",
    ],
)
def test_packaging_artifacts_rejected(tmp_path: Path, artifact: str):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [("my-skill/SKILL.md", VALID_SKILL_MD), (artifact, "junk")],
    )
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "excluded-artifact" in codes(report.errors)
    assert any(e.member == artifact for e in report.errors if e.code == "excluded-artifact")


def test_nested_evals_dir_is_not_treated_as_artifact(tmp_path: Path):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [
            ("my-skill/SKILL.md", VALID_SKILL_MD),
            ("my-skill/scripts/evals/helper.py", "x = 1\n"),
        ],
    )
    report = vp.verify_skill_archive(archive)
    assert report.valid, [e.to_dict() for e in report.errors]


def test_limits_are_enforced(tmp_path: Path):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [("my-skill/SKILL.md", VALID_SKILL_MD), ("my-skill/scripts/big.py", "x" * 500)],
    )
    report = vp.verify_skill_archive(archive, max_member_bytes=100)
    assert not report.valid
    assert "member-too-large" in codes(report.errors)

    report = vp.verify_skill_archive(archive, max_uncompressed_bytes=50)
    assert not report.valid
    assert "archive-too-large-uncompressed" in codes(report.errors)

    report = vp.verify_skill_archive(archive, max_archive_bytes=10)
    assert not report.valid
    assert "archive-too-large" in codes(report.errors)


def test_zip_bomb_ratio_rejected(tmp_path: Path):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [
            ("my-skill/SKILL.md", VALID_SKILL_MD),
            ("my-skill/bomb.bin", b"\0" * (2 * 1024 * 1024)),
        ],
    )
    report = vp.verify_skill_archive(archive)
    assert not report.valid
    assert "suspicious-compression-ratio" in codes(report.errors)
    assert any(e.member == "my-skill/bomb.bin" for e in report.errors)


def test_missing_archive_and_not_a_zip(tmp_path: Path):
    report = vp.verify_skill_archive(tmp_path / "nope.skill")
    assert codes(report.errors) == {"archive-missing"}

    bogus = tmp_path / "bogus.skill"
    bogus.write_text("this is not a zip", encoding="utf-8")
    report = vp.verify_skill_archive(bogus)
    assert codes(report.errors) == {"not-a-zip"}


# ---------------------------------------------------------------------------
# Safe extraction
# ---------------------------------------------------------------------------


def test_extract_valid_archive(tmp_path: Path):
    archive = write_valid_archive(tmp_path)
    dest = tmp_path / "installed"
    report, extracted = vp.extract_skill_archive(archive, dest)
    assert report.valid
    assert extracted == (dest / "my-skill").resolve()
    assert (extracted / "SKILL.md").is_file()
    assert (extracted / "scripts" / "run.py").read_text(encoding="utf-8") == "print('hello')\n"
    assert (extracted / "references" / "guide.md").is_file()


def test_extract_refuses_existing_target_without_overwrite(tmp_path: Path):
    archive = write_valid_archive(tmp_path)
    dest = tmp_path / "installed"
    _report, extracted = vp.extract_skill_archive(archive, dest)
    assert extracted is not None

    report, second = vp.extract_skill_archive(archive, dest)
    assert not report.valid
    assert second is None
    assert "extract-target-exists" in codes(report.errors)

    report, second = vp.extract_skill_archive(archive, dest, overwrite=True)
    assert report.valid
    assert second == extracted


def test_extract_never_writes_traversal_archive(tmp_path: Path):
    evil_dir = tmp_path / "evil"
    evil_dir.mkdir()
    archive = make_zip(
        evil_dir / "my-skill.skill",
        [
            ("my-skill/SKILL.md", VALID_SKILL_MD),
            ("../escaped.txt", "owned"),
        ],
    )
    dest = tmp_path / "out"
    report, extracted = vp.extract_skill_archive(archive, dest)
    assert not report.valid
    assert extracted is None
    assert not (dest / "escaped.txt").exists()
    assert not (tmp_path / "escaped.txt").exists()
    assert not (dest / "my-skill").exists()


def test_extract_never_writes_artifact_archive(tmp_path: Path):
    archive = make_zip(
        tmp_path / "my-skill.skill",
        [("my-skill/SKILL.md", VALID_SKILL_MD), ("my-skill/__pycache__/x.pyc", "junk")],
    )
    dest = tmp_path / "out"
    report, extracted = vp.extract_skill_archive(archive, dest)
    assert not report.valid
    assert extracted is None
    assert not dest.exists()


def test_cli_extract_reports_extracted_path(tmp_path: Path, capsys):
    archive = write_valid_archive(tmp_path)
    dest = tmp_path / "cli-installed"
    rc = vp.main([str(archive), "--extract", str(dest), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert data["valid"] is True
    assert Path(data["extracted_to"]) == (dest / "my-skill").resolve()
    assert (dest / "my-skill" / "SKILL.md").is_file()


def test_cli_overwrite_requires_extract(tmp_path: Path):
    archive = write_valid_archive(tmp_path)
    with pytest.raises(SystemExit) as exc:
        vp.main([str(archive), "--overwrite"])
    assert exc.value.code == 2


def test_direct_script_execution(tmp_path: Path):
    """The script also works via `python verify_skill.py ...` (direct path import)."""
    import subprocess

    archive = write_valid_archive(tmp_path)
    script = SKILL_CREATOR_DIR / "scripts" / "verify_skill.py"
    result = subprocess.run(
        [sys.executable, str(script), str(archive), "--json"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert result.returncode == 0, result.stderr
    data = json.loads(result.stdout)
    assert data["valid"] is True
    assert data["name"] == "my-skill"
