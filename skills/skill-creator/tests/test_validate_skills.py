"""Tests for skills/skill-creator/scripts/validate_skills.py."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
SKILL_CREATOR_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SKILL_CREATOR_DIR / "scripts"))

import validate_skills as vs  # noqa: E402


def write_skill(root: Path, dirname: str, frontmatter: str, body: str = "# Demo\n\nDo the thing.\n") -> Path:
    skill_dir = root / "skills" / dirname
    skill_dir.mkdir(parents=True, exist_ok=True)
    (skill_dir / "SKILL.md").write_text(f"---\n{frontmatter}\n---\n\n{body}", encoding="utf-8")
    return skill_dir


def default_frontmatter(name: str, description: str = "Does useful things when asked.") -> str:
    return f"name: {name}\ndescription: {description}"


def write_marketplace(root: Path, entries: list, plugins: list | None = None) -> Path:
    marketplace = root / ".claude-plugin" / "marketplace.json"
    marketplace.parent.mkdir(parents=True, exist_ok=True)
    if plugins is None:
        plugins = [
            {"name": "example-skills", "source": "./", "skills": entries},
        ]
    marketplace.write_text(json.dumps({"name": "test", "plugins": plugins}, indent=2), encoding="utf-8")
    return marketplace


@pytest.fixture
def catalog(tmp_path: Path) -> Path:
    write_skill(tmp_path, "alpha-skill", default_frontmatter("alpha-skill"))
    write_skill(tmp_path, "beta-skill", default_frontmatter("beta-skill"))
    write_marketplace(tmp_path, ["./skills/alpha-skill", "./skills/beta-skill"])
    return tmp_path


def codes(findings) -> set[str]:
    return {f.code for f in findings}


# ---------------------------------------------------------------------------
# Happy path
# ---------------------------------------------------------------------------


def test_valid_catalog_passes(catalog: Path):
    report = vs.validate_skills(
        catalog / "skills", catalog / ".claude-plugin" / "marketplace.json"
    )
    assert report.ok
    assert report.errors == []
    assert report.warnings == []
    assert [s.directory for s in report.skills] == ["alpha-skill", "beta-skill"]
    assert report.skills[0].name == "alpha-skill"
    assert report.skills[0].description_length == len("Does useful things when asked.")


def test_cli_exit_zero_on_valid_catalog(catalog: Path, capsys):
    rc = vs.main(
        [
            "--skills-dir",
            str(catalog / "skills"),
            "--marketplace",
            str(catalog / ".claude-plugin" / "marketplace.json"),
        ]
    )
    out = capsys.readouterr().out
    assert rc == 0
    assert "PASS" in out
    assert "0 error(s), 0 warning(s)" in out


def test_cli_strict_passes_without_warnings(catalog: Path):
    rc = vs.main(
        [
            "--skills-dir",
            str(catalog / "skills"),
            "--marketplace",
            str(catalog / ".claude-plugin" / "marketplace.json"),
            "--strict",
        ]
    )
    assert rc == 0


def test_bom_is_accepted(tmp_path: Path):
    skill_dir = tmp_path / "skills" / "bom-skill"
    skill_dir.mkdir(parents=True)
    (skill_dir / "SKILL.md").write_text(
        "\ufeff---\nname: bom-skill\ndescription: Handles a UTF-8 BOM.\n---\n\nBody.\n",
        encoding="utf-8",
    )
    result = vs.validate_skill_dir(skill_dir)
    assert result.ok
    assert result.name == "bom-skill"


def test_optional_fields_and_metadata_are_allowed(tmp_path: Path):
    skill_dir = write_skill(
        tmp_path,
        "meta-skill",
        "\n".join(
            [
                "name: meta-skill",
                "description: Uses every optional field.",
                "license: Complete terms in LICENSE.txt",
                "allowed-tools: Bash(git:*) Read",
                "compatibility: Requires python3 and git",
                "metadata:",
                "  author: example",
                "  version: '1.0'",
            ]
        ),
    )
    (skill_dir / "LICENSE.txt").write_text("license", encoding="utf-8")
    result = vs.validate_skill_dir(skill_dir)
    assert result.ok
    assert result.warnings == []


# ---------------------------------------------------------------------------
# SKILL.md / frontmatter structure
# ---------------------------------------------------------------------------


def test_missing_skill_md(tmp_path: Path):
    empty = tmp_path / "skills" / "empty-skill"
    empty.mkdir(parents=True)
    result = vs.validate_skill_dir(empty)
    assert codes(result.errors) == {"skill-md-missing"}


@pytest.mark.parametrize(
    ("content", "expected_code"),
    [
        ("# No frontmatter\n", "frontmatter-missing"),
        ("---\nname: broken\ndescription: no closing fence\n", "frontmatter-unclosed"),
        ("---\nname: [unclosed\n---\n\nBody\n", "frontmatter-invalid-yaml"),
        ("---\n- just\n- a list\n---\n\nBody\n", "frontmatter-not-mapping"),
        ("---\n\n---\n\nBody\n", "frontmatter-not-mapping"),
    ],
)
def test_broken_frontmatter(tmp_path: Path, content: str, expected_code: str):
    skill_dir = tmp_path / "skills" / "broken"
    skill_dir.mkdir(parents=True)
    (skill_dir / "SKILL.md").write_text(content, encoding="utf-8")
    result = vs.validate_skill_dir(skill_dir)
    assert expected_code in codes(result.errors)


def test_unexpected_key_is_rejected(tmp_path: Path):
    skill_dir = write_skill(
        tmp_path,
        "extra-key",
        "name: extra-key\ndescription: Has an extra key.\nauthor: someone",
    )
    result = vs.validate_skill_dir(skill_dir)
    assert codes(result.errors) == {"frontmatter-unexpected-key"}
    assert "author" in result.errors[0].message


def test_missing_name_and_description(tmp_path: Path):
    skill_dir = write_skill(tmp_path, "nothing", "license: MIT")
    result = vs.validate_skill_dir(skill_dir)
    assert codes(result.errors) == {"name-missing", "description-missing"}


def test_non_string_name_and_description(tmp_path: Path):
    skill_dir = write_skill(tmp_path, "wrong-types", "name: 123\ndescription:\n  - a list")
    result = vs.validate_skill_dir(skill_dir)
    assert codes(result.errors) == {"name-type", "description-type"}


def test_empty_name_and_description(tmp_path: Path):
    skill_dir = write_skill(tmp_path, "empty-fields", "name: ''\ndescription: '   '")
    result = vs.validate_skill_dir(skill_dir)
    assert codes(result.errors) == {"name-empty", "description-empty"}


@pytest.mark.parametrize(
    ("name", "expected_code"),
    [
        ("Bad_Name", "name-not-kebab-case"),
        ("UpperCase", "name-not-kebab-case"),
        ("-leading", "name-not-kebab-case"),
        ("trailing-", "name-not-kebab-case"),
        ("double--hyphen", "name-not-kebab-case"),
        ("has space", "name-not-kebab-case"),
        ("a" * 65, "name-too-long"),
    ],
)
def test_invalid_names(tmp_path: Path, name: str, expected_code: str):
    skill_dir = write_skill(tmp_path, name, f"name: '{name}'\ndescription: A description.")
    result = vs.validate_skill_dir(skill_dir)
    assert expected_code in codes(result.errors)


def test_name_directory_mismatch(tmp_path: Path):
    skill_dir = write_skill(tmp_path, "actual-dir", default_frontmatter("other-name"))
    result = vs.validate_skill_dir(skill_dir)
    assert codes(result.errors) == {"name-directory-mismatch"}


def test_description_angle_brackets(tmp_path: Path):
    skill_dir = write_skill(
        tmp_path,
        "angles",
        "name: angles\ndescription: Converts <csv> files into <charts>.",
    )
    result = vs.validate_skill_dir(skill_dir)
    assert codes(result.errors) == {"description-angle-brackets"}


def test_description_length_boundary(tmp_path: Path):
    ok_dir = write_skill(
        tmp_path, "exact-limit", default_frontmatter("exact-limit", "x" * vs.MAX_DESCRIPTION_LENGTH)
    )
    assert vs.validate_skill_dir(ok_dir).ok

    too_long_dir = write_skill(
        tmp_path,
        "over-limit",
        default_frontmatter("over-limit", "x" * (vs.MAX_DESCRIPTION_LENGTH + 1)),
    )
    result = vs.validate_skill_dir(too_long_dir)
    assert codes(result.errors) == {"description-too-long"}
    assert result.description_length == vs.MAX_DESCRIPTION_LENGTH + 1


def test_optional_field_validation(tmp_path: Path):
    skill_dir = write_skill(
        tmp_path,
        "bad-optionals",
        "\n".join(
            [
                "name: bad-optionals",
                "description: Optionals have the wrong type.",
                "license: ''",
                "allowed-tools:",
                "  - Bash",
                "metadata: not-a-mapping",
                f"compatibility: {'c' * (vs.MAX_COMPATIBILITY_LENGTH + 1)}",
            ]
        ),
    )
    result = vs.validate_skill_dir(skill_dir)
    assert codes(result.errors) == {
        "license-type",
        "allowed-tools-type",
        "metadata-type",
        "compatibility-too-long",
    }


# ---------------------------------------------------------------------------
# Warnings
# ---------------------------------------------------------------------------


def test_license_file_missing_warning(tmp_path: Path):
    skill_dir = write_skill(
        tmp_path,
        "no-license-file",
        "name: no-license-file\ndescription: References LICENSE.txt.\nlicense: Complete terms in LICENSE.txt",
    )
    result = vs.validate_skill_dir(skill_dir)
    assert result.ok
    assert codes(result.warnings) == {"license-file-missing"}


def test_empty_body_warning(tmp_path: Path):
    skill_dir = write_skill(tmp_path, "empty-body", default_frontmatter("empty-body"), body="   \n")
    result = vs.validate_skill_dir(skill_dir)
    assert result.ok
    assert codes(result.warnings) == {"body-empty"}


def test_long_body_warning_and_strict_exit(tmp_path: Path):
    body = "\n".join(f"Line {i}" for i in range(510))
    write_skill(tmp_path, "long-body", default_frontmatter("long-body"), body=body)
    write_marketplace(tmp_path, ["./skills/long-body"])

    report = vs.validate_skills(tmp_path / "skills")
    assert report.ok
    assert codes(report.skills[0].warnings) == {"body-too-long"}

    common = ["--skills-dir", str(tmp_path / "skills"), "--no-marketplace"]
    assert vs.main(common) == 0
    assert vs.main(common + ["--strict"]) == 1


def test_reference_checks(tmp_path: Path):
    skill_dir = write_skill(
        tmp_path,
        "refs",
        default_frontmatter("refs"),
        body=(
            "# Refs\n\n"
            "See [the guide](references/guide.md) and [missing](references/nope.md).\n"
            "Run `scripts/run.py` or `scripts/missing.py`.\n"
            "Placeholders like [docs](URL), [site](https://example.com/x) and "
            "`scripts/<your_script>.py` are ignored.\n"
            "Escaping link: [outside](../other-skill/SKILL.md).\n"
        ),
    )
    (skill_dir / "references").mkdir()
    (skill_dir / "references" / "guide.md").write_text("guide", encoding="utf-8")
    (skill_dir / "scripts").mkdir()
    (skill_dir / "scripts" / "run.py").write_text("print('ok')\n", encoding="utf-8")

    result = vs.validate_skill_dir(skill_dir)
    assert result.ok
    missing = sorted(f.message for f in result.warnings if f.code == "reference-missing")
    assert len(missing) == 2
    assert any("references/nope.md" in m for m in missing)
    assert any("scripts/missing.py" in m for m in missing)
    assert any(f.code == "reference-outside-skill" for f in result.warnings)


# ---------------------------------------------------------------------------
# Marketplace checks
# ---------------------------------------------------------------------------


def test_marketplace_missing_skill_target(tmp_path: Path):
    write_skill(tmp_path, "alpha-skill", default_frontmatter("alpha-skill"))
    write_marketplace(tmp_path, ["./skills/alpha-skill", "./skills/ghost-skill"])
    report = vs.validate_skills(
        tmp_path / "skills", tmp_path / ".claude-plugin" / "marketplace.json"
    )
    assert not report.ok
    assert codes(report.marketplace_findings) == {"marketplace-skill-not-found"}
    assert any("ghost-skill" in f.message for f in report.marketplace_findings)


def test_marketplace_duplicate_skill_and_plugin(tmp_path: Path):
    write_skill(tmp_path, "alpha-skill", default_frontmatter("alpha-skill"))
    write_marketplace(
        tmp_path,
        [],
        plugins=[
            {"name": "dupe", "skills": ["./skills/alpha-skill", "./skills/alpha-skill"]},
            {"name": "dupe", "skills": []},
        ],
    )
    report = vs.validate_skills(
        tmp_path / "skills", tmp_path / ".claude-plugin" / "marketplace.json"
    )
    found = codes(report.marketplace_findings)
    assert "marketplace-duplicate-skill" in found
    assert "marketplace-duplicate-plugin" in found


def test_marketplace_unregistered_skill_is_warning(tmp_path: Path):
    write_skill(tmp_path, "alpha-skill", default_frontmatter("alpha-skill"))
    write_skill(tmp_path, "beta-skill", default_frontmatter("beta-skill"))
    write_marketplace(tmp_path, ["./skills/alpha-skill"])
    report = vs.validate_skills(
        tmp_path / "skills", tmp_path / ".claude-plugin" / "marketplace.json"
    )
    assert report.ok
    assert codes(report.marketplace_findings) == {"marketplace-unregistered-skill"}
    assert "beta-skill" in report.marketplace_findings[0].message


@pytest.mark.parametrize(
    ("payload", "expected_code"),
    [
        ("{not json", "marketplace-invalid-json"),
        ("[]", "marketplace-not-object"),
        ('{"plugins": {}}', "marketplace-plugins-invalid"),
        ('{"plugins": ["nope"]}', "marketplace-plugin-invalid"),
        ('{"plugins": [{"skills": []}]}', "marketplace-plugin-name-missing"),
        ('{"plugins": [{"name": "p", "skills": "x"}]}', "marketplace-skills-invalid"),
        ('{"plugins": [{"name": "p", "skills": [42]}]}', "marketplace-skill-entry-invalid"),
        ('{"plugins": [{"name": "p", "skills": ["../outside"]}]}', "marketplace-skill-path-invalid"),
        ('{"plugins": [{"name": "p", "skills": ["./other/place"]}]}', "marketplace-skill-outside-skills-dir"),
    ],
)
def test_marketplace_malformed(tmp_path: Path, payload: str, expected_code: str):
    write_skill(tmp_path, "alpha-skill", default_frontmatter("alpha-skill"))
    marketplace = tmp_path / ".claude-plugin" / "marketplace.json"
    marketplace.parent.mkdir(parents=True)
    marketplace.write_text(payload, encoding="utf-8")
    findings = vs.validate_marketplace(marketplace, tmp_path / "skills", ["alpha-skill"])
    assert expected_code in codes(findings)


def test_marketplace_missing_file(tmp_path: Path):
    findings = vs.validate_marketplace(tmp_path / "missing.json", tmp_path / "skills", [])
    assert codes(findings) == {"marketplace-missing"}


# ---------------------------------------------------------------------------
# CLI, filters, JSON output, real repository smoke test
# ---------------------------------------------------------------------------


def test_skill_filter_and_unknown_skill(catalog: Path, capsys):
    rc = vs.main(
        [
            "--skills-dir",
            str(catalog / "skills"),
            "--no-marketplace",
            "--skill",
            "alpha-skill",
            "--json",
        ]
    )
    data = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert data["summary"]["skills_checked"] == 1
    assert [s["directory"] for s in data["skills"]] == ["alpha-skill"]

    rc = vs.main(
        [
            "--skills-dir",
            str(catalog / "skills"),
            "--no-marketplace",
            "--skill",
            "does-not-exist",
            "--json",
        ]
    )
    data = json.loads(capsys.readouterr().out)
    assert rc == 1
    assert data["fatal"][0]["code"] == "skill-not-found"


def test_invalid_skill_json_shape(tmp_path: Path, capsys):
    write_skill(tmp_path, "bad_skill", "name: Bad_Skill\ndescription: Uses <angle> brackets.")
    rc = vs.main(["--skills-dir", str(tmp_path / "skills"), "--no-marketplace", "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 1
    assert data["ok"] is False
    skill = data["skills"][0]
    assert set(skill) >= {"directory", "path", "name", "description_length", "body_lines", "ok", "errors", "warnings"}
    assert {e["code"] for e in skill["errors"]} == {
        "name-not-kebab-case",
        "name-directory-mismatch",
        "description-angle-brackets",
    }


def test_missing_skills_dir_is_fatal(tmp_path: Path, capsys):
    rc = vs.main(["--skills-dir", str(tmp_path / "nope"), "--no-marketplace", "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == 1
    assert data["fatal"][0]["code"] == "skills-dir-missing"


def test_quiet_suppresses_output(catalog: Path, capsys):
    rc = vs.main(
        [
            "--skills-dir",
            str(catalog / "skills"),
            "--marketplace",
            str(catalog / ".claude-plugin" / "marketplace.json"),
            "--quiet",
        ]
    )
    assert rc == 0
    assert capsys.readouterr().out == ""


def test_repository_catalog_smoke():
    """The live repository catalog should parse cleanly apart from known violations."""
    skills_dir = REPO_ROOT / "skills"
    marketplace = REPO_ROOT / ".claude-plugin" / "marketplace.json"
    if not skills_dir.is_dir() or not marketplace.is_file():
        pytest.skip("not running inside the skills repository")

    report = vs.validate_skills(skills_dir, marketplace)
    assert len(report.skills) >= 15
    for result in report.skills:
        assert result.name == result.directory, f"{result.directory}: {[f.message for f in result.errors]}"
    # No structural errors should exist on main. Only a pre-existing oversized
    # description (tracked separately) is tolerated here.
    assert {f.code for f in report.errors} <= {"description-too-long"}
    assert not [f for f in report.marketplace_findings if f.level == "error"]
