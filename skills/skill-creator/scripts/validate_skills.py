#!/usr/bin/env python3
"""Validate every skill in a catalog against the Agent Skills specification.

``quick_validate.py`` checks a single skill directory. This script checks a
whole catalog at once and cross-checks ``.claude-plugin/marketplace.json`` so a
broken skill or a mis-wired plugin listing is caught before packaging.

Checks per skill (errors unless noted):
  - SKILL.md exists, is UTF-8, and has a YAML frontmatter mapping.
  - Only allowed frontmatter keys are used.
  - name: required, non-empty, kebab-case, <= 64 chars, matches the directory.
  - description: required, non-empty, <= 1024 chars, no angle brackets.
  - compatibility: optional string <= 500 chars; metadata: mapping;
    license: string; allowed-tools: string.
  - The body is not empty and not longer than 500 lines (warnings).
  - Relative markdown links and bundled paths (``scripts/...``,
    ``references/...``, ...) point at files that exist (warnings).

Catalog checks (when a marketplace.json is present):
  - plugins is a list of uniquely named objects with a skills list.
  - Every listed skill directory exists inside the skills directory.
  - No skill is listed twice.
  - Every skill directory is listed by at least one plugin (warning).

Usage:
    python -m scripts.validate_skills
    python -m scripts.validate_skills --skill pdf --json
    python -m scripts.validate_skills --skills-dir ./skills \\
        --marketplace ./.claude-plugin/marketplace.json --strict
"""

from __future__ import annotations

import argparse
import json
import posixpath
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

import yaml

ALLOWED_PROPERTIES = frozenset(
    {"name", "description", "license", "allowed-tools", "metadata", "compatibility"}
)
NAME_PATTERN = re.compile(r"^[a-z0-9]+(?:-[a-z0-9]+)*$")
MAX_NAME_LENGTH = 64
MAX_DESCRIPTION_LENGTH = 1024
MAX_COMPATIBILITY_LENGTH = 500
BODY_LINE_WARNING_THRESHOLD = 500
REFERENCE_DIRS = (
    "scripts",
    "references",
    "assets",
    "templates",
    "examples",
    "agents",
    "canvas-fonts",
)

_MARKDOWN_LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
_CODE_SPAN = re.compile(r"`([^`\n]+)`")


@dataclass
class Finding:
    """One validation result for a skill or for the catalog itself."""

    level: str  # "error" or "warning"
    code: str
    message: str
    skill: str | None = None
    path: str | None = None

    def to_dict(self) -> dict:
        data = {"level": self.level, "code": self.code, "message": self.message}
        if self.skill is not None:
            data["skill"] = self.skill
        if self.path is not None:
            data["path"] = self.path
        return data


@dataclass
class SkillResult:
    """Validation result for one skill directory."""

    directory: str
    path: str
    name: str | None = None
    description_length: int = 0
    body_lines: int = 0
    findings: list[Finding] = field(default_factory=list)

    def add(self, level: str, code: str, message: str) -> None:
        self.findings.append(
            Finding(level=level, code=code, message=message, skill=self.directory)
        )

    @property
    def errors(self) -> list[Finding]:
        return [f for f in self.findings if f.level == "error"]

    @property
    def warnings(self) -> list[Finding]:
        return [f for f in self.findings if f.level == "warning"]

    @property
    def ok(self) -> bool:
        return not self.errors

    def to_dict(self) -> dict:
        return {
            "directory": self.directory,
            "path": self.path,
            "name": self.name,
            "description_length": self.description_length,
            "body_lines": self.body_lines,
            "ok": self.ok,
            "errors": [f.to_dict() for f in self.errors],
            "warnings": [f.to_dict() for f in self.warnings],
        }


@dataclass
class CatalogReport:
    """Aggregate report for a skills directory and optional marketplace."""

    skills_dir: str
    skills: list[SkillResult] = field(default_factory=list)
    marketplace_path: str | None = None
    marketplace_findings: list[Finding] = field(default_factory=list)
    fatal: list[Finding] = field(default_factory=list)

    @property
    def errors(self) -> list[Finding]:
        found = list(self.fatal)
        for result in self.skills:
            found.extend(result.errors)
        found.extend(f for f in self.marketplace_findings if f.level == "error")
        return found

    @property
    def warnings(self) -> list[Finding]:
        found: list[Finding] = []
        for result in self.skills:
            found.extend(result.warnings)
        found.extend(f for f in self.marketplace_findings if f.level == "warning")
        return found

    @property
    def ok(self) -> bool:
        return not self.errors

    def to_dict(self) -> dict:
        return {
            "ok": self.ok,
            "skills_dir": self.skills_dir,
            "marketplace_path": self.marketplace_path,
            "summary": {
                "skills_checked": len(self.skills),
                "errors": len(self.errors),
                "warnings": len(self.warnings),
            },
            "skills": [s.to_dict() for s in self.skills],
            "marketplace_findings": [f.to_dict() for f in self.marketplace_findings],
            "fatal": [f.to_dict() for f in self.fatal],
        }


def _check_references(skill_dir: Path, body: str, result: SkillResult) -> None:
    """Warn about relative links or bundled paths in SKILL.md that do not exist."""
    checked: set[str] = set()

    def check_target(raw_target: str) -> None:
        target = raw_target.strip().strip("<>").strip()
        if not target or "://" in target or target.startswith(("#", "mailto:")):
            return
        target = target.split("#", 1)[0].split("?", 1)[0]
        if target.startswith("./"):
            target = target[2:]
        if not target or target.startswith("/") or "..." in target:
            return
        if any(ch in target for ch in "<>{}*$"):
            return
        normalized = posixpath.normpath(target)
        if normalized in checked:
            return
        checked.add(normalized)
        if normalized == ".." or normalized.startswith("../"):
            result.add(
                "warning",
                "reference-outside-skill",
                f"SKILL.md references '{target}', which points outside the skill directory",
            )
            return
        if not (skill_dir / normalized).exists():
            result.add(
                "warning",
                "reference-missing",
                f"SKILL.md references '{target}', but {normalized} does not exist in the skill directory",
            )

    for match in _MARKDOWN_LINK.finditer(body):
        raw = match.group(1).strip()
        if not raw:
            continue
        target = raw.split()[0] if raw.split() else ""
        if not target:
            continue
        # Bare placeholders such as [docs](URL) are not file references.
        cleaned = target.strip("<>").split("#", 1)[0].split("?", 1)[0]
        if "/" not in cleaned and "." not in cleaned:
            continue
        check_target(target)

    for match in _CODE_SPAN.finditer(body):
        token = match.group(1).strip()
        if not token or any(ch in token for ch in " \t"):
            continue
        token = token.split("#", 1)[0]
        if token.startswith("./"):
            token = token[2:]
        if not any(token.startswith(d + "/") for d in REFERENCE_DIRS):
            continue
        if token.endswith("/"):
            continue
        check_target(token)


def validate_skill_dir(skill_dir: Path) -> SkillResult:
    """Validate a single skill directory."""
    result = SkillResult(directory=skill_dir.name, path=str(skill_dir))
    skill_md = skill_dir / "SKILL.md"
    if not skill_md.is_file():
        result.add("error", "skill-md-missing", "SKILL.md not found")
        return result

    try:
        content = skill_md.read_text(encoding="utf-8-sig")
    except UnicodeDecodeError as exc:
        result.add("error", "skill-md-encoding", f"SKILL.md is not valid UTF-8: {exc}")
        return result

    lines = content.splitlines()
    if not lines or lines[0].strip() != "---":
        result.add("error", "frontmatter-missing", "SKILL.md must start with a '---' frontmatter block")
        return result

    end_index = None
    for index in range(1, len(lines)):
        if lines[index].strip() == "---":
            end_index = index
            break
    if end_index is None:
        result.add("error", "frontmatter-unclosed", "SKILL.md frontmatter has no closing '---' line")
        return result

    frontmatter_text = "\n".join(lines[1:end_index])
    body = "\n".join(lines[end_index + 1 :])
    result.body_lines = len(body.strip().splitlines()) if body.strip() else 0

    try:
        frontmatter = yaml.safe_load(frontmatter_text)
    except yaml.YAMLError as exc:
        result.add("error", "frontmatter-invalid-yaml", f"Invalid YAML in frontmatter: {exc}")
        return result

    if not isinstance(frontmatter, dict):
        result.add("error", "frontmatter-not-mapping", "Frontmatter must be a YAML mapping")
        return result

    unexpected = sorted(str(k) for k in frontmatter if k not in ALLOWED_PROPERTIES)
    if unexpected:
        result.add(
            "error",
            "frontmatter-unexpected-key",
            "Unexpected key(s) in frontmatter: "
            f"{', '.join(unexpected)}. Allowed properties are: "
            f"{', '.join(sorted(ALLOWED_PROPERTIES))}",
        )

    # name
    if "name" not in frontmatter:
        result.add("error", "name-missing", "Missing 'name' in frontmatter")
    else:
        name = frontmatter.get("name")
        if not isinstance(name, str):
            result.add("error", "name-type", f"Name must be a string, got {type(name).__name__}")
        else:
            name = name.strip()
            result.name = name or None
            if not name:
                result.add("error", "name-empty", "Name must not be empty")
            else:
                if len(name) > MAX_NAME_LENGTH:
                    result.add(
                        "error",
                        "name-too-long",
                        f"Name is too long ({len(name)} characters). Maximum is {MAX_NAME_LENGTH} characters.",
                    )
                if not NAME_PATTERN.match(name):
                    result.add(
                        "error",
                        "name-not-kebab-case",
                        f"Name '{name}' should be kebab-case (lowercase letters, digits, and single hyphens only)",
                    )
                if name != skill_dir.name:
                    result.add(
                        "error",
                        "name-directory-mismatch",
                        f"Frontmatter name '{name}' does not match directory name '{skill_dir.name}'",
                    )

    # description
    if "description" not in frontmatter:
        result.add("error", "description-missing", "Missing 'description' in frontmatter")
    else:
        description = frontmatter.get("description")
        if not isinstance(description, str):
            result.add(
                "error",
                "description-type",
                f"Description must be a string, got {type(description).__name__}",
            )
        else:
            description = description.strip()
            result.description_length = len(description)
            if not description:
                result.add("error", "description-empty", "Description must not be empty")
            else:
                if len(description) > MAX_DESCRIPTION_LENGTH:
                    result.add(
                        "error",
                        "description-too-long",
                        f"Description is too long ({len(description)} characters). Maximum is {MAX_DESCRIPTION_LENGTH} characters.",
                    )
                if "<" in description or ">" in description:
                    result.add(
                        "error",
                        "description-angle-brackets",
                        "Description cannot contain angle brackets (< or >)",
                    )

    # optional fields
    if "compatibility" in frontmatter and frontmatter["compatibility"] is not None:
        compatibility = frontmatter["compatibility"]
        if not isinstance(compatibility, str):
            result.add(
                "error",
                "compatibility-type",
                f"Compatibility must be a string, got {type(compatibility).__name__}",
            )
        elif len(compatibility) > MAX_COMPATIBILITY_LENGTH:
            result.add(
                "error",
                "compatibility-too-long",
                f"Compatibility is too long ({len(compatibility)} characters). Maximum is {MAX_COMPATIBILITY_LENGTH} characters.",
            )

    if "license" in frontmatter and frontmatter["license"] is not None:
        license_value = frontmatter["license"]
        if not isinstance(license_value, str) or not license_value.strip():
            result.add("error", "license-type", "License must be a non-empty string")
        elif "LICENSE.txt" in license_value and not (skill_dir / "LICENSE.txt").is_file():
            result.add(
                "warning",
                "license-file-missing",
                "Frontmatter references LICENSE.txt, but the file is missing from the skill directory",
            )

    if "metadata" in frontmatter and frontmatter["metadata"] is not None:
        if not isinstance(frontmatter["metadata"], dict):
            result.add("error", "metadata-type", "Metadata must be a YAML mapping")

    if "allowed-tools" in frontmatter and frontmatter["allowed-tools"] is not None:
        if not isinstance(frontmatter["allowed-tools"], str):
            result.add("error", "allowed-tools-type", "allowed-tools must be a string")

    if not body.strip():
        result.add("warning", "body-empty", "SKILL.md has no instruction body after the frontmatter")
    elif result.body_lines > BODY_LINE_WARNING_THRESHOLD:
        result.add(
            "warning",
            "body-too-long",
            f"Body is {result.body_lines} lines; keep SKILL.md under {BODY_LINE_WARNING_THRESHOLD} lines and move detail into references/",
        )

    _check_references(skill_dir, body, result)
    return result


def validate_marketplace(
    marketplace_path: Path, skills_dir: Path, discovered: list[str]
) -> list[Finding]:
    """Cross-check marketplace.json against the discovered skill directories."""
    findings: list[Finding] = []

    def add(level: str, code: str, message: str, path: str | None = None) -> None:
        findings.append(
            Finding(
                level=level,
                code=code,
                message=message,
                path=path if path is not None else str(marketplace_path),
            )
        )

    try:
        raw = marketplace_path.read_text(encoding="utf-8-sig")
    except FileNotFoundError:
        add("error", "marketplace-missing", f"Marketplace file not found: {marketplace_path}")
        return findings
    except UnicodeDecodeError as exc:
        add("error", "marketplace-encoding", f"marketplace.json is not valid UTF-8: {exc}")
        return findings

    try:
        data = json.loads(raw)
    except json.JSONDecodeError as exc:
        add("error", "marketplace-invalid-json", f"marketplace.json is not valid JSON: {exc}")
        return findings

    if not isinstance(data, dict):
        add("error", "marketplace-not-object", "marketplace.json root must be a JSON object")
        return findings

    plugins = data.get("plugins")
    if not isinstance(plugins, list):
        add("error", "marketplace-plugins-invalid", "marketplace.json must contain a 'plugins' list")
        return findings

    base_dir = marketplace_path.resolve().parent.parent
    skills_root = skills_dir.resolve()
    seen_plugins: set[str] = set()
    registered: dict[str, str] = {}

    for index, plugin in enumerate(plugins):
        if not isinstance(plugin, dict):
            add("error", "marketplace-plugin-invalid", f"plugins[{index}] must be an object")
            continue
        plugin_name = plugin.get("name")
        if not isinstance(plugin_name, str) or not plugin_name.strip():
            add("error", "marketplace-plugin-name-missing", f"plugins[{index}] is missing a non-empty 'name'")
            plugin_label = f"plugins[{index}]"
        else:
            plugin_label = plugin_name
            if plugin_name in seen_plugins:
                add("error", "marketplace-duplicate-plugin", f"Duplicate plugin name '{plugin_name}'")
            else:
                seen_plugins.add(plugin_name)

        entries = plugin.get("skills", [])
        if not isinstance(entries, list):
            add("error", "marketplace-skills-invalid", f"Plugin '{plugin_label}' must have a 'skills' list")
            continue

        for entry in entries:
            if not isinstance(entry, str) or not entry.strip():
                add(
                    "error",
                    "marketplace-skill-entry-invalid",
                    f"Plugin '{plugin_label}' has a skill entry that is not a non-empty string",
                )
                continue

            normalized = posixpath.normpath(entry.strip().replace("\\", "/"))
            if normalized.startswith("./"):
                normalized = normalized[2:]
            if normalized.startswith(("/", "..")) or normalized in ("", "."):
                add(
                    "error",
                    "marketplace-skill-path-invalid",
                    f"Plugin '{plugin_label}' lists an invalid skill path '{entry}'",
                )
                continue

            target = (base_dir / normalized).resolve()
            try:
                target.relative_to(skills_root)
            except ValueError:
                add(
                    "error",
                    "marketplace-skill-outside-skills-dir",
                    f"Plugin '{plugin_label}' lists '{entry}', which is outside {skills_dir}",
                )
                continue

            if normalized in registered:
                add(
                    "error",
                    "marketplace-duplicate-skill",
                    f"Skill '{entry}' is listed more than once (plugins '{registered[normalized]}' and '{plugin_label}')",
                )
                continue
            registered[normalized] = plugin_label

            if not target.is_dir() or not (target / "SKILL.md").is_file():
                add(
                    "error",
                    "marketplace-skill-not-found",
                    f"Plugin '{plugin_label}' lists '{entry}', but no SKILL.md exists there",
                )

    registered_names = {posixpath.basename(path) for path in registered}
    for name in discovered:
        if name not in registered_names:
            add(
                "warning",
                "marketplace-unregistered-skill",
                f"Skill 'skills/{name}' is not referenced by any plugin in marketplace.json",
            )

    return findings


def validate_skills(
    skills_dir: Path,
    marketplace_path: Path | None = None,
    only: list[str] | None = None,
) -> CatalogReport:
    """Validate a skills directory and, optionally, its marketplace.json."""
    skills_dir = Path(skills_dir)
    report = CatalogReport(
        skills_dir=str(skills_dir),
        marketplace_path=str(marketplace_path) if marketplace_path is not None else None,
    )

    if not skills_dir.is_dir():
        report.fatal.append(
            Finding("error", "skills-dir-missing", f"Skills directory not found: {skills_dir}")
        )
        return report

    discovered = sorted(
        path
        for path in skills_dir.iterdir()
        if path.is_dir() and not path.name.startswith(".") and path.name != "__pycache__"
    )

    if only:
        wanted = set(only)
        known = {path.name for path in discovered}
        for name in sorted(wanted - known):
            report.fatal.append(
                Finding("error", "skill-not-found", f"No skill directory named '{name}' in {skills_dir}")
            )
        discovered = [path for path in discovered if path.name in wanted]

    for skill_dir in discovered:
        report.skills.append(validate_skill_dir(skill_dir))

    if marketplace_path is not None:
        all_names = sorted(
            path.name
            for path in skills_dir.iterdir()
            if path.is_dir() and not path.name.startswith(".") and path.name != "__pycache__"
        )
        report.marketplace_findings = validate_marketplace(
            Path(marketplace_path), skills_dir, all_names
        )

    return report


def format_human(report: CatalogReport) -> str:
    """Render a report as human-readable text."""
    lines = [f"Skill catalog validation: {len(report.skills)} skill(s) checked in {report.skills_dir}"]
    if report.marketplace_path:
        lines.append(f"Marketplace: {report.marketplace_path}")
    lines.append("")

    for result in report.skills:
        status = "FAIL" if result.errors else ("WARN" if result.warnings else "OK")
        lines.append(f"[{status}] {result.directory}")
        for finding in result.findings:
            lines.append(f"       {finding.level.upper():7} {finding.code}: {finding.message}")

    if report.marketplace_findings:
        lines.append("")
        lines.append("Marketplace:")
        for finding in report.marketplace_findings:
            lines.append(f"       {finding.level.upper():7} {finding.code}: {finding.message}")

    if report.fatal:
        lines.append("")
        for finding in report.fatal:
            lines.append(f"{finding.level.upper():7} {finding.code}: {finding.message}")

    errors = len(report.errors)
    warnings = len(report.warnings)
    lines.append("")
    lines.append(
        f"Summary: {errors} error(s), {warnings} warning(s) across {len(report.skills)} skill(s) - "
        + ("PASS" if report.ok else "FAIL")
    )
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    repo_root = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser(
        description="Validate every skill in a catalog against the Agent Skills specification."
    )
    parser.add_argument(
        "--skills-dir",
        type=Path,
        default=None,
        help=f"Skills directory to scan (default: {repo_root / 'skills'})",
    )
    parser.add_argument(
        "--marketplace",
        type=Path,
        default=None,
        help="Path to marketplace.json (default: <repo>/.claude-plugin/marketplace.json if present)",
    )
    parser.add_argument(
        "--no-marketplace",
        action="store_true",
        help="Skip the marketplace.json cross-check",
    )
    parser.add_argument(
        "--skill",
        action="append",
        default=[],
        metavar="NAME",
        help="Validate only this skill directory (repeatable)",
    )
    parser.add_argument("--json", action="store_true", help="Print a machine-readable JSON report")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Treat warnings as failures (non-zero exit code)",
    )
    parser.add_argument("--quiet", action="store_true", help="Suppress output; set exit code only")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    repo_root = Path(__file__).resolve().parents[3]

    skills_dir = args.skills_dir if args.skills_dir is not None else repo_root / "skills"
    marketplace_path: Path | None
    if args.no_marketplace:
        marketplace_path = None
    elif args.marketplace is not None:
        marketplace_path = args.marketplace
    else:
        default_marketplace = repo_root / ".claude-plugin" / "marketplace.json"
        marketplace_path = default_marketplace if default_marketplace.exists() else None

    report = validate_skills(skills_dir, marketplace_path=marketplace_path, only=args.skill or None)

    if args.json:
        print(json.dumps(report.to_dict(), indent=2, ensure_ascii=False))
    elif not args.quiet:
        print(format_human(report))

    failed = not report.ok
    if args.strict and report.warnings:
        failed = True
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
