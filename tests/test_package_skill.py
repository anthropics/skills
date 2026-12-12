import os
import subprocess
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path


PACKAGER_DIR = Path(__file__).resolve().parents[1] / "skills" / "skill-creator"


class PackageSkillTests(unittest.TestCase):
    def package(self, files, ignore=None):
        with tempfile.TemporaryDirectory() as temp:
            skill = Path(temp) / "demo-skill"
            skill.mkdir()
            (skill / "SKILL.md").write_text(
                "---\nname: demo-skill\ndescription: A test skill.\n---\n",
                encoding="utf-8",
            )
            if ignore is not None:
                (skill / ".skillignore").write_text(ignore, encoding="utf-8")
            for name in files:
                path = skill / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("fixture", encoding="utf-8")
            output = Path(temp) / "dist"
            result = subprocess.run(
                [sys.executable, "-m", "scripts.package_skill", str(skill), str(output)],
                cwd=PACKAGER_DIR,
                capture_output=True,
                text=True,
                encoding="utf-8",
                env={**os.environ, "PYTHONIOENCODING": "utf-8"},
            )
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            with zipfile.ZipFile(output / "demo-skill.skill") as archive:
                self.assertIsNone(archive.testzip())
                return set(archive.namelist())

    def test_no_ignore_file_preserves_default_exclusions(self):
        self.assertEqual(
            self.package([
                "notes.log", "nested/notes.log", "node_modules/info.txt",
                "scripts/__pycache__/cache", "scripts/cache.pyc", ".DS_Store",
                "evals/case.txt", "scripts/evals/example.txt",
            ]),
            {
                "demo-skill/SKILL.md", "demo-skill/notes.log",
                "demo-skill/nested/notes.log", "demo-skill/scripts/evals/example.txt",
            },
        )

    def test_patterns_ignore_files_and_directories(self):
        self.assertEqual(
            self.package(
                [
                    "root.log", "scripts/trace.log", "scripts/keep.LOG",
                    "scratch/file.txt", "scripts/scratch/file.txt", "nested/scratch",
                    "scripts/fixtures/test1/data.txt", "scripts/fixtures/helper.txt",
                    "nested/scripts/fixtures/test2/data.txt",
                    "node_modules/info.txt", "evals/case.txt", ".DS_Store",
                ],
                ignore="  # Notes\n\n*.log\nscratch/\nscripts/fixtures/test?\n"
                "SKILL.md\n!node_modules/info.txt\n",
            ),
            {
                "demo-skill/SKILL.md", "demo-skill/scripts/keep.LOG", "demo-skill/nested/scratch",
                "demo-skill/scripts/fixtures/helper.txt",
                "demo-skill/nested/scripts/fixtures/test2/data.txt",
            },
        )

    def test_blank_ignore_file_is_omitted(self):
        self.assertEqual(
            self.package(["keep.txt"], ignore="\n# comment\n"),
            {"demo-skill/SKILL.md", "demo-skill/keep.txt"},
        )


if __name__ == "__main__":
    unittest.main()
