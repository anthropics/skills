"""Unit tests for skill-creator eval harness isolation (#2353)."""

import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import MagicMock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts import run_eval


class TestEvalIsolationSettings(unittest.TestCase):
    def test_build_eval_settings_disables_hooks_without_user_settings_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            missing = Path(tmpdir) / "nonexistent.json"
            settings = run_eval.build_eval_settings(user_settings_path=missing)
            self.assertEqual(settings, {"disableAllHooks": True})

    def test_build_eval_settings_disables_all_user_enabled_plugins(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            settings_path = Path(tmpdir) / "settings.json"
            original = {
                "enabledPlugins": {
                    "skill-creator@anthropic-agent-skills": True,
                    "other-plugin@marketplace": True,
                    "already-off@marketplace": False,
                },
                "theme": "dark",
            }
            settings_path.write_text(json.dumps(original), encoding="utf-8")

            settings = run_eval.build_eval_settings(user_settings_path=settings_path)

            self.assertTrue(settings["disableAllHooks"])
            self.assertEqual(
                settings["enabledPlugins"],
                {
                    "skill-creator@anthropic-agent-skills": False,
                    "other-plugin@marketplace": False,
                },
            )
            # Must not mutate the user's settings.json on disk.
            self.assertEqual(json.loads(settings_path.read_text(encoding="utf-8")), original)

    def test_build_eval_settings_handles_malformed_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            settings_path = Path(tmpdir) / "settings.json"
            settings_path.write_text("{not-valid-json", encoding="utf-8")

            settings = run_eval.build_eval_settings(user_settings_path=settings_path)
            self.assertEqual(settings, {"disableAllHooks": True})

    def test_run_single_query_passes_isolation_settings_to_claude(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            captured_cmds: list[list[str]] = []

            fake_proc = MagicMock()
            fake_proc.poll.return_value = 0
            fake_proc.stdout = io.BytesIO(b'{"type": "result"}\n')

            def fake_popen(cmd, **kwargs):
                captured_cmds.append(cmd)
                return fake_proc

            with (
                patch.object(
                    run_eval,
                    "build_eval_settings",
                    return_value={
                        "disableAllHooks": True,
                        "enabledPlugins": {"my-plugin@market": False},
                    },
                ),
                patch.object(run_eval.subprocess, "Popen", side_effect=fake_popen),
            ):
                triggered = run_eval.run_single_query(
                    query="test query",
                    skill_name="my-skill",
                    skill_description="Handles test queries",
                    timeout=5,
                    project_root=tmpdir,
                )

            self.assertFalse(triggered)
            self.assertEqual(len(captured_cmds), 1)
            cmd = captured_cmds[0]
            self.assertIn("--settings", cmd)
            settings_arg = cmd[cmd.index("--settings") + 1]
            parsed = json.loads(settings_arg)
            self.assertTrue(parsed["disableAllHooks"])
            self.assertEqual(parsed["enabledPlugins"], {"my-plugin@market": False})


if __name__ == "__main__":
    unittest.main()
