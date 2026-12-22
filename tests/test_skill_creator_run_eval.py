"""Offline checks for cleanup of the skill-creator evaluation subprocess."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, call, patch

SKILL_DIR = Path(__file__).resolve().parents[1] / "skills" / "skill-creator"
sys.path.insert(0, str(SKILL_DIR))
from scripts import run_eval


class StopProcessTests(unittest.TestCase):
    def test_exited_process_is_left_alone(self):
        process = Mock(spec=subprocess.Popen)
        process.poll.return_value = 0
        run_eval._stop_process(process)
        self.assertEqual(process.mock_calls, [call.poll()])

    def test_graceful_exit_does_not_kill(self):
        process = Mock(spec=subprocess.Popen)
        process.poll.return_value = None
        run_eval._stop_process(process)
        self.assertEqual(
            process.mock_calls,
            [call.poll(), call.terminate(), call.wait(timeout=10)],
        )

    def test_unresponsive_process_is_killed_and_reaped(self):
        process = Mock(spec=subprocess.Popen)
        process.poll.return_value = None
        process.wait.side_effect = [subprocess.TimeoutExpired("claude", 10), 0]
        run_eval._stop_process(process)
        self.assertEqual(
            process.mock_calls,
            [call.poll(), call.terminate(), call.wait(timeout=10),
             call.kill(), call.wait()],
        )

    @unittest.skipUnless(os.name == "posix", "requires POSIX signals")
    def test_early_return_allows_cli_cleanup(self):
        # A stand-in CLI handles SIGTERM and records cleanup before exiting.
        # No Claude installation, credentials, or network are needed.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            marker = root / "cleaned"
            cli = root / "claude"
            cli.write_text(
                f"#!{sys.executable}\n"
                "import json, signal, time\n"
                "from pathlib import Path\n"
                "def cleanup(signum, frame):\n"
                f"    Path({str(marker)!r}).write_text('cleaned')\n"
                "    raise SystemExit(0)\n"
                "signal.signal(signal.SIGTERM, cleanup)\n"
                "print(json.dumps({'type': 'stream_event', 'event': "
                "{'type': 'content_block_start', 'content_block': "
                "{'type': 'tool_use', 'name': 'Bash'}}}), flush=True)\n"
                "time.sleep(30)\n"
            )
            cli.chmod(0o755)
            with patch.dict(os.environ, {"PATH": tmp + os.pathsep + os.environ["PATH"]}):
                self.assertFalse(
                    run_eval.run_single_query("test", "demo", "description", 5, tmp)
                )
            self.assertEqual(marker.read_text(), "cleaned")
            self.assertEqual(list((root / ".claude" / "commands").glob("*.md")), [])


if __name__ == "__main__":
    unittest.main()
