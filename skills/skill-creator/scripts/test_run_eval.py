#!/usr/bin/env python3
"""Tests for run_eval process cleanup."""

import os
import select
import subprocess
import sys
import unittest
from pathlib import Path
from unittest.mock import MagicMock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from scripts.run_eval import _terminate_process


class TerminateProcessTest(unittest.TestCase):
    def test_terminate_succeeds_without_kill(self):
        process = MagicMock()
        process.poll.return_value = None
        _terminate_process(process, timeout=1)
        process.terminate.assert_called_once_with()
        process.wait.assert_called_once_with(timeout=1)
        process.kill.assert_not_called()

    def test_kill_fallback_on_timeout(self):
        process = MagicMock()
        process.poll.return_value = None
        process.wait.side_effect = [
            subprocess.TimeoutExpired(cmd="claude", timeout=1),
            None,
        ]
        _terminate_process(process, timeout=1)
        process.terminate.assert_called_once_with()
        process.kill.assert_called_once_with()
        self.assertEqual(process.wait.call_count, 2)

    @unittest.skipUnless(os.name == "posix", "requires POSIX SIGTERM")
    def test_terminate_allows_real_process_to_reap_its_child(self):
        # A local stand-in for Claude Code: install a SIGTERM handler,
        # start a worker, and acknowledge cleanup only after reaping it.
        # The worker reads a pipe so even a forced parent exit cannot
        # leave it running indefinitely.
        script = """
import signal
import subprocess
import sys

worker = subprocess.Popen(
    [sys.executable, "-c", "import sys; sys.stdin.read()"],
    stdin=subprocess.PIPE,
    stdout=subprocess.DEVNULL,
    stderr=subprocess.DEVNULL,
)

def shutdown(signum, frame):
    worker.terminate()
    worker.wait(timeout=3)
    print("child reaped", flush=True)
    sys.exit(0)

signal.signal(signal.SIGTERM, shutdown)
print("ready", flush=True)
signal.pause()
"""
        with subprocess.Popen(
            [sys.executable, "-c", script],
            stdout=subprocess.PIPE,
            text=True,
        ) as process:
            try:
                ready, _, _ = select.select([process.stdout], [], [], 5)
                self.assertTrue(ready, "child did not become ready")
                self.assertEqual(process.stdout.readline().strip(), "ready")
                _terminate_process(process)
                self.assertEqual(process.returncode, 0)
                self.assertEqual(process.stdout.read().strip(), "child reaped")
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait()

    def test_already_exited_is_noop(self):
        process = MagicMock()
        process.poll.return_value = 0
        _terminate_process(process)
        process.terminate.assert_not_called()
        process.kill.assert_not_called()


if __name__ == "__main__":
    unittest.main()
