#!/usr/bin/env python3
"""Tests for run_eval process cleanup."""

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

    def test_already_exited_is_noop(self):
        process = MagicMock()
        process.poll.return_value = 0
        _terminate_process(process)
        process.terminate.assert_not_called()
        process.kill.assert_not_called()


if __name__ == "__main__":
    unittest.main()
