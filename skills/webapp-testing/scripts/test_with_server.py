#!/usr/bin/env python3
"""Unit tests for skills/webapp-testing/scripts/with_server.py (issue #2339)."""

import socket
import subprocess
import sys
import time
import unittest
from pathlib import Path

SCRIPT_PATH = Path(__file__).resolve().parent / "with_server.py"


def _free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


class TestWithServer(unittest.TestCase):
    def test_fails_fast_when_port_already_in_use(self):
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as occupied:
            occupied.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            occupied.bind(("127.0.0.1", 0))
            occupied.listen(1)
            port = occupied.getsockname()[1]

            proc = subprocess.run(
                [
                    sys.executable,
                    str(SCRIPT_PATH),
                    "--server",
                    f"{sys.executable} -m http.server {port}",
                    "--port",
                    str(port),
                    "--timeout",
                    "5",
                    "--",
                    sys.executable,
                    "-c",
                    "print('SHOULD_NOT_RUN')",
                ],
                capture_output=True,
                text=True,
                timeout=10,
            )

        self.assertNotEqual(proc.returncode, 0)
        self.assertNotIn("SHOULD_NOT_RUN", proc.stdout)
        combined = proc.stdout + proc.stderr
        self.assertIn("already in use", combined.lower())

    def test_fails_immediately_with_exit_code_and_stderr_when_server_crashes(self):
        port = _free_port()
        start = time.monotonic()
        proc = subprocess.run(
            [
                sys.executable,
                str(SCRIPT_PATH),
                "--server",
                f"{sys.executable} -c \"import sys; sys.stderr.write('boom_startup_err\\n'); sys.exit(42)\"",
                "--port",
                str(port),
                "--timeout",
                "15",
                "--",
                sys.executable,
                "-c",
                "print('SHOULD_NOT_RUN')",
            ],
            capture_output=True,
            text=True,
            timeout=10,
        )
        elapsed = time.monotonic() - start

        self.assertNotEqual(proc.returncode, 0)
        self.assertLess(elapsed, 5.0)
        self.assertNotIn("SHOULD_NOT_RUN", proc.stdout)
        combined = proc.stdout + proc.stderr
        self.assertIn("42", combined)
        self.assertIn("boom_startup_err", combined)

    def test_runs_command_when_started_server_listens_on_port(self):
        port = _free_port()
        proc = subprocess.run(
            [
                sys.executable,
                str(SCRIPT_PATH),
                "--server",
                f"{sys.executable} -m http.server {port} --bind 127.0.0.1",
                "--port",
                str(port),
                "--timeout",
                "10",
                "--",
                sys.executable,
                "-c",
                "print('COMMAND_OK')",
            ],
            capture_output=True,
            text=True,
            timeout=15,
        )

        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
        self.assertIn("COMMAND_OK", proc.stdout)


if __name__ == "__main__":
    unittest.main()
