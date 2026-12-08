import shlex
import socket
import subprocess
import sys
import threading
import unittest
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path


SCRIPT = Path(__file__).parents[1] / "scripts" / "with_server.py"


def free_port():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


def run_with_server(server, port, command, timeout=5):
    return subprocess.run(
        [
            sys.executable,
            str(SCRIPT),
            "--server",
            server,
            "--port",
            str(port),
            "--",
            *command,
        ],
        capture_output=True,
        text=True,
        timeout=timeout,
    )


class WithServerTests(unittest.TestCase):
    def test_rejects_a_port_that_is_already_served(self):
        server = ThreadingHTTPServer(("127.0.0.1", 0), SimpleHTTPRequestHandler)
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            result = run_with_server(
                f"{shlex.quote(sys.executable)} -m http.server {server.server_port}",
                server.server_port,
                [sys.executable, "-c", "raise SystemExit('command should not run')"],
            )
        finally:
            server.shutdown()
            server.server_close()
            thread.join()

        self.assertNotEqual(result.returncode, 0)
        self.assertIn("already in use", result.stderr)
        self.assertNotIn("command should not run", result.stderr)

    def test_reports_stderr_when_server_exits_before_ready(self):
        port = free_port()
        server_code = "import sys; print('startup failed', file=sys.stderr); sys.exit(7)"
        server_command = f"{shlex.quote(sys.executable)} -c {shlex.quote(server_code)}"
        result = run_with_server(
            server_command,
            port,
            [sys.executable, "-c", "pass"],
        )

        self.assertNotEqual(result.returncode, 0)
        self.assertIn("code 7", result.stderr)
        self.assertIn("startup failed", result.stderr)

    def test_runs_command_after_server_becomes_ready(self):
        port = free_port()
        server = f"{shlex.quote(sys.executable)} -m http.server {port}"
        result = run_with_server(server, port, [sys.executable, "-c", "print('ran')"])

        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("ran", result.stdout)
        self.assertIn("Server ready", result.stdout)


if __name__ == "__main__":
    unittest.main()
