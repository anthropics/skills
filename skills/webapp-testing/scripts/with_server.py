#!/usr/bin/env python3
"""
Start one or more servers, wait for them to be ready, run a command, then clean up.

Usage:
    # Single server
    python scripts/with_server.py --server "npm run dev" --port 5173 -- python automation.py
    python scripts/with_server.py --server "npm start" --port 3000 -- python test.py

    # Multiple servers
    python scripts/with_server.py \
      --server "cd backend && python server.py" --port 3000 \
      --server "cd frontend && npm run dev" --port 5173 \
      -- python test.py
"""

import os
import subprocess
import socket
import time
import sys
import argparse


def port_has_listener(port, timeout=0.25):
    """Return True if some process is already listening on the port."""
    try:
        with socket.create_connection(('localhost', port), timeout=timeout):
            return True
    except OSError:
        return False


def is_server_ready(port, process, timeout=30):
    """Wait for server to be ready by polling the port.

    Fails fast if the server process exits before the port opens, reporting
    whatever the server printed to stderr instead of waiting out the timeout.
    """
    start_time = time.time()
    while time.time() - start_time < timeout:
        if process.poll() is not None:
            detail = ''
            try:
                detail = (process.stderr.read() or '').strip()[-2000:]
            except Exception:
                pass
            raise RuntimeError(
                f"Server exited with code {process.returncode} before listening on port {port}"
                + (f":\n{detail}" if detail else "")
            )
        try:
            with socket.create_connection(('localhost', port), timeout=1):
                return True
        except (socket.error, ConnectionRefusedError):
            time.sleep(0.5)
    return False


def start_server(cmd):
    """Start a server command in its own process group/session.

    A plain Popen(shell=True) only makes the shell a child; the shell's own
    children (npm -> node, make -> cc, ...) keep running after terminate().
    Giving the command its own session lets cleanup signal the whole tree.
    """
    kwargs = {}
    if sys.platform == 'win32':
        kwargs['creationflags'] = subprocess.CREATE_NEW_PROCESS_GROUP
    else:
        kwargs['start_new_session'] = True
    return subprocess.Popen(cmd, shell=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            text=True, **kwargs)


def stop_server(process, pgid=None):
    """Terminate a server and any children it spawned."""
    try:
        if sys.platform == 'win32':
            subprocess.run(['taskkill', '/PID', str(process.pid), '/T', '/F'],
                           capture_output=True)
        elif pgid is not None:
            os.killpg(pgid, 15)  # SIGTERM to the whole process group
        else:
            process.terminate()
        process.wait(timeout=5)
    except (ProcessLookupError, PermissionError):
        pass  # process/group is already gone
    except subprocess.TimeoutExpired:
        pass
    # Escalate, in case the group survived SIGTERM or is still winding down.
    try:
        if sys.platform == 'win32':
            subprocess.run(['taskkill', '/PID', str(process.pid), '/T', '/F'],
                           capture_output=True)
        elif pgid is not None:
            os.killpg(pgid, 9)  # SIGKILL, harmless if the group is already empty
            process.wait(timeout=5)
        else:
            process.kill()
            process.wait()
    except (ProcessLookupError, PermissionError):
        pass
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait()


def main():
    parser = argparse.ArgumentParser(description='Run command with one or more servers')
    parser.add_argument('--server', action='append', dest='servers', required=True, help='Server command (can be repeated)')
    parser.add_argument('--port', action='append', dest='ports', type=int, required=True, help='Port for each server (must match --server count)')
    parser.add_argument('--timeout', type=int, default=30, help='Timeout in seconds per server (default: 30)')
    parser.add_argument('command', nargs=argparse.REMAINDER, help='Command to run after server(s) ready')

    args = parser.parse_args()

    # Remove the '--' separator if present
    if args.command and args.command[0] == '--':
        args.command = args.command[1:]

    if not args.command:
        print("Error: No command specified to run")
        sys.exit(1)

    # Parse server configurations
    if len(args.servers) != len(args.ports):
        print("Error: Number of --server and --port arguments must match")
        sys.exit(1)

    servers = []
    for cmd, port in zip(args.servers, args.ports):
        servers.append({'cmd': cmd, 'port': port})

    server_processes = []

    try:
        # Start all servers
        for i, server in enumerate(servers):
            print(f"Starting server {i+1}/{len(servers)}: {server['cmd']}")

            if port_has_listener(server['port']):
                raise RuntimeError(
                    f"Port {server['port']} is already in use by another process "
                    f"(check with: lsof -i :{server['port']}). Running the tests now "
                    f"would exercise that process instead of the requested server."
                )

            process = start_server(server['cmd'])
            server_processes.append(process)
            pgid = None
            if sys.platform != 'win32':
                try:
                    pgid = os.getpgid(process.pid)
                except ProcessLookupError:
                    pass
            process._pgid = pgid  # captured while the process is alive

            # Wait for this server to be ready
            print(f"Waiting for server on port {server['port']}...")
            if not is_server_ready(server['port'], process, timeout=args.timeout):
                raise RuntimeError(f"Server failed to start on port {server['port']} within {args.timeout}s")

            print(f"Server ready on port {server['port']}")

        print(f"\nAll {len(servers)} server(s) ready")

        # Run the command
        print(f"Running: {' '.join(args.command)}\n")
        result = subprocess.run(args.command)
        sys.exit(result.returncode)

    finally:
        # Clean up all servers
        print(f"\nStopping {len(server_processes)} server(s)...")
        for i, process in enumerate(server_processes):
            stop_server(process, pgid=getattr(process, '_pgid', None))
            print(f"Server {i+1} stopped")
        print("All servers stopped")


if __name__ == '__main__':
    main()
