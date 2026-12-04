import concurrent.futures
import importlib.util
import subprocess
import threading
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SOFFICE_SCRIPTS = [
    ROOT / "skills" / skill / "scripts" / "office" / "soffice.py"
    for skill in ("docx", "pptx", "xlsx")
]
ELF = b"\x7fELF" + b"test shim"


def load_module(path: Path):
    spec = importlib.util.spec_from_file_location(f"soffice_{path.parent.parent.parent.name}", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class EnsureShimTests(unittest.TestCase):
    def test_builds_valid_shim_and_cleans_temporary_files(self):
        for script in SOFFICE_SCRIPTS:
            with self.subTest(script=script):
                module = load_module(script)
                with TemporaryDirectory() as directory:
                    module._SHIM_SO = Path(directory) / "lo_socket_shim.so"

                    def compile_shim(args, **kwargs):
                        Path(args[args.index("-o") + 1]).write_bytes(ELF)

                    with patch.object(module.subprocess, "run", side_effect=compile_shim) as run:
                        self.assertEqual(module._ensure_shim(), module._SHIM_SO)
                        run.assert_called_once()

                    self.assertEqual(module._SHIM_SO.read_bytes(), ELF)
                    self.assertEqual(list(Path(directory).iterdir()), [module._SHIM_SO])

    def test_rebuilds_invalid_cache(self):
        for script in SOFFICE_SCRIPTS:
            with self.subTest(script=script):
                module = load_module(script)
                with TemporaryDirectory() as directory:
                    module._SHIM_SO = Path(directory) / "lo_socket_shim.so"
                    module._SHIM_SO.write_bytes(b"partial")

                    def compile_shim(args, **kwargs):
                        Path(args[args.index("-o") + 1]).write_bytes(ELF)

                    with patch.object(module.subprocess, "run", side_effect=compile_shim) as run:
                        module._ensure_shim()
                        run.assert_called_once()
                    self.assertEqual(module._SHIM_SO.read_bytes(), ELF)

    def test_concurrent_builds_install_complete_shims(self):
        for script in SOFFICE_SCRIPTS:
            with self.subTest(script=script):
                module = load_module(script)
                with TemporaryDirectory() as directory:
                    module._SHIM_SO = Path(directory) / "lo_socket_shim.so"
                    both_compiling = threading.Barrier(2)

                    def compile_shim(args, **kwargs):
                        both_compiling.wait(timeout=5)
                        Path(args[args.index("-o") + 1]).write_bytes(ELF)
                        return subprocess.CompletedProcess(args, 0)

                    with patch.object(module.subprocess, "run", side_effect=compile_shim):
                        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                            results = list(pool.map(lambda _: module._ensure_shim(), range(2)))

                    self.assertEqual(results, [module._SHIM_SO, module._SHIM_SO])
                    self.assertEqual(module._SHIM_SO.read_bytes(), ELF)
                    self.assertEqual(list(Path(directory).iterdir()), [module._SHIM_SO])

    def test_missing_gcc_has_actionable_error_and_cleans_temporary_files(self):
        for script in SOFFICE_SCRIPTS:
            with self.subTest(script=script):
                module = load_module(script)
                with TemporaryDirectory() as directory:
                    module._SHIM_SO = Path(directory) / "lo_socket_shim.so"
                    with patch.object(module.subprocess, "run", side_effect=FileNotFoundError("gcc")):
                        with self.assertRaisesRegex(RuntimeError, "gcc is required.*install gcc"):
                            module._ensure_shim()
                    self.assertEqual(list(Path(directory).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
