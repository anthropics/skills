"""Run with: python -m unittest test_check_ota (from this directory)."""

import json
import os
import subprocess
import tempfile
import unittest

from check_ota import GitError, check


class CheckTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = tmp.name
        self.git("init", "-q")
        self.package = {"dependencies": {"expo": "1.0.0", "react-native": "1.0.0"}}
        self.config = {"expo": {"version": "1.0.0", "runtimeVersion": {"policy": "appVersion"}}}
        self.save()
        self.write("App.tsx", "a")
        self.write(".gitignore", "node_modules\n")
        self.git("add", ".")
        self.git("commit", "-qm", "build")

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com",
                        "-c", "commit.gpgsign=false", *args], cwd=self.dir, check=True)

    def write(self, path, text):
        full = os.path.join(self.dir, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w", encoding="utf-8") as fh:
            fh.write(text)

    def save(self):
        self.write("package.json", json.dumps(self.package))
        self.write("app.json", json.dumps(self.config))

    def verdict(self):
        return check(self.dir, "HEAD")["verdict"]

    def test_javascript_and_assets(self):
        self.write("App.tsx", "b")
        self.write("assets/logo.png", "x")
        result = check(self.dir, "HEAD")
        self.assertEqual((result["verdict"], result["warnings"]), ("NO_NATIVE_CHANGE", []))

    def test_native_file_with_unchanged_runtime_version_warns(self):
        self.write("ios/App/AppDelegate.swift", "x")
        result = check(self.dir, "HEAD")
        self.assertEqual(result["verdict"], "BUILD")
        self.assertEqual(len(result["warnings"]), 2)

    def test_bumped_version_clears_the_warning(self):
        self.write("ios/App/AppDelegate.swift", "x")
        self.config["expo"]["version"] = "1.1.0"
        self.save()
        self.assertEqual(check(self.dir, "HEAD")["warnings"], [])

    def test_version_bump_alone_strands_the_update(self):
        self.config["expo"]["version"] = "1.1.0"
        self.save()
        result = check(self.dir, "HEAD")
        self.assertEqual(result["verdict"], "NO_NATIVE_CHANGE")
        self.assertIn("will not receive", result["warnings"][0])

    def test_dependencies(self):
        self.package["dependencies"]["pkg"] = "1.0.0"
        self.save()
        self.assertEqual(self.verdict(), "REVIEW")
        self.write("node_modules/pkg/index.js", "")
        self.assertEqual(self.verdict(), "NO_NATIVE_CHANGE")
        self.write("node_modules/pkg/pkg.podspec", "")
        self.assertEqual(self.verdict(), "BUILD")

    def test_app_config(self):
        self.config["expo"]["extra"] = {"api": "x"}
        self.save()
        self.assertEqual(self.verdict(), "NO_NATIVE_CHANGE")
        self.config["expo"]["ios"] = {"infoPlist": {"NSCameraUsageDescription": "x"}}
        self.save()
        self.assertEqual(self.verdict(), "BUILD")

    def test_committed_head_ignores_working_tree(self):
        self.write("ios/x.swift", "x")
        self.assertEqual(check(self.dir, "HEAD", "HEAD")["verdict"], "NO_NATIVE_CHANGE")

    def test_monorepo_reports_changes_outside_the_project(self):
        self.write("mobile/app.json", json.dumps(self.config))
        self.git("add", ".")
        self.git("commit", "-qm", "move")
        self.write("App.tsx", "c")
        self.assertEqual(check(os.path.join(self.dir, "mobile"), "HEAD")["verdict"], "REVIEW")

    def test_unknown_commit(self):
        with self.assertRaises(GitError):
            check(self.dir, "nope")


if __name__ == "__main__":
    unittest.main()
