#!/usr/bin/env python3
"""Smoke test for the checkout-wide Lean check lock; no Lean build required."""

import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest


class LeanLockTest(unittest.TestCase):
    def test_contention_and_release(self):
        source = Path(__file__).resolve().parents[1] / "scripts" / "with_lean_lock.sh"
        with TemporaryDirectory(prefix="novikov-lean-lock-") as directory:
            scripts = Path(directory) / "scripts"
            scripts.mkdir()
            wrapper = shutil.copy2(source, scripts)
            with subprocess.Popen(
                [wrapper, "bash", "-c", "printf 'ready\\n'; read -r _; exit 37"],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                text=True,
            ) as owner:
                try:
                    assert owner.stdout is not None
                    self.assertEqual(owner.stdout.readline(), "ready\n")
                    denied = subprocess.run([wrapper, "true"], capture_output=True, text=True, timeout=5)
                    self.assertEqual(denied.returncode, 75)
                    self.assertIn("Another Lean check is running", denied.stderr)
                    owner.communicate("release\n", timeout=5)
                    self.assertEqual(owner.returncode, 37)
                finally:
                    if owner.poll() is None:
                        owner.kill()
            subprocess.run([wrapper, "true"], check=True, timeout=5)


if __name__ == "__main__":
    unittest.main()
