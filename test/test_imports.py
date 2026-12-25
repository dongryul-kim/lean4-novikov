"""Regression tests for the project import audit, without building Lean."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


class ImportAuditTest(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        scripts = Path(__file__).resolve().parents[1] / "scripts"
        (self.root / "scripts").mkdir()
        for name in ("check_imports.py", "lean_source.py"):
            shutil.copy(scripts / name, self.root / "scripts")
        (self.root / "lakefile.toml").write_text('lintDriverArgs = ["Novikov.All"]\n')
        (self.root / "Novikov").mkdir()
        (self.root / "Novikov/Basic.lean").write_text("module\n")
        (self.root / "Novikov.lean").write_text("module\npublic import Novikov.Basic\n")
        (self.root / "Novikov/All.lean").write_text("import Novikov\n")

    def audit(self):
        return subprocess.run(
            [sys.executable, "scripts/check_imports.py"], cwd=self.root,
            capture_output=True, text=True, timeout=10,
        )

    def test_comment_does_not_count_as_coverage(self):
        (self.root / "Novikov/Extra.lean").touch()
        with (self.root / "Novikov/All.lean").open("a") as root:
            root.write("/- Outer /- nested -/\nimport Novikov.Extra\n-/\n")
        result = self.audit()
        self.assertEqual(result.returncode, 1)
        self.assertIn("Novikov.Extra not reachable", result.stderr)

    def test_module_header_preserves_meta_imports_and_line_numbers(self):
        root = self.root / "Novikov/All.lean"
        for modifier in ("meta", "public meta"):
            with self.subTest(modifier=modifier):
                root.write_text(
                    "module\nprelude\npublic import Novikov\n"
                    f"{modifier} import Novikov.Basic\n"
                )
                result = self.audit()
                self.assertEqual(result.returncode, 1)
                self.assertIn("Novikov/All.lean:4: graph-implied import Novikov.Basic", result.stderr)

    def test_import_all_is_an_edge(self):
        (self.root / "Novikov/All.lean").write_text(
            "module\npublic import Novikov\nimport all Novikov.Basic\n"
        )
        result = self.audit()
        self.assertEqual(result.returncode, 1)
        self.assertIn("Novikov/All.lean:3: graph-implied import Novikov.Basic", result.stderr)

    def test_smoke_tests_are_consumers_not_library_modules(self):
        (self.root / "test").mkdir()
        smoke = self.root / "test/APISmoke.lean"
        imports = "import Novikov\nimport Novikov.Basic"
        smoke.write_text(imports + "\n")
        result = self.audit()
        self.assertEqual(result.returncode, 1)
        self.assertIn("test/APISmoke.lean:2", result.stderr)
        smoke.write_text(imports + " -- shake: keep\n")
        result = self.audit()
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == "__main__":
    unittest.main()
