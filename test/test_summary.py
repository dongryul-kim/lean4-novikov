"""Check inventory ownership without requiring a local SUMMARY.md."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


class SummaryTest(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        scripts = Path(__file__).resolve().parents[1] / "scripts"
        (self.root / "scripts").mkdir()
        for name in ("check_summary.py", "lean_source.py"):
            shutil.copy(scripts / name, self.root / "scripts" / name)
        (self.root / "Novikov").mkdir()
        (self.root / "Novikov/Basic.lean").write_text(
            "module\npublic section\nstructure Obj where\n  x : Nat\n"
            "omit h in lemma Obj.test : True := trivial\nprivate def helper := 0\n"
        )

    def audit(self, entries):
        (self.root / "SUMMARY.md").write_text("## Novikov/Basic.lean\n\n" + entries)
        return subprocess.run(
            [sys.executable, "scripts/check_summary.py"], cwd=self.root,
            capture_output=True, text=True, timeout=10,
        )

    def test_projection_and_prose_do_not_document_a_structure(self):
        result = self.audit("- `lemma Obj.test`: Example for `Obj`.\n")
        self.assertEqual(result.returncode, 1)
        self.assertIn("public structure `Obj` is missing", result.stderr)

    def test_grouped_names_and_optional_helpers(self):
        result = self.audit("- `structure Obj` and `Obj.test`: API.\n- `def helper`: A helper.\n")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_stale_typed_entry(self):
        result = self.audit("- `Obj`, `Obj.test`: API.\n- `def removed`: Old name.\n")
        self.assertEqual(result.returncode, 1)
        self.assertIn("stale SUMMARY.md entry `def removed`", result.stderr)


if __name__ == "__main__":
    unittest.main()
