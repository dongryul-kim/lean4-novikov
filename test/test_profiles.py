"""Check local profile comparisons using synthetic runs, without Lean or Lake."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


COMPARE = Path(__file__).resolve().parents[1] / "scripts" / "compare_profiles.py"
METADATA = ("lean=A\nlake=B\nmanifest=C\nhost=D\nkernel=E\nprocessors=4\n"
            "lakefile=F\nprofiler_threshold_ms=500\n")
HEADER = "file\twall_seconds\ttactic_execution\ttype_checking\ttypeclass_inference\n"


class ProfileComparisonTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.old = Path(temp.name) / "old"
        self.new = Path(temp.name) / "new"
        for directory in (self.old, self.new):
            directory.mkdir()
            (directory / "metadata.txt").write_text(METADATA + f"git_commit={directory.name}\n")

    def compare(self, old, new):
        for directory, rows in ((self.old, old), (self.new, new)):
            data = "".join(f"{name}\t{wall}\t--\t10ms\t1s\n" for name, wall in rows)
            (directory / "timings.tsv").write_text(HEADER + data)
        return subprocess.run([sys.executable, COMPARE, self.old, self.new],
                              capture_output=True, text=True, timeout=5)

    def test_both_limits_must_be_exceeded(self):
        old = [("A", 2), ("B", 10), ("C", 30), ("D", 100), ("E", 42)]
        new = [("E", 5), ("D", 110), ("C", 35), ("B", 12), ("A", 3)]
        result = self.compare(old, new)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("E: 42s -> 5s", result.stdout)

    def test_short_and_long_regressions(self):
        result = self.compare([("A", 2), ("B", 30)], [("A", 3.001), ("B", 35.001)])
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stdout.count("rerun to confirm"), 2)

    def test_incompatible_metadata(self):
        for metadata in (METADATA.replace("host=D", "host=X"), METADATA.replace("lean=A\n", ""),
                         METADATA.replace("lakefile=F", "lakefile=G")):
            with self.subTest(metadata=metadata):
                (self.new / "metadata.txt").write_text(metadata)
                self.assertEqual(self.compare([("A", 1)], [("A", 1)]).returncode, 2)

    def test_missing_or_duplicate_files(self):
        for rows in ([], [("B", 1)], [("A", 1), ("A", 2)], [("A", 1), ("clean-build", 2)]):
            with self.subTest(rows=rows):
                self.assertEqual(self.compare([("A", 1)], rows).returncode, 2)

    def test_invalid_wall_times(self):
        for wall in ("", "--", "NaN", "inf", 0, -1):
            with self.subTest(wall=wall):
                self.assertEqual(self.compare([("A", wall)], [("A", 1)]).returncode, 2)


if __name__ == "__main__":
    unittest.main()
