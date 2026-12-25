#!/usr/bin/env python3
"""Check named Lean declarations for direct or inherited dependencies on sorryAx."""

from __future__ import annotations

import argparse
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
NAME_PART = r"[^\W\d][\w']*"
DOTTED_NAME = re.compile(rf"{NAME_PART}(?:\.{NAME_PART})*")


def lean_name(value: str) -> str:
    if not DOTTED_NAME.fullmatch(value):
        raise argparse.ArgumentTypeError("expected an unquoted Lean name, such as Foo.bar")
    return value


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=lean_name, help="Lean module to import")
    parser.add_argument(
        "declarations", metavar="DECL", nargs="+", type=lean_name, help="fully qualified declaration names"
    )
    args = parser.parse_args()

    modules = dict.fromkeys(["Mathlib.Util.AssertNoSorry", args.module])
    source = "".join(f"import {module}\n" for module in modules) + "\n"
    source += "".join(f"assert_no_sorry {name}\n" for name in args.declarations)
    with TemporaryDirectory(prefix="novikov-no-sorry-") as directory:
        probe = Path(directory) / "NoSorryAudit.lean"
        probe.write_text(source, encoding="utf-8")
        # Hold one lock across the build and audit so another guarded build
        # cannot change the imports between the two commands.
        result = subprocess.run(
            [
                str(ROOT / "scripts" / "with_lean_lock.sh"),
                "bash", "-c", 'lake build "${@:2}" && lake env lean "$1"', "lean-audit",
                str(probe), *(f"+{module}:elabArts" for module in modules),
            ],
            cwd=ROOT,
            check=False,
        )

    if result.returncode == 0:
        print("No dependency on sorryAx: " + ", ".join(args.declarations))
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
