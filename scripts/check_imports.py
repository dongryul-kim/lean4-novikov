#!/usr/bin/env python3
"""Enforce the project's policy for graph-implied direct Lean imports.

A direct project import may be transitively implied by another direct import and
still be intentional: source files import the lowest conceptual owner of APIs
they use so that upstream implementation imports may change independently.
Such an edge must be marked with Lean/Lake's standard ``-- shake: keep``
annotation. Unmarked graph-implied edges are rejected as ambiguous.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_'.]+)(?P<suffix>.*)$"
)


@dataclass(frozen=True)
class Import:
    module: str
    line: int
    suffix: str


def module_name(path: Path) -> str:
    relative = path.relative_to(ROOT).with_suffix("")
    return ".".join(relative.parts)


def source_files() -> list[Path]:
    return [ROOT / "Novikov.lean", *sorted((ROOT / "Novikov").rglob("*.lean"))]


def parse_imports(path: Path) -> list[Import]:
    imports: list[Import] = []
    for line_number, line in enumerate(path.read_text().splitlines(), 1):
        match = IMPORT_RE.match(line)
        if match:
            imports.append(Import(match.group(1), line_number, match.group("suffix")))
    return imports


def main() -> int:
    paths = source_files()
    module_paths = {module_name(path): path for path in paths}
    parsed = {name: parse_imports(path) for name, path in module_paths.items()}
    edges = {
        name: tuple(item.module for item in imports if item.module in module_paths)
        for name, imports in parsed.items()
    }

    visiting: set[str] = set()

    @cache
    def closure(module: str) -> frozenset[str]:
        if module in visiting:
            raise RuntimeError(f"cycle in project import graph at {module}")
        visiting.add(module)
        result: set[str] = set()
        for imported in edges.get(module, ()):
            result.add(imported)
            result.update(closure(imported))
        visiting.remove(module)
        return frozenset(result)

    violations: list[tuple[Path, Import, list[str]]] = []
    kept = 0
    for name, imports in parsed.items():
        direct = [item for item in imports if item.module in module_paths]
        for item in direct:
            witnesses = sorted(
                other.module
                for other in direct
                if other.module != item.module and item.module in closure(other.module)
            )
            if not witnesses:
                continue
            if "shake: keep" in item.suffix:
                kept += 1
            else:
                violations.append((module_paths[name], item, witnesses))

    if violations:
        for path, item, witnesses in violations:
            relative = path.relative_to(ROOT)
            via = ", ".join(witnesses)
            print(
                f"{relative}:{item.line}: graph-implied import {item.module} "
                f"(via {via}); remove it or annotate `-- shake: keep`",
                file=sys.stderr,
            )
        print(
            f"Import policy failed: {len(violations)} ambiguous graph-implied imports.",
            file=sys.stderr,
        )
        return 1

    print(f"Import policy passed ({kept} intentional graph-implied imports annotated).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
