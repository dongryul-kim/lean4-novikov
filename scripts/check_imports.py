#!/usr/bin/env python3
"""Check lint coverage and the project's policy for graph-implied direct Lean imports.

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
LINT_ROOT = "Novikov.All"
IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_'.]+)"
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


def strip_lean_comments(source: str) -> str:
    """Blank nested Lean comments without shifting source lines or columns."""
    output: list[str] = []
    index = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    escaped = False

    while index < len(source):
        char = source[index]
        following = source[index + 1] if index + 1 < len(source) else ""

        if in_line_comment:
            if char == "\n":
                in_line_comment = False
                output.append(char)
            else:
                output.append(" ")
            index += 1
            continue

        if block_depth:
            if char == "/" and following == "-":
                block_depth += 1
                output.extend((" ", " "))
                index += 2
            elif char == "-" and following == "/":
                block_depth -= 1
                output.extend((" ", " "))
                index += 2
            else:
                output.append("\n" if char == "\n" else " ")
                index += 1
            continue

        if in_string:
            output.append(char)
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
            index += 1
            continue

        if char == "-" and following == "-":
            in_line_comment = True
            output.extend((" ", " "))
            index += 2
        elif char == "/" and following == "-":
            block_depth = 1
            output.extend((" ", " "))
            index += 2
        else:
            output.append(char)
            if char == '"':
                in_string = True
            index += 1

    return "".join(output)


def parse_imports(path: Path) -> list[Import]:
    imports: list[Import] = []
    source = path.read_text()
    lines = source.splitlines()
    for line_number, line in enumerate(strip_lean_comments(source).splitlines(), 1):
        if line.strip() in ("", "module", "prelude"):
            continue
        match = IMPORT_RE.match(line)
        if not match:
            break  # Only the file header can contain imports.
        # Read `-- shake: keep` from the original line, not the stripped header.
        suffix = lines[line_number - 1][match.end():]
        imports.append(Import(match.group(1), line_number, suffix))
    return imports


def main() -> int:
    paths = source_files()
    module_paths = {module_name(path): path for path in paths}
    # Smoke tests consume library APIs but are not part of the library lint root.
    consumers = [*paths, *sorted((ROOT / "test").glob("*Smoke.lean"))]
    parsed = {module_name(path): parse_imports(path) for path in consumers}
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
    for path in consumers:
        direct = [item for item in parsed[module_name(path)] if item.module in module_paths]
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
                violations.append((path, item, witnesses))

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

    # Check the project's single lint root without requiring Python 3.11's tomllib.
    lint_args = rf'^lintDriverArgs\s*=\s*\[\s*"{re.escape(LINT_ROOT)}"\s*\]'
    if not re.search(lint_args, (ROOT / "lakefile.toml").read_text(), re.MULTILINE):
        print(f'lakefile.toml: expected lintDriverArgs = ["{LINT_ROOT}"]', file=sys.stderr)
        return 1
    if LINT_ROOT not in module_paths:
        print(f"Lint root {LINT_ROOT} is missing; create Novikov/All.lean.", file=sys.stderr)
        return 1

    missing = sorted(module_paths.keys() - closure(LINT_ROOT) - {LINT_ROOT})
    if missing:
        print(
            f"Lint coverage failed: {', '.join(missing)} not reachable from {LINT_ROOT}. "
            "Import the missing graph tips in Novikov/All.lean.",
            file=sys.stderr,
        )
    if violations or missing:
        return 1

    print(f"Import policy passed ({kept} intentional graph-implied imports annotated).")
    print(f"Lint coverage passed ({len(module_paths)} modules including {LINT_ROOT}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
