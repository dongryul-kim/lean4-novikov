#!/usr/bin/env python3
"""Validate SUMMARY.md ownership against Lean source metadata.

The inventory covers explicitly named, public source declarations. Generated
structure projections, anonymous instances, and private/local implementation
helpers are intentionally outside the enforced surface.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import sys

from lean_source import strip_lean_comments

ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / "SUMMARY.md"
HEADING_RE = re.compile(r"^## (Novikov/.*\.lean)\s*$", re.MULTILINE)
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?P<prefix>(?:(?:public|private|protected|noncomputable|unsafe|partial|local|scoped|meta)\s+)*)"
    r"(?P<kind>def|abbrev|lemma|theorem|structure|class|inductive|opaque|instance)\s+"
    r"(?:\([^\n)]*\)\s*)?(?P<name>[^\s:{(\[=]+)"
)
ALIAS_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?P<prefix>(?:(?:public|private|protected|local|scoped)\s+)*)"
    r"(?P<kind>alias)\s+(?P<name>[^\s:{(\[=]+)"
)
CODE_SPAN_RE = re.compile(r"`([^`\n]+)`")
ENTRY_RE = re.compile(r"^- `([^`\n]+)`", re.MULTILINE)


@dataclass(frozen=True)
class Declaration:
    name: str
    line: int
    kind: str


def source_files() -> list[Path]:
    return sorted((ROOT / "Novikov").rglob("*.lean"))


def declarations(path: Path, *, include_helpers: bool = False) -> list[Declaration]:
    result: list[Declaration] = []
    source = strip_lean_comments(path.read_text())
    for line_number, line in enumerate(source.splitlines(), 1):
        line = re.sub(r"^\s*(?:omit|include)\s+.+?\s+in\s+", "", line)
        match = DECL_RE.match(line) or ALIAS_RE.match(line)
        if not match:
            continue
        modifiers = match.group("prefix").split()
        if not include_helpers and ("private" in modifiers or "local" in modifiers):
            continue
        name = match.group("name").rstrip(",").removeprefix("_root_.")
        if (
            not name
            or name == "where"
            or name[0] in ":({["
            or name.endswith(")")
        ):
            # Anonymous instances begin with their binders or result type.
            continue
        result.append(Declaration(name, line_number, match.group("kind")))
    return result


def summary_sections(text: str) -> tuple[dict[str, str], list[str]]:
    headings = list(HEADING_RE.finditer(text))
    sections: dict[str, str] = {}
    duplicates: list[str] = []
    for index, heading in enumerate(headings):
        path = heading.group(1)
        end = headings[index + 1].start() if index + 1 < len(headings) else len(text)
        if path in sections:
            duplicates.append(path)
        sections[path] = text[heading.end() : end]
    return sections, duplicates


def inventory_names(section: str) -> set[str]:
    # Several declarations may share one bullet. Ignore examples and cross-references
    # after the description separator; a projection does not document its parent.
    result = set()
    for item in re.split(r"(?m)^- ", section)[1:]:
        header, separator, _ = item.partition("`:")
        for span in CODE_SPAN_RE.findall(header + separator):
            if span.strip():
                result.add(span.split()[-1].removeprefix("_root_."))
    return result


def mentioned(name: str, entries: set[str]) -> bool:
    # `dual` in the source may be documented as `DescentDatum.dual`.
    return name in entries or any(entry.endswith("." + name) for entry in entries)


def main() -> int:
    text = SUMMARY.read_text()
    sections, duplicates = summary_sections(text)
    files = source_files()
    expected_headings = {str(path.relative_to(ROOT)) for path in files}
    actual_headings = set(sections)

    errors: list[str] = []
    for heading in sorted(set(duplicates)):
        errors.append(f"SUMMARY.md: duplicate module heading `{heading}`")
    for heading in sorted(expected_headings - actual_headings):
        errors.append(f"SUMMARY.md: missing module heading `{heading}`")
    for heading in sorted(actual_headings - expected_headings):
        errors.append(f"SUMMARY.md: stale module heading `{heading}`")

    declaration_count = 0
    missing_count = 0
    for path in files:
        relative = str(path.relative_to(ROOT))
        section = sections.get(relative, "")
        entries = inventory_names(section)
        owned = declarations(path)
        # Explicitly typed bullets may also document private implementation helpers.
        source_names = {d.name for d in declarations(path, include_helpers=True)}
        for span in ENTRY_RE.findall(section):
            match = DECL_RE.fullmatch(span) or ALIAS_RE.fullmatch(span)
            if match and (name := match["name"].removeprefix("_root_.")):
                if not mentioned(name, source_names) and not any(
                    name.endswith("." + short) for short in source_names
                ):
                    errors.append(f"{relative}: stale SUMMARY.md entry `{span}`")
        declaration_count += len(owned)
        for declaration in owned:
            if not mentioned(declaration.name, entries):
                missing_count += 1
                errors.append(
                    f"{relative}:{declaration.line}: public {declaration.kind} "
                    f"`{declaration.name}` is missing from its SUMMARY.md section"
                )

    if errors:
        print("\n".join(errors), file=sys.stderr)
        print(
            f"Summary ownership failed: {len(errors)} errors "
            f"({missing_count} missing public declarations).",
            file=sys.stderr,
        )
        return 1

    print(
        f"Summary ownership passed ({len(files)} module headings, "
        f"{declaration_count} public source declarations)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
