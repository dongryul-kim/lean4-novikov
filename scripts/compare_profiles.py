#!/usr/bin/env python3
"""Flag wall-time regressions between two matching local profile runs."""

import argparse
import csv
from decimal import Decimal, InvalidOperation
from pathlib import Path


MATCH_KEYS = (
    "lean", "lake", "manifest", "lakefile", "host", "kernel", "processors", "profiler_threshold_ms"
)


def load_run(directory):
    metadata = (directory / "metadata.txt").read_text().splitlines()
    details = dict(line.split("=", 1) for line in metadata)
    for key in MATCH_KEYS:
        if not details.get(key) or details[key] == "unknown":
            raise ValueError(f"{directory}: missing {key} metadata")

    times = {}
    with (directory / "timings.tsv").open(newline="") as stream:
        rows = csv.reader(stream, delimiter="\t")
        header = next(rows, [])
        if header[:2] != ["file", "wall_seconds"]:
            raise ValueError(f"{directory}: expected file and wall_seconds columns")
        for row in rows:
            if len(row) != len(header) or not row[0]:
                raise ValueError(f"{directory}: malformed row {rows.line_num}")
            name, wall = row[:2]
            if name in times:
                raise ValueError(f"{directory}: duplicate timing for {name}")
            try:
                seconds = Decimal(wall)
            except InvalidOperation:
                raise ValueError(f"{directory}: invalid wall_seconds for {name}") from None
            if not seconds.is_finite() or seconds <= 0:
                raise ValueError(f"{directory}: expected positive wall_seconds for {name}")
            times[name] = seconds
    if not times or times.keys() == {"clean-build"}:
        raise ValueError(f"{directory}: no file timings")
    return details, times


def compare(baseline, current):
    old_meta, old = load_run(baseline)
    new_meta, new = load_run(current)
    for key in MATCH_KEYS:
        if old_meta[key] != new_meta[key]:
            raise ValueError(f"{key} differs: {old_meta[key]} vs {new_meta[key]}")
    if old.keys() != new.keys():
        raise ValueError(f"unmatched timings: {', '.join(sorted(old.keys() ^ new.keys()))}")

    flagged = False
    for name, before in old.items():
        after = new[name]
        delta = after - before
        percent = 100 * delta / before
        limit_pct, limit_s = (10, 5) if before >= 30 else (20, 1)
        slow = percent > limit_pct and delta > limit_s
        flagged |= slow
        print(f"{name}: {before}s -> {after}s ({delta:+.3f}s, {percent:+.1f}%)"
              + ("  possible regression; rerun to confirm" if slow else ""))
    return int(flagged)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="baseline profile directory")
    parser.add_argument("current", type=Path, help="new profile directory")
    args = parser.parse_args()
    try:
        return compare(args.baseline, args.current)
    except (OSError, ValueError, csv.Error) as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
