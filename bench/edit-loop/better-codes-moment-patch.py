#!/usr/bin/env python3
"""Print a unified diff that makes the 49 binary-lower moment shards independently importable."""

import argparse
import difflib
import os
from pathlib import Path
import subprocess
import sys


REVISION = "b5305f3129ed90875c37d00f13c4e3bde6b3f581"
DIRECTORY = Path("ProximityPrize/SubmissionBinaryLower")
PREFIX = "ProximityPrize.SubmissionBinaryLower"


def import_line(module):
    return f"import {PREFIX}.{module}\n"


def file_diff(path, before, after, *, new_file=False):
    name = path.as_posix()
    header = f"diff --git a/{name} b/{name}\n"
    if new_file:
        header += "new file mode 100644\n"
    changes = difflib.unified_diff(before, after, fromfile="/dev/null" if new_file else f"a/{name}",
                                   tofile=f"b/{name}")
    return header + "".join(changes)


def moment_patch(checkout):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    if head != REVISION:
        raise ValueError(f"expected Better Codes revision {REVISION}, found {head}")
    aggregate = DIRECTORY / "KernelMomentAll.lean"
    if os.path.lexists(checkout / aggregate):
        raise ValueError(f"{aggregate} already exists")

    def replace_first(module, predecessor, replacement, second_import):
        path = DIRECTORY / f"{module}.lean"
        lines = (checkout / path).read_bytes().decode("utf-8").splitlines(keepends=True)
        first = import_line(predecessor)
        if lines[:2] != [first, import_line(second_import)] or lines.count(first) != 1:
            raise ValueError(f"unexpected imports in {path}")
        return file_diff(path, lines, replacement + lines[1:])

    if not (checkout / DIRECTORY / "KernelMoment0.lean").read_bytes().startswith(
            import_line("B6402DimensionBudget").encode()):
        raise ValueError("unexpected imports in KernelMoment0.lean")
    shards = [f"KernelMoment{i}" for i in range(49)]
    diffs = [replace_first(shard, predecessor, [], "B6402DimensionBudget")
             for predecessor, shard in zip(shards, shards[1:])]
    diffs.append(file_diff(aggregate, [], [import_line(shard) for shard in shards], new_file=True))
    diffs.append(replace_first("KernelPriceTarget0", shards[-1], [import_line("KernelMomentAll")], "B6402PriceAtoms"))
    return "".join(diffs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Better Codes checkout pinned at b5305f3")
    args = parser.parse_args()
    try:
        sys.stdout.write(moment_patch(args.checkout))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
