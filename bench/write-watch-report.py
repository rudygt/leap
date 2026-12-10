#!/usr/bin/env python3
"""write-watch-report.py REPORTS BINARY [TOP]: what a write-watch build (LEAP_WRITE_WATCH) wrote to shared pages.

REPORTS is the build's write-watch lines (bench/memory-milestone/run.sh's OUT/write-watch.jsonl: one per lane process,
labelled with its module, and one for the zygote); BINARY the leap-elab that ran, whose debug information names the
stacks' frames. Prints the lanes' writes to inherited pages during their module's build (phases 1 to 3: there should be
none) with the modules that made most and the TOP (default 40) stacks, then the same for the lanes' setup (phase 0: a
fixed number per lane) and for the zygote's writes to its base while lanes live.
"""
import json
import subprocess
import sys
from collections import defaultdict

reports_path, binary = sys.argv[1], sys.argv[2]
top = int(sys.argv[3]) if len(sys.argv) > 3 else 40
reports = [json.loads(line) for line in open(reports_path) if line.strip()]
lanes = [r for r in reports if r['label'] != 'zygote']
zygotes = [r for r in reports if r['label'] == 'zygote']


def stacks(records, phases):
    """The stacks of `records` in `phases`, most writes first: (kind, phase, frames) -> [writes, reports, a label]."""
    found = defaultdict(lambda: [0, 0, None])
    for r in records:
        for s in r.get('stacks', []):
            if s['phase'] in phases:
                entry = found[(s['kind'], s['phase'], tuple(s['frames']))]
                entry[0] += s['count']
                entry[1] += 1
                entry[2] = entry[2] or r['label']
    return sorted(found.items(), key=lambda kv: -kv[1][0])


sections = [
    ("lanes, during their module's build", lanes, (1, 2, 3)),
    ("lanes, during their setup", lanes, (0,)),
    ("zygote, to its base", zygotes, (0, 1, 2, 3)),
]
ranked = [(title, records, phases, stacks(records, phases)) for title, records, phases in sections]

# One addr2line run names every frame of the stacks printed.
addresses = sorted({f[1:] for _, _, _, found in ranked for (_, _, frames), _ in found[:top] for f in frames if f.startswith('+0x')})
names = {}
if addresses:
    lines = subprocess.run(['addr2line', '-f', '-C', '-e', binary], input='\n'.join(addresses) + '\n', text=True,
                           capture_output=True, check=True).stdout.splitlines()
    for i, address in enumerate(addresses):
        names['+' + address] = f"{lines[2 * i][:120]} ({lines[2 * i + 1].rsplit('/', 1)[-1]})"

for title, records, phases, found in ranked:
    writes = [sum(r['byPhase'][p] for p in phases) for r in records]
    writing = sorted(((w, r['label']) for w, r in zip(writes, records) if w), reverse=True)
    unrecorded = sum(max(0, r['totalFaults'] - r['recorded']) for r in records)
    print(f"== {title}: {sum(writes)} writes in {len(writing)} of {len(records)} processes"
          + (f" (max {writing[0][0]}, median of all {sorted(writes)[len(writes) // 2]})" if writing else "")
          + (f"; {unrecorded} writes beyond the record" if unrecorded else ""))
    for w, label in writing[:20]:
        print(f"  {w:8d}  {label}")
    for (kind, phase, frames), (count, processes, label) in found[:top]:
        print(f"  -- {count} writes in {processes} processes, {kind}, phase {phase}, e.g. {label}")
        for frame in frames:
            print(f"       {names.get(frame, frame)}")
