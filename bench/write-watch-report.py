#!/usr/bin/env python3
"""write-watch-report.py REPORTS BINARY [TOP] [--strict]: summarize and reconcile a write-watch build.

REPORTS is the concatenated write-watch JSONL (header, dispatch events from the zygote, terminal lane
reports, and the zygote terminal report); BINARY is the leap-elab binary whose debug info resolves stack
frames. Reconciles every dispatched attemptId against a terminal lane report, requires the zygote report
when watchZygote is enabled, and flags coverage loss (widened unprotects, fault buffer exhaustion, re-arm
overflow) or malformed lines as INCONCLUSIVE (exiting 2 with --strict).
"""
import json
import subprocess
import sys
from collections import defaultdict

args = [a for a in sys.argv[1:] if a != '--strict']
strict = '--strict' in sys.argv[1:]
reports_path, binary = args[0], args[1]
top = int(args[2]) if len(args) > 2 else 40

headers = []
dispatches = {}
lanes = []
zygotes = []
malformed = 0

with open(reports_path) as f:
    for lineno, raw in enumerate(f, 1):
        s = raw.strip()
        if not s:
            continue
        try:
            rec = json.loads(s)
        except json.JSONDecodeError as e:
            malformed += 1
            print(f"ERROR: malformed JSON at {reports_path}:{lineno}: {e}", file=sys.stderr)
            continue
        kind = rec.get('record')
        if kind == 'header':
            headers.append(rec)
        elif kind == 'dispatch':
            dispatches[rec['attemptId']] = rec
        elif kind == 'report' or 'byPhase' in rec:
            role = rec.get('role', 'zygote' if rec.get('label') == 'zygote' else 'lane')
            if role == 'zygote':
                zygotes.append(rec)
            else:
                lanes.append(rec)
        else:
            malformed += 1

watch_lane = any(h.get('watchLane', True) for h in headers) if headers else True
watch_zygote = any(h.get('watchZygote', True) for h in headers) if headers else True

seen_attempts = {}
duplicate_attempts = []
for r in lanes:
    aid = r.get('attemptId')
    if aid is not None:
        if aid in seen_attempts:
            duplicate_attempts.append(aid)
        seen_attempts[aid] = r

missing_attempts = sorted(aid for aid in dispatches if aid not in seen_attempts) if watch_lane else []
unmatched_reports = sorted(aid for aid in seen_attempts if dispatches and aid not in dispatches)
missing_zygote = watch_zygote and len(zygotes) == 0
coverage_lost_reports = [
    r for r in (lanes + zygotes)
    if r.get('coverageLost') or r.get('overflowUnprotects', 0) > 0
    or r.get('faultsDropped', 0) > 0 or r.get('rearmOverflow')
    or r.get('totalFaults', 0) > r.get('recorded', 0)
]
inconclusive = bool(
    malformed or missing_attempts or duplicate_attempts or unmatched_reports
    or missing_zygote or coverage_lost_reports or (not headers and not dispatches)
)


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
    ("lanes, during their module's build (phases 1-3, after phase-0 re-arm)", lanes, (1, 2, 3)),
    ("lanes, during their setup (phase 0)", lanes, (0,)),
    ("lanes, all phases (0-3)", lanes, (0, 1, 2, 3)),
    ("zygote, to its base and published state", zygotes, (0, 1, 2, 3)),
]
ranked = [(title, records, phases, stacks(records, phases)) for title, records, phases in sections]

addresses = sorted({f[1:] for _, _, _, found in ranked for (_, _, frames), _ in found[:top] for f in frames if f.startswith('+0x')})
names = {}
if addresses:
    lines = subprocess.run(['addr2line', '-f', '-C', '-e', binary], input='\n'.join(addresses) + '\n', text=True,
                           capture_output=True, check=True).stdout.splitlines()
    for i, address in enumerate(addresses):
        names['+' + address] = f"{lines[2 * i][:120]} ({lines[2 * i + 1].rsplit('/', 1)[-1]})"

print(f"== reconciliation: dispatched={len(dispatches)} laneReports={len(lanes)} "
      f"missingAttempts={len(missing_attempts)} duplicateAttempts={len(duplicate_attempts)} "
      f"zygoteReports={len(zygotes)} coverageLost={len(coverage_lost_reports)} "
      f"malformed={malformed} verdict={'INCONCLUSIVE' if inconclusive else 'COMPLETE'}")
if missing_attempts:
    sample = [(aid, dispatches[aid].get('module')) for aid in missing_attempts[:20]]
    print(f"  MISSING attempts (first 20): {sample}")
if coverage_lost_reports:
    sample = [(r.get('label'), r.get('attemptId'), r.get('overflowUnprotects'), r.get('faultsDropped'), r.get('rearmOverflow'))
              for r in coverage_lost_reports[:20]]
    print(f"  COVERAGE LOST (first 20): {sample}")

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

if strict and inconclusive:
    sys.exit(2)
