#!/usr/bin/env python3
"""write-watch-report.py REPORTS BINARY [TOP] [--strict] [--zero] [--expected-modules PATH] [--json-out PATH] [--allow-empty]:
summarize, reconcile, and gate a write-watch build.

REPORTS is the concatenated write-watch JSONL (header, dispatch events from the zygote, terminal lane
reports, and the zygote terminal report); BINARY is the leap-elab binary whose debug info resolves stack
frames.

Reconciles every dispatched attemptId against a unique terminal lane report with matching module label,
rejects duplicate dispatch IDs, rejects zero-lane runs (unless --allow-empty), requires exactly one
zygote report per header when watchZygote is enabled, optionally verifies every expected source-built
module is represented, and flags any coverage loss or malformed JSON as INCONCLUSIVE (exit 2 with
--strict). With --zero, also fails (exit 3) on any watched write in any phase (including phase 0 setup).
"""
import argparse
import json
import subprocess
import sys
from collections import defaultdict
from pathlib import Path


def parse_args(argv):
    p = argparse.ArgumentParser(add_help=True)
    p.add_argument('reports', help='Path to write-watch JSONL file')
    p.add_argument('binary', help='Path to leap-elab binary for addr2line')
    p.add_argument('top', nargs='?', type=int, default=40, help='Top stacks per section')
    p.add_argument('--strict', action='store_true', help='Exit 2 on INCONCLUSIVE reconciliation')
    p.add_argument('--zero', action='store_true', help='Exit 3 if any watched write occurs in any phase (including setup)')
    p.add_argument('--zero-non-dso', action='store_true', help='Exit 3 if any non-DSO write occurs in any phase (including setup)')
    p.add_argument('--allow-empty', action='store_true', help='Allow 0 dispatched lane attempts')
    p.add_argument('--expected-modules', help='Optional status.jsonl or progress.jsonl of expected source-built modules')
    p.add_argument('--json-out', help='Optional path to write structured JSON reconciliation summary')
    return p.parse_args(argv)


def load_expected_modules(path):
    expected = set()
    for raw in Path(path).read_text().splitlines():
        s = raw.strip()
        if not s:
            continue
        try:
            rec = json.loads(s)
        except json.JSONDecodeError:
            continue
        mod = rec.get('module')
        if not mod:
            continue
        # progress.jsonl records built modules with `status`/`artifact`; status.jsonl uses `status == 'built'`
        status = rec.get('status')
        if status is None or status == 'built':
            if not rec.get('fromCache', False):
                expected.add(mod)
    return expected


def count_non_dso(records, phases):
    total = 0
    for r in records:
        for s in r.get('stacks', []):
            if s.get('phase') in phases and s.get('kind') != 'dso':
                total += s.get('count', 0)
    return total


def main(argv):
    opts = parse_args(argv)
    headers = []
    dispatches = {}
    duplicate_dispatches = []
    lanes = []
    zygotes = []
    malformed = 0

    with open(opts.reports) as f:
        for lineno, raw in enumerate(f, 1):
            s = raw.strip()
            if not s:
                continue
            try:
                rec = json.loads(s)
            except json.JSONDecodeError as e:
                malformed += 1
                print(f"ERROR: malformed JSON at {opts.reports}:{lineno}: {e}", file=sys.stderr)
                continue
            kind = rec.get('record')
            if kind == 'header':
                headers.append(rec)
            elif kind == 'dispatch':
                aid = rec.get('attemptId')
                if aid is None:
                    malformed += 1
                    continue
                if aid in dispatches:
                    duplicate_dispatches.append(aid)
                else:
                    dispatches[aid] = rec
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
    untagged_lanes = 0
    label_mismatches = []
    for r in lanes:
        aid = r.get('attemptId')
        if aid is None:
            untagged_lanes += 1
            continue
        if aid in seen_attempts:
            duplicate_attempts.append(aid)
        seen_attempts[aid] = r
        disp = dispatches.get(aid)
        if disp is not None:
            expected_mod = disp.get('module')
            got_label = r.get('label')
            if expected_mod is not None and got_label != expected_mod:
                label_mismatches.append((aid, expected_mod, got_label))

    missing_attempts = sorted(aid for aid in dispatches if aid not in seen_attempts) if watch_lane else []
    unmatched_reports = sorted(aid for aid in seen_attempts if aid not in dispatches)
    expected_zygotes = len(headers) if (watch_zygote and headers) else (1 if watch_zygote else 0)
    zygote_count_mismatch = watch_zygote and (len(zygotes) != expected_zygotes)
    empty_run = watch_lane and not opts.allow_empty and len(dispatches) == 0

    missing_expected_modules = []
    if opts.expected_modules and watch_lane:
        expected_mods = load_expected_modules(opts.expected_modules)
        reported_mods = {r.get('label') for r in lanes if r.get('label')}
        missing_expected_modules = sorted(expected_mods - reported_mods)

    coverage_lost_reports = [
        r for r in (lanes + zygotes)
        if r.get('coverageLost') or r.get('overflowUnprotects', 0) > 0
        or r.get('unexpectedEfaults', 0) > 0
        or r.get('faultsDropped', 0) > 0 or r.get('rearmOverflow')
        or r.get('totalFaults', 0) > r.get('recorded', 0)
    ]
    inconclusive = bool(
        malformed
        or not headers
        or duplicate_dispatches
        or missing_attempts
        or duplicate_attempts
        or untagged_lanes
        or unmatched_reports
        or label_mismatches
        or zygote_count_mismatch
        or empty_run
        or missing_expected_modules
        or coverage_lost_reports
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

    addresses = sorted({
        f[1:] for _, _, _, found in ranked for (_, _, frames), _ in found[:opts.top]
        for f in frames if f.startswith('+0x')
    })
    names = {}
    if addresses and Path(opts.binary).exists():
        lines = subprocess.run(
            ['addr2line', '-f', '-C', '-e', opts.binary],
            input='\n'.join(addresses) + '\n', text=True, capture_output=True, check=True,
        ).stdout.splitlines()
        for i, address in enumerate(addresses):
            names['+' + address] = f"{lines[2 * i][:120]} ({lines[2 * i + 1].rsplit('/', 1)[-1]})"

    lane_setup_writes = sum(r['byPhase'][0] for r in lanes)
    lane_module_writes = sum(sum(r['byPhase'][1:]) for r in lanes)
    lane_total_writes = sum(r['totalFaults'] for r in lanes)
    zygote_writes = sum(r['totalFaults'] for r in zygotes)
    lane_non_dso_writes = count_non_dso(lanes, (0, 1, 2, 3))
    zygote_non_dso_writes = count_non_dso(zygotes, (0, 1, 2, 3))

    zero_all_pass = (not inconclusive) and (lane_total_writes == 0) and (zygote_writes == 0)
    zero_non_dso_pass = (not inconclusive) and (lane_non_dso_writes == 0) and (zygote_non_dso_writes == 0)

    print(
        f"== reconciliation: headers={len(headers)} dispatched={len(dispatches)} laneReports={len(lanes)} "
        f"missingAttempts={len(missing_attempts)} duplicateDispatches={len(duplicate_dispatches)} "
        f"duplicateAttempts={len(duplicate_attempts)} unmatchedReports={len(unmatched_reports)} "
        f"labelMismatches={len(label_mismatches)} zygoteReports={len(zygotes)}/{expected_zygotes} "
        f"missingExpectedModules={len(missing_expected_modules)} coverageLost={len(coverage_lost_reports)} "
        f"malformed={malformed} emptyRun={int(empty_run)} "
        f"verdict={'INCONCLUSIVE' if inconclusive else 'COMPLETE'} "
        f"zeroAll={'PASS' if zero_all_pass else 'FAIL'} zeroNonDso={'PASS' if zero_non_dso_pass else 'FAIL'}"
    )
    if duplicate_dispatches:
        print(f"  DUPLICATE dispatches (first 20): {duplicate_dispatches[:20]}")
    if missing_attempts:
        sample = [(aid, dispatches[aid].get('module')) for aid in missing_attempts[:20]]
        print(f"  MISSING attempts (first 20): {sample}")
    if unmatched_reports:
        print(f"  UNMATCHED lane reports (first 20): {unmatched_reports[:20]}")
    if label_mismatches:
        print(f"  LABEL mismatches (first 20): {label_mismatches[:20]}")
    if missing_expected_modules:
        print(f"  MISSING expected modules (first 20): {missing_expected_modules[:20]}")
    if coverage_lost_reports:
        sample = [
            (r.get('label'), r.get('attemptId'), r.get('overflowUnprotects'), r.get('faultsDropped'), r.get('rearmOverflow'))
            for r in coverage_lost_reports[:20]
        ]
        print(f"  COVERAGE LOST (first 20): {sample}")

    for title, records, phases, found in ranked:
        writes = [sum(r['byPhase'][p] for p in phases) for r in records]
        writing = sorted(((w, r['label']) for w, r in zip(writes, records) if w), reverse=True)
        unrecorded = sum(max(0, r['totalFaults'] - r['recorded']) for r in records)
        print(
            f"== {title}: {sum(writes)} writes in {len(writing)} of {len(records)} processes"
            + (f" (max {writing[0][0]}, median of all {sorted(writes)[len(writes) // 2]})" if writing else "")
            + (f"; {unrecorded} writes beyond the record" if unrecorded else "")
        )
        for w, label in writing[:20]:
            print(f"  {w:8d}  {label}")
        for (kind, phase, frames), (count, processes, label) in found[:opts.top]:
            print(f"  -- {count} writes in {processes} processes, {kind}, phase {phase}, e.g. {label}")
            for frame in frames:
                print(f"       {names.get(frame, frame)}")

    summary = {
        'headers': len(headers),
        'dispatchedAttempts': len(dispatches),
        'lanes': len(lanes),
        'missingAttempts': len(missing_attempts),
        'duplicateDispatches': len(duplicate_dispatches),
        'duplicateAttempts': len(duplicate_attempts),
        'untaggedLanes': untagged_lanes,
        'unmatchedReports': len(unmatched_reports),
        'labelMismatches': len(label_mismatches),
        'zygoteReports': len(zygotes),
        'expectedZygotes': expected_zygotes,
        'missingExpectedModules': len(missing_expected_modules),
        'coverageLost': len(coverage_lost_reports),
        'malformed': malformed,
        'emptyRun': empty_run,
        'inconclusive': inconclusive,
        'laneSetupWrites': lane_setup_writes,
        'laneModuleWrites': lane_module_writes,
        'laneTotalWrites': lane_total_writes,
        'lanesWritingInModule': sum(1 for r in lanes if sum(r['byPhase'][1:])),
        'zygoteWrites': zygote_writes,
        'laneNonDsoWrites': lane_non_dso_writes,
        'zygoteNonDsoWrites': zygote_non_dso_writes,
        'zeroAllPass': zero_all_pass,
        'zeroNonDsoPass': zero_non_dso_pass,
    }
    if opts.json_out:
        Path(opts.json_out).write_text(json.dumps(summary, indent=1) + '\n')

    if opts.strict and inconclusive:
        return 2
    if opts.zero and not zero_all_pass:
        return 2 if inconclusive else 3
    if opts.zero_non_dso and not zero_non_dso_pass:
        return 2 if inconclusive else 3
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
