#!/usr/bin/env python3
"""Regression tests for bench/write-watch-report.py (Astra M1 review findings 1 & 2)."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

REPORT = Path(__file__).resolve().parent / 'write-watch-report.py'


def run_reporter(records, extra_args=(), expected_modules=None):
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        rp = d / 'ww.jsonl'
        rp.write_text('\n'.join(json.dumps(r) for r in records) + '\n')
        cmd = [sys.executable, '-B', str(REPORT), str(rp), '/nonexistent/bin', *extra_args]
        out_json = d / 'summary.json'
        cmd += ['--json-out', str(out_json)]
        if expected_modules is not None:
            mp = d / 'status.jsonl'
            mp.write_text('\n'.join(json.dumps({'module': m, 'status': 'built'}) for m in expected_modules) + '\n')
            cmd += ['--expected-modules', str(mp)]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        summary = json.loads(out_json.read_text())
        return proc.returncode, proc.stdout, summary


HEADER = {'record': 'header', 'mode': 'all', 'watchLane': True, 'watchZygote': True}


def lane_report(aid, mod, setup=0, mod_writes=0, kind='anon'):
    stacks = []
    if setup:
        stacks.append({'kind': kind, 'phase': 0, 'count': setup, 'frames': ['0x1000']})
    if mod_writes:
        stacks.append({'kind': kind, 'phase': 1, 'count': mod_writes, 'frames': ['0x2000']})
    tot = setup + mod_writes
    return {
        'record': 'report', 'role': 'lane', 'attemptId': aid, 'label': mod, 'status': 'normal',
        'totalFaults': tot, 'recorded': tot, 'overflowUnprotects': 0, 'faultsDropped': 0,
        'rearmOverflow': False, 'coverageLost': False,
        'byPhase': [setup, mod_writes, 0, 0], 'stacks': stacks,
    }


def zygote_report(writes=0):
    stacks = [{'kind': 'anon', 'phase': 2, 'count': writes, 'frames': ['0x3000']}] if writes else []
    return {
        'record': 'report', 'role': 'zygote', 'attemptId': 0, 'label': 'zygote', 'status': 'normal',
        'totalFaults': writes, 'recorded': writes, 'overflowUnprotects': 0, 'faultsDropped': 0,
        'rearmOverflow': False, 'coverageLost': False,
        'byPhase': [0, 0, writes, 0], 'stacks': stacks,
    }


# 1. Clean complete run with 0 writes passes --strict --zero.
rc, _, s = run_reporter(
    [HEADER, {'record': 'dispatch', 'attemptId': 1, 'module': 'M.A'}, lane_report(1, 'M.A'), zygote_report()],
    extra_args=('--strict', '--zero'),
    expected_modules=['M.A'],
)
assert rc == 0 and not s['inconclusive'] and s['zeroAllPass'], (rc, s)

# 2. One setup write is COMPLETE under --strict, but FAILS under --zero (exit 3) (Astra finding 1).
rc, _, s = run_reporter(
    [HEADER, {'record': 'dispatch', 'attemptId': 1, 'module': 'M.A'}, lane_report(1, 'M.A', setup=1), zygote_report()],
    extra_args=('--strict', '--zero'),
)
assert rc == 3 and not s['inconclusive'] and not s['zeroAllPass'] and s['laneSetupWrites'] == 1, (rc, s)

# 3. Header + lone zygote with 0 lanes FAILS --strict (exit 2) (Astra finding 2).
rc, _, s = run_reporter([HEADER, zygote_report()], extra_args=('--strict',))
assert rc == 2 and s['inconclusive'] and s['emptyRun'], (rc, s)

# 4. Duplicate dispatch IDs with a single terminal FAILS --strict (exit 2) (Astra finding 2).
rc, _, s = run_reporter(
    [
        HEADER,
        {'record': 'dispatch', 'attemptId': 1, 'module': 'M.A'},
        {'record': 'dispatch', 'attemptId': 1, 'module': 'M.B'},
        lane_report(1, 'M.A'),
        zygote_report(),
    ],
    extra_args=('--strict',),
)
assert rc == 2 and s['inconclusive'] and s['duplicateDispatches'] == 1, (rc, s)

# 5. Missing dispatched attempt FAILS --strict (exit 2).
rc, _, s = run_reporter(
    [HEADER, {'record': 'dispatch', 'attemptId': 1, 'module': 'M.A'}, zygote_report()],
    extra_args=('--strict',),
)
assert rc == 2 and s['inconclusive'] and s['missingAttempts'] == 1, (rc, s)

# 6. Terminal label mismatch against dispatch FAILS --strict (exit 2).
rc, _, s = run_reporter(
    [HEADER, {'record': 'dispatch', 'attemptId': 1, 'module': 'M.A'}, lane_report(1, 'M.B'), zygote_report()],
    extra_args=('--strict',),
)
assert rc == 2 and s['inconclusive'] and s['labelMismatches'] == 1, (rc, s)

# 7. Two zygote reports for one header FAILS --strict (exit 2).
rc, _, s = run_reporter(
    [HEADER, {'record': 'dispatch', 'attemptId': 1, 'module': 'M.A'}, lane_report(1, 'M.A'), zygote_report(), zygote_report()],
    extra_args=('--strict',),
)
assert rc == 2 and s['inconclusive'] and s['zygoteReports'] == 2 and s['expectedZygotes'] == 1, (rc, s)

# 8. Missing expected module FAILS --strict (exit 2).
rc, _, s = run_reporter(
    [HEADER, {'record': 'dispatch', 'attemptId': 1, 'module': 'M.A'}, lane_report(1, 'M.A'), zygote_report()],
    extra_args=('--strict',),
    expected_modules=['M.A', 'M.B'],
)
assert rc == 2 and s['inconclusive'] and s['missingExpectedModules'] == 1, (rc, s)

print("test-write-watch-report.py: all 8 cases passed")
