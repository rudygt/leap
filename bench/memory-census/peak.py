#!/usr/bin/env python3
"""peak.py PID: until process PID exits, its process tree's total Pss every 0.5 s (each process's smaps_rollup), and at
the end the largest total and when it was reached, as one JSON line: {"peakPss", "peakSeconds", "samples"}."""
import json, os, sys, time

root = int(sys.argv[1])


def tree(pid):
    found, todo = [], [pid]
    while todo:
        p = todo.pop()
        found.append(p)
        try:
            for t in os.listdir(f'/proc/{p}/task'):
                todo += [int(c) for c in open(f'/proc/{p}/task/{t}/children').read().split()]
        except OSError:
            pass
    return found


def pss(pid):
    try:
        for line in open(f'/proc/{pid}/smaps_rollup'):
            if line.startswith('Pss:'):
                return int(line.split()[1]) << 10
    except PermissionError:
        try:
            for line in open(f'/proc/{pid}/status'):
                if line.startswith('VmRSS:'):
                    return int(line.split()[1]) << 10
        except OSError:
            pass
    except OSError:
        pass
    return 0


start, peak, at, samples = time.monotonic(), 0, 0.0, 0
while os.path.exists(f'/proc/{root}'):
    total = sum(pss(p) for p in tree(root))
    samples += 1
    if total > peak:
        peak, at = total, time.monotonic() - start
    time.sleep(0.5)
print(json.dumps({'peakPss': peak, 'peakSeconds': round(at, 1), 'samples': samples}))
