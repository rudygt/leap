#!/usr/bin/env python3
"""window.py OUT.json CMD...: run CMD (a build, already pinned to its CPUs) and record its build window into OUT.json:
the wall time from its exec to its exit (wallSeconds), its user and kernel instructions and cycles with every process it
starts (perf stat's inherited counting: workers, lanes and the kernel process included; each counter's running and
enabled time, which differ when the PMU was multiplexed), CPUs 0-7's busy and idle time over the window (/proc/stat),
and the window's disk reads (/proc/diskstats over the whole disks: bytes and milliseconds). Exits with CMD's status.
Benchmark setup, cache preparation and cleanup belong outside it."""
import json, os, subprocess, sys, tempfile, time
from pathlib import Path

EVENTS = ['instructions:u', 'instructions:k', 'cycles:u', 'cycles:k']
CPUS = range(8)


def cpu_ticks():
    ticks = {}
    for line in Path('/proc/stat').read_text().splitlines():
        f = line.split()
        if f[0].startswith('cpu') and f[0] != 'cpu' and int(f[0][3:]) in CPUS:
            v = list(map(int, f[1:9]))
            ticks[f[0]] = (sum(v) - v[3] - v[4], v[3] + v[4])  # busy, idle (idle and iowait)
    return ticks


def disk_reads():
    disks = {p.name for p in Path('/sys/block').iterdir() if (p / 'device').exists()}
    sectors = millis = 0
    for line in Path('/proc/diskstats').read_text().splitlines():
        f = line.split()
        if f[2] in disks:
            sectors += int(f[5])
            millis += int(f[6])
    return sectors * 512, millis


def main():
    out, cmd = Path(sys.argv[1]), sys.argv[2:]
    hz = os.sysconf('SC_CLK_TCK')
    with tempfile.NamedTemporaryFile('r', suffix='.perf') as perf:
        ticks0, (bytes0, ms0) = cpu_ticks(), disk_reads()
        start = time.monotonic_ns()
        status = subprocess.run(['perf', 'stat', '-x', ',', '-e', ','.join(EVENTS), '-o', perf.name, '--', *cmd]).returncode
        wall = (time.monotonic_ns() - start) / 1e9
        ticks1, (bytes1, ms1) = cpu_ticks(), disk_reads()
        counters = {}
        for line in perf.read().splitlines():
            f = line.split(',')
            if len(f) >= 6 and f[2] in EVENTS:
                counters[f[2]] = {'count': int(f[0]) if f[0].isdigit() else None, 'runNs': int(f[3]), 'enabledPercent': float(f[4])}
    busy = sum(ticks1[c][0] - ticks0[c][0] for c in ticks1) / hz
    idle = sum(ticks1[c][1] - ticks0[c][1] for c in ticks1) / hz
    out.write_text(json.dumps({'exit': status, 'wallSeconds': wall, 'counters': counters,
                               'cpus': {'list': '0-7', 'busySeconds': busy, 'idleSeconds': idle},
                               'diskRead': {'bytes': bytes1 - bytes0, 'millis': ms1 - ms0}}) + '\n')
    sys.exit(status)


main()
