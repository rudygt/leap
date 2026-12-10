#!/usr/bin/env python3
"""build-cpu.py OUT [SECONDS]: sample the machine's CPU time and a leap build's zygote until killed.

Every SECONDS (default 5) a line of OUT (JSON lines): seconds since the start; the shares of all CPUs' time since the
previous line spent in user code, in the kernel (system, irq and softirq) and idle or waiting; and of the build's
zygote (the `leap-elab build` process whose parent is not one): its pid, its user and system CPU seconds so far, its
resident memory and its number of mappings; and the number of `leap-elab build` processes. The kernel's share of a
lanes build is its forks, exits and page faults; the zygote's CPU time is what dispatch costs.
"""
import json
import os
import sys
import time

out_path = sys.argv[1]
interval = float(sys.argv[2]) if len(sys.argv) > 2 else 5.0
ticks = os.sysconf('SC_CLK_TCK')
page = os.sysconf('SC_PAGE_SIZE')


def machine():
    with open('/proc/stat') as f:
        v = [int(x) for x in f.readline().split()[1:]]
    # user nice system idle iowait irq softirq steal
    return v[0] + v[1], v[2] + v[5] + v[6], v[3] + v[4], sum(v[:8])


def builds():
    """The `leap-elab build` processes: pid -> (parent pid, user ticks, system ticks, resident pages)."""
    found = {}
    for pid in os.listdir('/proc'):
        if not pid.isdigit():
            continue
        try:
            with open(f'/proc/{pid}/cmdline', 'rb') as f:
                cmd = f.read().split(b'\0')
            if len(cmd) < 2 or not cmd[0].endswith(b'leap-elab') or cmd[1] != b'build':
                continue
            with open(f'/proc/{pid}/stat') as f:
                st = f.read().rsplit(')', 1)[1].split()
            found[int(pid)] = (int(st[1]), int(st[11]), int(st[12]), int(st[21]))
        except (OSError, IndexError, ValueError):
            pass
    return found


start = time.monotonic()
before = machine()
with open(out_path, 'w') as out:
    while True:
        time.sleep(interval)
        now = machine()
        user, kernel, idle, total = (b - a for a, b in zip(before, now))
        before = now
        total = max(total, 1)
        processes = builds()
        row = {'t': round(time.monotonic() - start, 1), 'user': round(100 * user / total, 2),
               'kernel': round(100 * kernel / total, 2), 'idle': round(100 * idle / total, 2), 'builds': len(processes)}
        zygotes = [pid for pid, (parent, *_rest) in processes.items() if parent not in processes]
        if zygotes:
            pid = min(zygotes)
            _parent, utime, stime, rss = processes[pid]
            try:
                with open(f'/proc/{pid}/maps') as f:
                    mappings = sum(1 for _ in f)
            except OSError:
                mappings = 0
            row.update(zygote=pid, zygoteUser=round(utime / ticks, 2), zygoteSystem=round(stime / ticks, 2),
                       zygoteRss=rss * page, zygoteMappings=mappings)
        out.write(json.dumps(row) + '\n')
        out.flush()
