#!/usr/bin/env python3
"""build-cpu.py OUT [SECONDS] [--cpus LIST]: sample CPU time (scoped to CPUs when given) and a leap build's zygote.

Every SECONDS (default 2) a line of OUT (JSON lines): seconds since the start; the shares of the selected CPUs' time
since the previous line spent in user code, in the kernel (system, irq and softirq) and idle or waiting; and of the
build's zygote (the `leap-elab build` process whose parent is not one): its pid, its user and system CPU seconds so far,
its resident memory and its number of mappings; and the number of `leap-elab build` processes.
Captures a final sample on SIGTERM/SIGINT so the zygote's final CPU time is recorded accurately.
"""
import json
import os
import signal
import sys
import time


def parse_cpu_list(spec):
    cpus = set()
    for part in spec.split(','):
        part = part.strip()
        if not part:
            continue
        if '-' in part:
            lo, hi = part.split('-', 1)
            cpus.update(range(int(lo), int(hi) + 1))
        else:
            cpus.add(int(part))
    return cpus


args = sys.argv[1:]
cpus = None
positional = []
i = 0
while i < len(args):
    if args[i] == '--cpus' and i + 1 < len(args):
        cpus = parse_cpu_list(args[i + 1])
        i += 2
    elif args[i].startswith('--cpus='):
        cpus = parse_cpu_list(args[i].split('=', 1)[1])
        i += 1
    else:
        positional.append(args[i])
        i += 1

out_path = positional[0]
interval = float(positional[1]) if len(positional) > 1 else 2.0
ticks = os.sysconf('SC_CLK_TCK')
page = os.sysconf('SC_PAGE_SIZE')
cpu_tags = {f'cpu{c}' for c in cpus} if cpus is not None else None


def machine():
    user = kernel = idle = total = 0
    with open('/proc/stat') as f:
        for line in f:
            parts = line.split()
            if not parts or not parts[0].startswith('cpu'):
                break
            if cpu_tags is None:
                if parts[0] != 'cpu':
                    continue
            elif parts[0] not in cpu_tags:
                continue
            v = [int(x) for x in parts[1:]]
            # user nice system idle iowait irq softirq steal
            user += v[0] + v[1]
            kernel += v[2] + v[5] + v[6]
            idle += v[3] + v[4]
            total += sum(v[:8])
            if cpu_tags is None:
                break
    return user, kernel, idle, total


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


stop = False


def handle_stop(_signum, _frame):
    global stop
    stop = True


signal.signal(signal.SIGTERM, handle_stop)
signal.signal(signal.SIGINT, handle_stop)

start = time.monotonic()
before = machine()


def emit_sample(out):
    global before
    now = machine()
    user, kernel, idle, total = (b - a for a, b in zip(before, now))
    before = now
    if total <= 0:
        return
    processes = builds()
    row = {
        't': round(time.monotonic() - start, 2),
        'user': round(100 * user / total, 2),
        'kernel': round(100 * kernel / total, 2),
        'idle': round(100 * idle / total, 2),
        'builds': len(processes),
    }
    zygotes = [pid for pid, (parent, *_rest) in processes.items() if parent not in processes]
    if zygotes:
        pid = min(zygotes)
        _parent, utime, stime, rss = processes[pid]
        try:
            with open(f'/proc/{pid}/maps') as f:
                mappings = sum(1 for _ in f)
        except OSError:
            mappings = 0
        row.update(
            zygote=pid,
            zygoteUser=round(utime / ticks, 2),
            zygoteSystem=round(stime / ticks, 2),
            zygoteRss=rss * page,
            zygoteMappings=mappings,
        )
    out.write(json.dumps(row) + '\n')
    out.flush()


with open(out_path, 'w') as out:
    while not stop:
        time.sleep(interval)
        emit_sample(out)
