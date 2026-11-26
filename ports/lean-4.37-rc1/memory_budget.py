"""Size the next backend's worker pool from current headroom and a soft RAM budget."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

MIB = 1024 ** 2
GIB = 1024 ** 3
# The existing file-build scheduler's measured per-lane peak on CompStark.
LANE_BYTES = 2765 * MIB


def parse_budget(text):
    if text == 'auto':
        return None
    match = re.fullmatch(r'([1-9][0-9]*)(MiB|GiB)', text)
    if not match:
        raise argparse.ArgumentTypeError('use auto or a positive size such as 8GiB or 512MiB')
    return int(match[1]) * {'MiB': MIB, 'GiB': GIB}[match[2]]


def mac_free_bytes(stats):
    # Use genuinely free pages. Inactive/compressed memory might require eviction or I/O.
    page_size = re.search(r'page size of (\d+) bytes', stats)
    free = re.search(r'^Pages free:\s*(\d+)\.', stats, re.MULTILINE)
    if page_size and free:
        return int(page_size[1]) * int(free[1])
    return None


def command_output(argv):
    try:
        return subprocess.check_output(argv, stderr=subprocess.DEVNULL, text=True, timeout=1)
    except (OSError, subprocess.SubprocessError):
        return ''


def memory_sample():
    if sys.platform == 'darwin':
        available = mac_free_bytes(command_output(['/usr/bin/vm_stat']))
        level = command_output(['/usr/sbin/sysctl', '-n', 'kern.memorystatus_vm_pressure_level']).strip()
        pressure = {'1': 'normal', '2': 'warning', '4': 'critical'}.get(level, 'unknown')
        return available, pressure, 'macOS free pages'
    if sys.platform.startswith('linux'):
        try:
            match = re.search(r'^MemAvailable:\s*(\d+) kB', Path('/proc/meminfo').read_text(), re.MULTILINE)
            available = int(match[1]) * 1024 if match else None
            membership = Path('/proc/self/cgroup').read_text().splitlines()
            group = next((row[3:] for row in membership if row.startswith('0::')), None)
            root = Path('/sys/fs/cgroup')
            # A cgroup namespace can expose only the root limit (or an unresolvable parent).
            directories = [root]
            if group and '..' not in Path(group).parts:
                directory = root / group.lstrip('/')
                while directory != root:
                    directories.append(directory)
                    directory = directory.parent
            for directory in directories:
                limit_file = directory / 'memory.max'
                if limit_file.exists():
                    limit = limit_file.read_text().strip()
                    if limit.isdecimal():
                        current = int((directory / 'memory.current').read_text())
                        cap = max(0, int(limit) - current)
                        available = cap if available is None else min(available, cap)
            return available, 'unknown', 'Linux MemAvailable and visible cgroup v2 limits'
        except (OSError, ValueError):
            pass
    return None, 'unknown', 'unavailable'


def worker_plan(budget, max_jobs, sample):
    available, pressure, source = sample
    # Leave headroom for the editor and OS. Reclaimable CPU/GPU memory stays shared.
    headroom = None if available is None else max(0, available - max(available // 4, GIB))
    effective = headroom if budget is None else (budget if headroom is None else min(budget, headroom))
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else os.cpu_count() or 1
    # One worker can still try an oversized module. A RAM budget sizes concurrency, not individual allocations.
    jobs = min(8, max_jobs, cpus, max(1, (effective or 0) // LANE_BYTES))
    if available is None or pressure in ('warning', 'critical'):
        jobs = 1
    return dict(source=source, available_bytes=available, pressure=pressure,
                requested_budget_bytes=budget, effective_budget_bytes=effective,
                estimated_bytes_per_worker=LANE_BYTES, max_jobs=max_jobs, workers=jobs)


def backend_env(plan, mode, backend, inherited):
    jobs = plan['workers']
    # Each Leap lane starts a kernel worker. Keep nested pools at one for a build.
    if mode == 'build' and backend == 'leap':
        controls = {'LEAP_BUILD_LANES': 1 if sys.platform == 'darwin' else jobs, 'KERNEL_THREADS': 1, 'LEAN_NUM_THREADS': 1}
    elif backend == 'stock':
        controls = {'LEAN_NUM_THREADS': jobs}
    elif backend in ('leap', 'con-ron', 'nanoda'):
        controls = {'KERNEL_THREADS': jobs}
    else:
        controls = {}
    result = {}
    for name, count in controls.items():
        setting = inherited.get(name)
        if setting and setting.isdecimal() and int(setting) > 0:
            count = min(count, int(setting))
        result[name] = str(count)
    return result
