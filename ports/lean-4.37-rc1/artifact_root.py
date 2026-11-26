#!/usr/bin/env python3
"""Compute a deterministic SHA-256 Merkle root for a set of Lean artifacts.

The leaf is SHA256(0x00 || uint64be(path byte length) || relative path || SHA256(file)).
Paths use filesystem bytes and '/' separators, sorted bytewise. Each parent is
SHA256(left || right), with the last node duplicated at each odd-width level.
The final digest is SHA256(b'leap-artifact-root-v1\\0' || uint64be(leaf count) || top).
A one-file tree uses its leaf directly as the top. The experiment requires a nonempty set.
"""
import argparse
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from time import monotonic

PROBE = Path(__file__).resolve().parent / 'metal-probe' / 'run.sh'


def artifact_paths(directory, pattern):
    def raise_error(error):
        raise error

    paths = []
    for current, _, filenames in os.walk(directory, onerror=raise_error):
        for filename in filenames:
            if fnmatch.fnmatchcase(filename, pattern):
                path = Path(current) / filename
                name = os.fsencode(path.relative_to(directory).as_posix())
                paths.append((name, path))
    return sorted(paths)


def artifact_leaf(name, path):
    # Opening with NOFOLLOW keeps a racing rename from turning a leaf into a link.
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as stream:
        before = os.fstat(fd)
        if not stat.S_ISREG(before.st_mode):
            raise ValueError(f'expected a regular artifact file: {path}')
        digest = hashlib.sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
        after = os.fstat(fd)
        if (before.st_size, before.st_ctime_ns) != (after.st_size, after.st_ctime_ns):
            raise ValueError(f'artifact changed while reading: {path}')
    leaf = b'\x00' + len(name).to_bytes(8, 'big') + name + digest.digest()
    return hashlib.sha256(leaf).digest(), after.st_size


def parents(nodes):
    return [hashlib.sha256(nodes[i] + nodes[min(i + 1, len(nodes) - 1)]).digest()
            for i in range(0, len(nodes), 2)]


def first_level(nodes, backend, budget_mib):
    if backend == 'cpu':
        return parents(nodes), {'backend': 'cpu'}
    if sys.platform != 'darwin' or not shutil.which('xcrun'):
        if backend == 'metal':
            raise ValueError('Metal requires macOS and the Apple command line tools')
        return parents(nodes), {'backend': 'cpu', 'fallback_reason': 'Metal command line tools unavailable'}
    with tempfile.TemporaryDirectory(prefix='leap-artifact-hash-') as temporary:
        directory = Path(temporary)
        pairs, digests = directory / 'pairs', directory / 'digests'
        with pairs.open('wb') as output:
            for i in range(0, len(nodes), 2):
                output.write(nodes[i])
                output.write(nodes[min(i + 1, len(nodes) - 1)])
        argv = [str(PROBE), '--input', str(pairs), '--output', str(digests),
                '--backend', backend, '--budget-mib', str(budget_mib)]
        process = subprocess.run(argv, capture_output=True, text=True)
        if process.returncode:
            raise ValueError(f'Metal probe exited {process.returncode}: {process.stderr.strip()}')
        summary = json.loads(process.stdout)
        raw = digests.read_bytes()
        expected = (len(nodes) + 1) // 2
        if len(raw) != 32 * expected or summary.get('parents') != expected:
            raise ValueError('Metal probe returned the wrong number of digests')
        if summary.get('digests_sha256') != hashlib.sha256(raw).hexdigest():
            raise ValueError('Metal probe output differs from its reported digest')
        return [raw[i:i + 32] for i in range(0, len(raw), 32)], summary


def fingerprint(directory, pattern, backend, budget_mib):
    start = monotonic()
    entries = artifact_paths(directory, pattern)
    if not entries:
        raise ValueError(f'no files match {pattern!r} under {directory}')
    nodes, total_bytes = [], 0
    for name, path in entries:
        leaf, size = artifact_leaf(name, path)
        nodes.append(leaf)
        total_bytes += size
    first_started = monotonic()
    summary = {'backend': 'cpu', 'reason': 'single leaf'}
    if len(nodes) > 1:
        nodes, summary = first_level(nodes, backend, budget_mib)
    first_finished = monotonic()
    while len(nodes) > 1:
        nodes = parents(nodes)
    top = hashlib.sha256(b'leap-artifact-root-v1\x00' + len(entries).to_bytes(8, 'big') + nodes[0]).hexdigest()
    return {'format': 'leap-artifact-root-v1', 'sha256': top, 'files': len(entries), 'bytes': total_bytes,
            'pattern': pattern, 'requested_backend': backend, 'probe_budget_mib': budget_mib,
            'first_level': summary, 'leaf_seconds': first_started - start,
            'first_level_seconds': first_finished - first_started, 'total_seconds': monotonic() - start}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--pattern', default='*.olean*', help='shell pattern matched against each file name')
    parser.add_argument('--backend', choices=['cpu', 'auto', 'metal'], default='cpu')
    parser.add_argument('--budget-mib', type=int, default=8, help='working buffer budget passed to the Metal probe')
    args = parser.parse_args()
    if args.budget_mib <= 0:
        parser.error('--budget-mib must be positive')
    try:
        report = fingerprint(args.directory, args.pattern, args.backend, args.budget_mib)
    except (ValueError, OSError) as error:
        parser.exit(1, f'{error}\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
