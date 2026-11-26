#!/usr/bin/env python3
"""Check an export against a digest from a trusted source and the port's native kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

LEAN = {'version': '4.37.0-rc1', 'githash': '0b77e12952ad39077d80d8bd6b66d601f225c321'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', required=True, choices=['leap', 'con-ron', 'nanoda'])
    parser.add_argument('--kernel', type=Path, help='path to the port binary for --backend leap')
    parser.add_argument('--permit-axiom', action='append', default=[], help='allowed axiom for nanoda')
    parser.add_argument('--sha256', required=True, help='expected export digest from the trusted build')
    parser.add_argument('export', type=Path)
    args = parser.parse_args()
    if args.backend == 'leap' and not args.kernel:
        parser.error('--backend leap requires --kernel')
    if args.backend != 'leap' and args.kernel:
        parser.error('--kernel applies only to the Leap backend')
    try:
        # The checker reads the exact bytes we hashed, including if the source path is replaced.
        with args.export.open('rb') as source, tempfile.NamedTemporaryFile(buffering=0) as snapshot:
            digest = hashlib.sha256()
            for block in iter(lambda: source.read(1024 * 1024), b''):
                digest.update(block)
                snapshot.write(block)
            if digest.hexdigest() != args.sha256:
                print('export differs from the trusted digest', file=sys.stderr)
                return 1
            snapshot.seek(0)
            header = json.loads(snapshot.readline()).get('meta', {})
            if header.get('lean') != LEAN or header.get('format') != {'version': '3.1.0'}:
                print('unsupported Lean identity or export format', file=sys.stderr)
                return 2
            snapshot.seek(0)
            if args.backend == 'leap':
                if not args.kernel.is_file():
                    print(f'Leap kernel unavailable: {args.kernel}', file=sys.stderr)
                    return 2
                code = subprocess.run([str(args.kernel.resolve())], stdin=snapshot).returncode
            else:
                # Resolve the tool inside the pinned release even when PATH contains another checker.
                prefix = subprocess.check_output(['elan', 'run', 'leanprover/lean4:v4.37.0-rc1',
                                                  'lean', '--print-prefix'], text=True).strip()
                checker = Path(prefix) / 'bin' / ('con-ron' if args.backend == 'con-ron' else 'nanoda_bin')
                if not checker.is_file():
                    print(f'checker unavailable: {checker}', file=sys.stderr)
                    return 2
                threads = int(os.environ.get('KERNEL_THREADS', '1'))
                if threads < 1:
                    raise ValueError('KERNEL_THREADS must be positive')
                if args.backend == 'con-ron':
                    code = subprocess.run([str(checker), '--verified', f'--jobs={threads}', snapshot.name]).returncode
                else:
                    with tempfile.NamedTemporaryFile(mode='w') as config:
                        json.dump(dict(export_file_path=snapshot.name, permitted_axioms=args.permit_axiom,
                            unpermitted_axiom_hard_error=True, num_threads=threads, nat_extension=True,
                            string_extension=True, pp_to_stdout=True), config)
                        config.flush()
                        code = subprocess.run([str(checker), config.name]).returncode
                    # This binary can panic on invalid terms. It has no distinct documented decline code.
                    if code != 0:
                        print(f'nanoda exited {code}', file=sys.stderr)
                        return 3
            # Leap documents exit 2 for unsupported terms. Only the adapter's own checks
            # above establish that distinction for the bundled independent checkers.
            if args.backend == 'leap' and code == 2:
                return 2
            return code if code in (0, 1) else 3
    except (ValueError, AttributeError, OSError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 3


if __name__ == '__main__':
    sys.exit(main())
