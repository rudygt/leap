#!/usr/bin/env python3
"""Run a pinned build/check chain, retaining every attempt and its provenance.

Adapters are explicit argv arrays, never shell snippets. See README.md for exit codes.
No successful result is cached here; Lake and Leap retain their own incremental state.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
import uuid

from memory_budget import backend_env, memory_sample, parse_budget, worker_plan

TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'


def run(argv, cwd, env, timeout, log):
    start = time.monotonic()
    try:
        with log.open('wb') as output:
            process = subprocess.Popen(argv, cwd=cwd, env=env, stdout=output,
                                       stderr=subprocess.STDOUT, start_new_session=True)
            try:
                code = process.wait(timeout=timeout)
                status = 'completed'
            except (subprocess.TimeoutExpired, KeyboardInterrupt) as error:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                if isinstance(error, KeyboardInterrupt):
                    raise
                code, status = None, 'timeout'
    except FileNotFoundError as error:
        log.write_text(str(error) + '\n')
        code, status = None, 'unavailable'
    return dict(argv=argv, code=code, status=status,
                seconds=round(time.monotonic() - start, 3), log=str(log))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['build', 'verify', 'doctor'])
    parser.add_argument('--project', type=Path, required=True)
    parser.add_argument('--config', type=Path)
    parser.add_argument('--target', default='')
    parser.add_argument('--export', type=Path, dest='export_path')
    parser.add_argument('--export-manifest', type=Path)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--timeout', type=float, default=300)
    parser.add_argument('--memory-budget', type=parse_budget, default='auto', metavar='auto|SIZE',
                        help='soft budget for sizing worker pools, e.g. 8GiB or 512MiB (default: auto)')
    parser.add_argument('--max-jobs', type=int, default=8,
                        help='upper bound on the worker setting for a backend (default: 8)')
    args = parser.parse_args()
    if args.max_jobs < 1:
        parser.error('--max-jobs must be positive')
    if args.timeout <= 0:
        parser.error('--timeout must be positive')
    project = args.project.resolve()
    if (project / 'lean-toolchain').read_text().strip() != TOOLCHAIN:
        parser.error(f'project must pin {TOOLCHAIN}; refusing cross-version artifacts')
    config = json.loads(args.config.read_text()) if args.config else {}
    if config and config.get('toolchain') != TOOLCHAIN:
        parser.error('adapter config must name the exact pinned toolchain')
    commands = config.get(args.mode, {})
    if args.mode == 'doctor':
        print(json.dumps({'toolchain': TOOLCHAIN, 'project': str(project),
                          'memory': worker_plan(args.memory_budget, args.max_jobs, memory_sample()),
                          'build': config.get('build', {}),
                          'verify': config.get('verify', {}),
                          'note': 'Configured adapters and current memory sample.'}, indent=2))
        return 0
    digest = None
    export = args.export_path.resolve() if args.export_path else None
    if args.mode == 'verify':
        if not export or not args.export_manifest:
            parser.error('verify requires --export and --export-manifest')
        manifest = json.loads(args.export_manifest.read_text())
        with export.open('rb') as stream:
            hasher = hashlib.sha256()
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                hasher.update(chunk)
            digest = hasher.hexdigest()
        if manifest.get('toolchain') != TOOLCHAIN or manifest.get('sha256') != digest:
            parser.error('export manifest toolchain/hash mismatch')
        if manifest.get('includes_proofs') is not True or manifest.get('complete_closure') is not True:
            parser.error('verification requires full proofs and the complete dependency closure')
    base = (args.out or project / '.leap-port' / '4.37.0-rc1').resolve()
    work = base / 'runs' / (time.strftime('%Y%m%d-%H%M%S') + '-' + uuid.uuid4().hex[:8])
    work.mkdir(parents=True)
    env = os.environ.copy()
    # These are for adapters; they must keep Leap snapshots out of the stock Lake build tree.
    env['LEAP_PORT_OUT'] = str(base / 'leap')
    env['LEAP_PORT_TOOLCHAIN'] = TOOLCHAIN
    values = dict(project=str(project), out=str(base / 'leap'), target=args.target,
                  export=str(export or ''), toolchain=TOOLCHAIN)
    attempts = []
    report = dict(toolchain=TOOLCHAIN, mode=args.mode, project=str(project),
                  target=args.target, export_sha256=digest if export else None,
                  attempts=attempts, result='failed', backend=None)
    chain = ['leap', 'stock'] if args.mode == 'build' else ['leap', 'con-ron', 'nanoda', 'stock']
    try:
        for backend in chain:
            command = commands.get(backend)
            if args.mode == 'build' and backend == 'stock' and not command:
                command = ['elan', 'run', TOOLCHAIN, 'lake', 'build']
                if args.target:
                    command.append('{target}')
            if not command:
                attempts.append(dict(backend=backend, status='not-configured'))
                continue
            if not isinstance(command, list) or not command or not all(isinstance(a, str) for a in command):
                raise ValueError(f'{backend}: expected a nonempty argv array')
            argv = [a.format_map(values) for a in command]
            plan = worker_plan(args.memory_budget, args.max_jobs, memory_sample())
            settings = backend_env(plan, args.mode, backend, env)
            attempt = run(argv, project, {**env, **settings}, args.timeout, work / f'{backend}.log')
            attempt['memory'] = {**plan, 'environment': settings}
            attempt['backend'] = backend
            attempts.append(attempt)
            code = attempt['code']
            if code == 0:
                report.update(result='built' if args.mode == 'build' else 'verified', backend=backend)
                break
            # A checker rejection is authoritative. Only an explicit unsupported result,
            # missing executable, or timeout permits trying another checker.
            if args.mode == 'verify' and attempt['status'] == 'completed' and code != 2:
                report.update(result='rejected' if code == 1 else 'checker-error', backend=backend)
                break
    except KeyboardInterrupt:
        report['result'] = 'interrupted'
    finally:
        path = work / 'report.json'
        path.write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps({'result': report['result'], 'backend': report['backend'],
                          'report': str(path)}))
    return 0 if report['result'] in ('built', 'verified') else 1


if __name__ == '__main__':
    sys.exit(main())
