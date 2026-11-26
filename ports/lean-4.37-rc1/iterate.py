#!/usr/bin/env python3
"""Run a pinned build/check chain, retaining every attempt and its provenance.

Adapters are explicit argv arrays, never shell snippets. See README.md for exit codes.
No successful result is cached here; Lake and Leap retain their own incremental state.
"""
import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import signal
import struct
import subprocess
import sys
import time
import uuid

from memory_budget import backend_env, memory_sample, parse_budget, worker_plan

TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'


def run(argv, cwd, env, timeout, log, reply=None):
    start = time.monotonic()
    try:
        with log.open('wb') as output, (reply.open('wb') if reply else nullcontext(output)) as stdout:
            process = subprocess.Popen(argv, cwd=cwd, env=env, stdout=stdout,
                                       stderr=output, start_new_session=True)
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


def lake_source_hash(source):
    """Lake.Hash.ofText on UTF-8 source, for the little-endian 4.37-rc1 toolchain."""
    data = source.replace(b'\r\n', b'\n')
    # Lean's runtime/hash.cpp uses MurmurHash64A; lean_string_hash seeds it with 11.
    mask = (1 << 64) - 1
    m = 0xc6a4a7935bd1e995
    h = 11 ^ ((len(data) * m) & mask)
    whole = len(data) - len(data) % 8
    for word, in struct.iter_unpack('<Q', memoryview(data)[:whole]):
        word = (word * m) & mask
        word = ((word ^ (word >> 47)) * m) & mask
        h = ((h ^ word) * m) & mask
    if whole < len(data):
        h = ((h ^ int.from_bytes(data[whole:], 'little')) * m) & mask
    h = ((h ^ (h >> 47)) * m) & mask
    h ^= h >> 47
    # Lake.Hash.ofHashable mixes Hash.nil (1723) with String.hash using lean_uint64_mix_hash.
    h = (h * m) & mask
    h = h ^ (h >> 47) ^ m
    return f'{((1723 ^ h) * m) & mask:016x}'


def checkpoint_artifacts(result, outputs, project):
    """Match the file set returned by Beam to Lake's ModuleOutputDescrs."""
    public = project / result['olean']
    parts = [('olean', '.olean')]
    for name, extension in [('olean_server', '.olean.server'), ('olean_private', '.olean.private')]:
        if result.get(name) is not None:
            parts.append((name, extension))
    if type(outputs['m']) is not bool or (not outputs['m'] and len(parts) != 1):
        raise ValueError('invalid olean parts for checkpoint module mode')
    descriptors = outputs['o']
    if (not isinstance(descriptors, list) or len(parts) != len(descriptors)
            or any(not desc.endswith(ext) for (_, ext), desc in zip(parts, descriptors))):
        raise ValueError('checkpoint olean parts differ from the Lake trace')
    files = parts + [('ilean', '.ilean'), ('trace', '.trace')]
    if not outputs['i'].endswith('.ilean'):
        raise ValueError('missing ilean descriptor in Lake trace')
    for name, key, ext in [('ir', 'r', '.ir'), ('ir_sig', 'rs', '.ir.sig'), ('c', 'c', '.c')]:
        if result.get(name) is not None or key in outputs:
            if result.get(name) is None or not outputs.get(key, '').endswith(ext):
                raise ValueError(f'checkpoint {name} differs from the Lake trace')
            files.append((name, ext))
    paths = {}
    for name, ext in files:
        path = project / result[name]
        expected = public.with_suffix(ext)
        # C lives in the configured IR directory. The other parts share the olean directory.
        if (not path.is_file() or path.stat().st_size == 0
                or (path.name != expected.name if name == 'c' else not path.samefile(expected))):
            raise ValueError(f'invalid checkpoint artifact: {path}')
        paths[name] = str(path)
    return paths


def check_beam_save(attempt, reply, project, source, before):
    """Only accept a completed checkpoint for this source. Beam checks Lake's dependency trace."""
    attempt['reply'] = str(reply)
    if attempt['status'] != 'completed':
        return
    try:
        message = json.loads(reply.read_bytes())
        if message['ok'] is False and attempt['code'] != 0:
            error = message['error']
            attempt['reason'] = error['message']
            attempt['status'] = {'noLiveSession': 'unavailable', 'saveTraceStale': 'dependency-stale'}.get(
                error['code'], 'save-failed')
            return
        if message['ok'] is not True or attempt['code'] != 0:
            raise ValueError('inconsistent Beam exit code and response')
        result = message['result']
        sync = result['sync']
        if (Path(result['workspace']['root']).resolve() != project
                or result['path'] != str(source) or sync['path'] != str(source)
                or sync['version'] != result['version'] or sync['readiness']['save_ready'] is not True):
            raise ValueError('checkpoint does not match the requested project, source, or save readiness')
        trace = json.loads((project / result['trace']).read_bytes())
        input_file = project / source
        current = input_file.read_bytes()
        source_hash = lake_source_hash(current)
        if (hashlib.sha256(current).digest() != before or result['source_hash'] != source_hash
                or not any(value == source_hash and (project / name).resolve() == input_file
                           for name, value in trace['inputs'])):
            raise ValueError('source changed during save or does not match the checkpoint trace')
        attempt['artifacts'] = checkpoint_artifacts(result, trace['outputs'], project)
    except (OSError, ValueError, TypeError, KeyError, AttributeError) as error:
        attempt.update(status='checkpoint-error', reason=str(error))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['build', 'verify', 'doctor'])
    parser.add_argument('--project', type=Path, required=True)
    parser.add_argument('--config', type=Path)
    parser.add_argument('--target', default='')
    parser.add_argument('--file', type=Path, help='build one project-relative Lean source and its olean')
    parser.add_argument('--beam-session', type=Path,
                        help='try an existing Beam session for --file and record stale dependency errors')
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
    source = args.file
    if args.beam_session and not source:
        parser.error('--beam-session requires build --file')
    if source:
        if args.mode != 'build' or args.target or args.config:
            parser.error('--file uses the bundled single-file builders and requires build without --target or --config')
        if source.is_absolute() or '..' in source.parts or source.suffix != '.lean':
            parser.error('--file must be a project-relative .lean source')
        resolved = (project / source).resolve()
        if not resolved.is_relative_to(project) or not resolved.is_file():
            parser.error('--file must identify an existing source inside the project')
        source = resolved.relative_to(project)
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
    if source:
        report['file'] = str(source)
        chain = ['stock']
        # A relative path, even when it resembles a flag or a Lake target name.
        commands = {'stock': ['elan', 'run', TOOLCHAIN, 'lake', 'build', './{file}:olean']}
        values['file'] = str(source)
        if args.beam_session:
            values['session'] = str(args.beam_session.resolve())
            commands['beam'] = ['elan', 'run', TOOLCHAIN, 'lean-beam', '--root', '{project}',
                                '--session-dir', '{session}', 'save', '{file}']
            chain = ['beam', 'stock']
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
            reply = work / 'beam.json' if backend == 'beam' else None
            before = hashlib.sha256((project / source).read_bytes()).digest() if reply else None
            attempt = run(argv, project, {**env, **settings}, args.timeout, work / f'{backend}.log', reply)
            attempt['memory'] = {**plan, 'environment': settings}
            attempt['backend'] = backend
            attempts.append(attempt)
            code = attempt['code']
            if reply:
                check_beam_save(attempt, reply, project, source, before)
                if attempt['status'] == 'unavailable':
                    continue
                if attempt['status'] != 'completed':
                    report.update(result='failed', backend='beam')
                    break
            if code == 0:
                report.update(result='built' if args.mode == 'build' else 'verified', backend=backend)
                break
            if source:
                report['backend'] = backend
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
