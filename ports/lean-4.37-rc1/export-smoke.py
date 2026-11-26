#!/usr/bin/env python3
"""Export the pinned stock smoke theorems and replay their full terms through Leap."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

PORT = Path(__file__).resolve().parent
TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'
ROOTS = ['LeapPortSmoke.addition', 'LeapPortSmoke.concreteDecision', 'LeapPortSmoke.quotientIdentity_eq']
EXPECTED = '26dd69cbdc7da7e36baccab5d9d6802af98e9f5a28891fdd5151f6eab56f5b82'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', required=True, type=Path)
    parser.add_argument('--out', type=Path, default=PORT.parents[1] / '.port-build' / 'exports')
    args = parser.parse_args()
    lake = ['elan', 'run', TOOLCHAIN, 'lake']
    prefix = subprocess.check_output(['elan', 'run', TOOLCHAIN, 'lean', '--print-prefix'], text=True).strip()
    exporter = Path(prefix) / 'bin' / 'leanexport'
    args.out.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix='smoke-', dir=args.out.resolve()))
    project = run / 'project'
    project.mkdir()
    for name in ['lakefile.toml', 'PortSmoke.lean', 'lean-toolchain']:
        shutil.copyfile(PORT / 'smoke' / name, project / name)
    subprocess.run([*lake, 'build'], cwd=project, check=True)
    export = run / 'smoke.ndjson'
    with export.open('wb') as output:
        subprocess.run([*lake, 'env', str(exporter), 'PortSmoke', '--', *ROOTS],
                       cwd=project, stdout=output, check=True)
    data = export.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != EXPECTED:
        raise SystemExit(f'export differs from reviewed smoke closure: {digest}')
    # Resolve complete names as component tuples to preserve literal dots and numeric components.
    names = {0: ()}
    axioms, theorems = set(), set()
    lines = data.splitlines(keepends=True)
    for index, line in enumerate(lines):
        record = json.loads(line)
        if 'in' in record:
            piece = record.get('str', record.get('num'))
            names[record['in']] = (*names[piece['pre']], piece.get('str', piece.get('i')))
        if 'axiom' in record:
            axioms.add(names[record['axiom']['name']])
        if 'thm' in record and 'value' in record['thm']:
            name = names[record['thm']['name']]
            theorems.add(name)
            if name == ('LeapPortSmoke', 'quotientIdentity_eq'):
                mutate_index = index
    if axioms != {('propext',), ('Quot', 'sound')} or not all(tuple(s.split('.')) in theorems for s in ROOTS):
        raise SystemExit('unexpected axiom policy or missing smoke theorem bodies')
    manifest = run / 'manifest.json'
    manifest.write_text(json.dumps(dict(toolchain=TOOLCHAIN, sha256=digest, includes_proofs=True,
        complete_closure=True, exporter='bundled leanexport', roots=ROOTS,
        declared_axioms=['propext', 'Quot.sound']), indent=2) + '\n')
    backends = ['leap', 'con-ron', 'nanoda']
    commands = {}
    for backend in backends:
        command = [sys.executable, str(PORT / 'kernel-adapter.py'), '--backend', backend]
        if backend == 'leap':
            command += ['--kernel', str(args.kernel.resolve())]
        elif backend == 'nanoda':
            command += ['--permit-axiom', 'propext', '--permit-axiom', 'Quot.sound']
        commands[backend] = command + ['--sha256', EXPECTED, '{export}']
    config = run / 'config.json'
    config.write_text(json.dumps({'toolchain': TOOLCHAIN, 'verify': commands}, indent=2) + '\n')
    def verify(label, configured, expected_backend):
        selected = run / f'{label}.json'
        selected.write_text(json.dumps({'toolchain': TOOLCHAIN, 'verify': configured}))
        output = subprocess.check_output([sys.executable, str(PORT / 'iterate.py'), 'verify', '--project', str(project),
            '--config', str(selected), '--export', str(export), '--export-manifest', str(manifest), '--out', str(run)],
            text=True)
        print(output.strip())
        if json.loads(output)['backend'] != expected_backend:
            raise SystemExit(f'expected {expected_backend} for {label}')

    for backend in backends:
        verify(backend, {backend: commands[backend]}, backend)
    fallback = commands.copy()
    fallback['leap'] = [str(run / 'missing-kernel') if arg == str(args.kernel.resolve()) else arg
                        for arg in commands['leap']]
    verify('fallback', fallback, 'con-ron')
    # Pin the mutated bytes for these negative controls so each checker receives the invalid proof.
    theorem = json.loads(lines[mutate_index])
    theorem['thm']['value'] = theorem['thm']['type']
    lines[mutate_index] = json.dumps(theorem).encode() + b'\n'
    bad = run / 'invalid.ndjson'
    bad.write_bytes(b''.join(lines))
    bad_hash = hashlib.sha256(bad.read_bytes()).hexdigest()
    negatives = {}
    for backend, expected_code, diagnostic in [('leap', 1, 'value does not have the declared type'),
            ('con-ron', 1, 'type mismatch in theorem'), ('nanoda', 3, 'nanoda exited 101')]:
        argv = [bad_hash if arg == EXPECTED else str(bad) if arg == '{export}' else arg for arg in commands[backend]]
        result = subprocess.run(argv, capture_output=True, text=True)
        (run / f'{backend}-negative.log').write_text(result.stdout + result.stderr)
        if result.returncode != expected_code or diagnostic not in result.stderr:
            raise SystemExit(f'unexpected {backend} negative result {result.returncode}: {result.stderr}')
        negatives[backend] = {'adapter_code': result.returncode, 'diagnostic': diagnostic}
    print(json.dumps({'run': str(run), 'export_sha256': digest, 'accepted_roots': ROOTS,
                      'accepted_by': backends, 'mutated_proof': negatives}))


if __name__ == '__main__':
    main()
