"""Exercise the fallback contract without running Lean or compiling on the host."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from iterate import TOOLCHAIN, check_beam_save

RUNNER = Path(__file__).with_name('iterate.py')


class FallbackTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        (self.root / 'lean-toolchain').write_text(TOOLCHAIN + '\n')
        self.export = self.root / 'proof.ndjson'
        self.export.write_text('fixture\n')
        self.manifest = self.root / 'manifest.json'
        self.manifest.write_text(json.dumps(dict(toolchain=TOOLCHAIN,
            sha256=hashlib.sha256(self.export.read_bytes()).hexdigest(),
            includes_proofs=True, complete_closure=True)))

    def command(self, code):
        return [sys.executable, '-c', f'raise SystemExit({code})']

    def invoke(self, mode, commands, extra=()):
        config = self.root / 'config.json'
        config.write_text(json.dumps(dict(toolchain=TOOLCHAIN, **{mode: commands})))
        argv = [sys.executable, str(RUNNER), mode, '--project', str(self.root),
                '--config', str(config), *extra]
        if mode == 'verify':
            argv += ['--export', str(self.export), '--export-manifest', str(self.manifest)]
        result = subprocess.run(argv, capture_output=True, text=True)
        report = json.loads(Path(json.loads(result.stdout)['report']).read_text()) if result.stdout else None
        return result, report

    def test_build_failure_falls_back_and_preserves_reason(self):
        result, report = self.invoke('build', {'leap': self.command(7), 'stock': self.command(0)})
        self.assertEqual(result.returncode, 0)
        self.assertEqual(report['backend'], 'stock')
        self.assertEqual(report['attempts'][0]['code'], 7)
        self.assertTrue(Path(report['attempts'][0]['log']).exists())

    def test_stock_attempt_receives_budgeted_threads(self):
        command = [sys.executable, '-c', 'import os; print(os.environ["LEAN_NUM_THREADS"])']
        result, report = self.invoke('build', {'stock': command}, ['--memory-budget', '512MiB'])
        self.assertEqual(result.returncode, 0, result.stderr)
        stock = report['attempts'][-1]
        self.assertEqual(stock['memory']['workers'], 1)
        self.assertEqual(Path(stock['log']).read_text().strip(), '1')

    def test_check_rejection_never_falls_back(self):
        result, report = self.invoke('verify', {'leap': self.command(1), 'nanoda': self.command(0)})
        self.assertEqual(result.returncode, 1)
        self.assertEqual(report['result'], 'rejected')
        self.assertEqual(len(report['attempts']), 1)

    def test_unsupported_checker_falls_back(self):
        result, report = self.invoke('verify', {'leap': self.command(2), 'con-ron': self.command(0)})
        self.assertEqual(result.returncode, 0)
        self.assertEqual(report['backend'], 'con-ron')

    def test_checker_crash_is_error(self):
        result, report = self.invoke('verify', {'leap': self.command(3), 'con-ron': self.command(0)})
        self.assertEqual(result.returncode, 1)
        self.assertEqual(report['result'], 'checker-error')
        self.assertEqual(len(report['attempts']), 1)

    def test_timeout_and_missing_executable_are_visible(self):
        result, report = self.invoke('verify', {
            'leap': [sys.executable, '-c', 'import time; time.sleep(10)'],
            'con-ron': [str(self.root / 'missing')], 'nanoda': self.command(0)},
            ['--timeout', '0.2'])
        self.assertEqual(result.returncode, 0)
        self.assertEqual([r['status'] for r in report['attempts']], ['timeout', 'unavailable', 'completed'])

    def test_changed_export_is_refused_before_checker_runs(self):
        self.export.write_text('changed\n')
        result, report = self.invoke('verify', {'leap': self.command(0)})
        self.assertNotEqual(result.returncode, 0)
        self.assertIsNone(report)
        self.assertIn('toolchain/hash mismatch', result.stderr)

    def test_wrong_project_toolchain_is_refused(self):
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v4.35.0\n')
        result, report = self.invoke('build', {'stock': self.command(0)})
        self.assertNotEqual(result.returncode, 0)
        self.assertIsNone(report)

    def test_no_checker_is_not_success(self):
        result, report = self.invoke('verify', {})
        self.assertEqual(result.returncode, 1)
        self.assertEqual(report['result'], 'failed')

    def test_file_falls_back_only_without_live_owner(self):
        (self.root / 'A.lean').write_text('example : True := True.intro\n')
        elan = self.root / 'elan'
        elan.write_text('#!' + sys.executable + '''
import os, sys, json
if 'lean-beam' in sys.argv:
    print(json.dumps({'ok': False, 'error': {'code': os.environ['BEAM_ERROR'], 'message': 'reason'}}))
    sys.exit(3)
sys.exit(0 if sys.argv[3:] == ['lake', 'build', './A.lean:olean'] else 1)
''')
        elan.chmod(0o755)
        for error, expected_backend, expected_status in [
            ('noLiveSession', 'stock', 'unavailable'), ('saveTraceStale', 'beam', 'dependency-stale'),
            ('invalidParams', 'beam', 'save-failed')]:
            with self.subTest(error=error), patch.dict(os.environ, {
                'PATH': str(self.root) + os.pathsep + os.environ['PATH'], 'BEAM_ERROR': error}):
                result = subprocess.run([sys.executable, str(RUNNER), 'build', '--project', str(self.root),
                    '--file', 'A.lean', '--beam-session', str(self.root / 'session')], text=True, capture_output=True)
                report = json.loads(Path(json.loads(result.stdout)['report']).read_text())
                self.assertEqual(report['backend'], expected_backend)
                self.assertEqual(report['attempts'][0]['status'], expected_status)
                self.assertEqual(result.returncode, 0 if expected_backend == 'stock' else 1)

    def test_beam_checkpoint_requires_real_matching_outputs(self):
        source = Path('A.lean')
        (self.root / source).write_text('example : True := True.intro\n')
        before = hashlib.sha256((self.root / source).read_bytes()).digest()
        paths = {ext: self.root / ('A.' + ext) for ext in ('olean', 'ilean', 'trace')}
        paths['olean'].write_bytes(b'olean')
        paths['ilean'].write_bytes(b'ilean')
        paths['trace'].write_text(json.dumps({'inputs': [[str(self.root / source), 'abc']]}))
        result = {**{ext: str(path) for ext, path in paths.items()}, 'workspace': {'root': str(self.root)},
                  'source_hash': 'abc', 'path': str(source), 'version': 1,
                  'sync': {'path': str(source), 'version': 1, 'readiness': {'save_ready': True}}}
        reply = self.root / 'beam.json'
        def check():
            attempt = {'status': 'completed', 'code': 0}
            reply.write_text(json.dumps({'ok': True, 'result': result}))
            check_beam_save(attempt, reply, self.root.resolve(), source, before)
            return attempt['status']
        self.assertEqual(check(), 'completed')
        result['path'] = 'Other.lean'
        self.assertEqual(check(), 'checkpoint-error')
        result['path'] = str(source)
        paths['olean'].write_bytes(b'')
        self.assertEqual(check(), 'checkpoint-error')


if __name__ == '__main__':
    unittest.main()
