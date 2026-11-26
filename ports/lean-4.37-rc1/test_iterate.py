"""Exercise the fallback contract without running Lean or compiling on the host."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from iterate import TOOLCHAIN

RUNNER = Path(__file__).with_name('iterate.py')


class FallbackTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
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


if __name__ == '__main__':
    unittest.main()
