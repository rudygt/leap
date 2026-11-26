from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from artifact_root import fingerprint


class ArtifactRootTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / 'x').mkdir()
        for name, data in [('x/B.olean', b'xyz'), ('Z.olean.private', b'def'), ('A.olean', b'abc')]:
            (self.root / name).write_bytes(data)

    def report(self, backend='cpu'):
        return fingerprint(self.root, '*.olean*', backend, 1)

    def test_manifest_order_odd_last_and_file_names(self):
        report = self.report()
        self.assertEqual(report['sha256'], '2290fa66ed9716b81588d36ac7190c704cf243c94794b3d5e173100c7544bb77')
        self.assertEqual(report['bytes'], 9)
        self.assertEqual(report['files'], 3)
        (self.root / 'A.olean').rename(self.root / 'B.olean')
        self.assertNotEqual(self.report()['sha256'], report['sha256'])

    def test_missing_tools_fall_back_in_auto_mode_only(self):
        with patch('artifact_root.shutil.which', return_value=None):
            report = self.report('auto')
            self.assertEqual(report['sha256'], self.report()['sha256'])
            self.assertEqual(report['first_level']['backend'], 'cpu')
            with self.assertRaises(ValueError):
                self.report('metal')

    def test_rejects_symlink_leaf(self):
        (self.root / 'external.olean').symlink_to(self.root / 'A.olean')
        with self.assertRaises(OSError):
            self.report()
