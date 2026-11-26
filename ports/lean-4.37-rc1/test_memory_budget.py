import argparse
import unittest
from unittest.mock import patch

from memory_budget import GIB, MIB, backend_env, mac_free_bytes, parse_budget, worker_plan


class BudgetTests(unittest.TestCase):
    def test_mac_page_size(self):
        text = 'Mach Virtual Memory Statistics: (page size of 16384 bytes)\nPages free:  3.\nPages inactive:  7.\n'
        self.assertEqual(mac_free_bytes(text), 3 * 16384)
        self.assertIsNone(mac_free_bytes('no statistics'))

    def test_dual_caps_and_worker_floor(self):
        for budget, free, pressure, max_jobs in [(8*GIB, 64*GIB, 'normal', 8),
                                                  (None, 1, 'normal', 4),
                                                  (None, 64*GIB, 'warning', 4),
                                                  (64*GIB, None, 'unknown', 4)]:
            plan = worker_plan(budget, max_jobs, (free, pressure, 'fixture'))
            if budget == 8*GIB:
                self.assertLessEqual(plan['workers'], 2)
                self.assertEqual(plan['effective_budget_bytes'], budget)
            else:
                self.assertEqual(plan['workers'], 1)

    def test_backend_controls_observe_user_caps(self):
        plan = {'workers': 4}
        self.assertEqual(backend_env(plan, 'build', 'stock', {'LEAN_NUM_THREADS': '2'}),
                         {'LEAN_NUM_THREADS': '2'})
        for platform, lanes in [('linux', '4'), ('darwin', '1')]:
            with patch('memory_budget.sys.platform', platform):
                self.assertEqual(backend_env(plan, 'build', 'leap', {'LEAP_BUILD_LANES': '8'}),
                                 {'LEAP_BUILD_LANES': lanes, 'KERNEL_THREADS': '1', 'LEAN_NUM_THREADS': '1'})

    def test_cli_units(self):
        self.assertIsNone(parse_budget('auto'))
        self.assertEqual(parse_budget('512MiB'), 512*MIB)
        for value in ('-1GiB', '0GiB', '512', '512MB'):
            with self.assertRaises(argparse.ArgumentTypeError):
                parse_budget(value)
