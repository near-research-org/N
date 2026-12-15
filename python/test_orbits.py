import shutil
import unittest
from unittest.mock import patch
from dataclasses import replace
from itertools import product

from orbits import streaming_add, turns, verify


class TestOrbits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.first, cls.second = turns(2)

    def test_reusable_observations(self):
        for turn in (self.first, self.second):
            self.assertLess(turn.error, 1e-8)
            self.assertEqual(turn.outputs, (0, 1, 1, 2))
            for x, y, carry in product(range(2), repeat=3):
                bit, out = turn.column(x, y, carry)
                self.assertEqual(bit + 2*out, x+y+carry)

    def test_ripple_without_restarting_the_field(self):
        self.assertEqual(streaming_add(31, 17), 48)
        with self.assertRaises(ValueError):
            streaming_add(-1, 0)

    def test_malformed_and_missing_readings_are_rejected(self):
        for kwargs in (dict(error=float('nan')), dict(error=.01), dict(outputs=(0, 1, 1))):
            with self.assertRaises(ArithmeticError):
                replace(self.first, **kwargs)
        with patch('orbits.run_io', return_value=iter(())):
            with self.assertRaisesRegex(ArithmeticError, 'Incomplete flight'):
                list(turns(1))

    @unittest.skipUnless(shutil.which('bend'), 'Bend 2 required')
    def test_library_uses_detector_results(self):
        verify(self.first)
        changed = replace(self.first, outputs=(0, 1, 1, 1))
        with self.assertRaisesRegex(ArithmeticError, 'adder failed'):
            verify(changed)
