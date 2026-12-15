import math
import unittest
from array import array
from dataclasses import replace
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from n import run_io
from periodic import ENERGY, PERIOD, check_bracket, export, half_adder, residual, run


class PeriodicTest(unittest.TestCase):
    def test_one_continuous_run_per_input(self):
        self.assertTrue(check_bracket())
        for a,b in product(range(2),repeat=2):
            writes = []

            class Observed(array):
                def __setitem__(self,i,value):
                    writes.append((i,value))
                    super().__setitem__(i,value)

            words = Observed('Q',[a,b,99,0])
            states = list(run(words))
            self.assertEqual(len(states),11)
            self.assertEqual(writes,[(2,a+b)]*10)
            self.assertEqual(list(words),[a,b,a+b,10])
            for state in states[1:]:
                self.assertLess(residual(states[0],state),1e-8)

    def test_motion_and_contact_between_returns(self):
        for bits in [(0,0),(1,0)]:
            words = array('Q',[*bits,99,0])
            trial = half_adder(words)
            frames = list(run_io(trial,steps=101,interval=PERIOD/101,refinement=2))
            self.assertEqual(words[2],sum(bits))
            self.assertEqual(words[3],1)
            self.assertGreater(max(math.dist(states[0].site,frames[0][0].site)
                                   for states in frames),.1)
            for a,b in frames:
                self.assertGreater(math.dist(a.site,b.site),2)
                self.assertLess(math.dist(a.site,b.site),a.energy+b.energy)
                self.assertLess(math.dist(a.direction,[-x for x in b.direction]),1e-9)
                self.assertAlmostEqual(a.energy,ENERGY,places=7)
                self.assertAlmostEqual(b.energy,ENERGY,places=7)

    def test_detuning_preserves_output_but_breaks_return(self):
        words = array('Q',[0,1,99,0])
        start,one,two = run(words,cycles=2,energy=ENERGY+.01)
        self.assertEqual(list(words),[0,1,1,2])
        self.assertGreater(residual(start,one),.01)
        self.assertGreater(residual(start,two),.03)

    def test_level_one_is_near_but_does_not_close(self):
        words = array('Q',[1,1,0,0])
        start,end = run(words,cycles=1,energy=math.e)
        self.assertEqual(list(words),[1,1,2,1])
        self.assertAlmostEqual(math.dist(start[0].site,end[0].site),.0661097124,places=7)

    def test_free_flight_cannot_close_or_add_both_inputs(self):
        outputs = []
        for b in [0,1]:
            words = array('Q',[0,b,99,0])
            free = replace(half_adder(words),driver='free')
            states = list(run_io(free,steps=128,interval=PERIOD/128))
            self.assertAlmostEqual(residual(states[0],states[-1]),PERIOD,places=6)
            outputs.append(words[2])
        self.assertEqual(outputs[0],outputs[1])

    def test_viewer_export(self):
        with TemporaryDirectory() as folder:
            text = export(Path(folder)/'periodic.html').read_text()
            self.assertIn('"driver":"overlap"',text)
            self.assertNotIn('increment_word',text)
            self.assertNotIn('spin_crossing',text)
