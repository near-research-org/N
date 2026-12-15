import math
import unittest
from array import array
from dataclasses import replace
from itertools import product

from arm_reference import arm_reference, supported
from n import measure_encounters
from spin import DURATION, adder, run, vote


class ContactComputationTest(unittest.TestCase):
    def test_adder_and_no_interaction_control(self):
        inputs = list(product(range(2), repeat=3))
        cases = [adder(*bits) for bits in inputs]
        # Only signed time changes. The detector and all launch sites stay fixed.
        for trial in cases:
            particles = (trial.first,trial.second,*trial.others)
            self.assertEqual(particles[-1], cases[0].others[-1])
            for i,p in enumerate(particles):
                for q in particles[i+1:]:
                    self.assertGreater(math.dist(p.position,q.position), p.E + q.E)
        coarse = measure_encounters(cases, duration=DURATION)
        fine = measure_encounters(cases, duration=DURATION, refinement=2)
        for bits,result,ref in zip(inputs,coarse,fine):
            out = result['outputs']
            value = 2*out['carry'] + out['sum']
            self.assertEqual(value,sum(bits))
            self.assertEqual(out, ref['outputs'])
            if supported():
                self.assertEqual(value,arm_reference(bits))
            self.assertGreater(min(map(abs,result['rays'][3]['arrow'][:2])),.2)
            self.assertAlmostEqual(sum(r['energy'] for r in result['rays']),4,places=6)
            for r,s in zip(result['rays'],ref['rays']):
                for key in ('arrow','site','direction'):
                    self.assertLess(math.dist(r[key],s[key]),1e-6)
        free = measure_encounters([replace(c,driver='free') for c in cases],duration=DURATION)
        self.assertEqual(len({tuple(s['rays'][3]['arrow']) for s in free}),1)

    def test_words_change_only_at_output(self):
        words = array('Q',[1,1,0,42])
        run(words)
        self.assertEqual(list(words),[1,1,0,2])

    def test_vote_threshold(self):
        for count in [15,16]:
            bits = [1]*count + [0]*(30-count)
            words = array('Q',[*bits,42])
            run(words,refinement=.04)
            self.assertEqual(words[-1],int(count>15))
            if supported():
                self.assertEqual(words[-1],arm_reference(bits))

    def test_inputs(self):
        with self.assertRaises(ValueError):
            adder(1,2,1)
        with self.assertRaises(ValueError):
            vote([1]*29)
