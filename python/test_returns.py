import math
import unittest
from dataclasses import replace
from fractions import Fraction
from unittest.mock import patch

from n import Hurwitz, Particle, Photon
from returns import prove_return
from symbols import γ, σ, ω


class FreeReturns(unittest.TestCase):
    def test_one_turn_is_a_translation(self):
        with patch.object(Particle, 'sample', side_effect=AssertionError('No numerical sampling')):
            proof = prove_return(γ())
            self.assertEqual(proof.duration_over_tau, 1)
            self.assertEqual(proof.turns, (1,))
            self.assertEqual(proof.shift_over_tau, (0,1,0))
            self.assertTrue(proof.verifies(γ(r=(5,-200,9))))
            self.assertFalse(replace(proof, shift_over_tau=(0,0,0)).verifies(γ()))
            self.assertFalse(replace(proof, turns=(2,)).verifies(γ()))

    def test_two_frequencies_one_shift(self):
        pair = (γ(E=2), γ(E=3,r=(1,0,0)))
        proof = prove_return(*pair)
        self.assertTrue(proof.verifies(*pair))
        self.assertEqual(proof.turns, (2,3))
        self.assertEqual(proof.duration_over_tau, 1)
        self.assertEqual(proof.shift_over_tau, (0,1,0))
        self.assertFalse(proof.verifies(pair[0], γ(E=4)))
        self.assertIsNone(prove_return(pair[0], γ(Hurwitz(-1,-1,0,-1), E=3)))
        self.assertIsNone(prove_return(γ(), γ(Hurwitz(1,0,1,1))))

    def test_fractional_period_and_reversed_rate(self):
        proof = prove_return(σ(E=4), ω(E=6))
        self.assertEqual(proof.duration_over_tau, Fraction(1,2))
        self.assertEqual(proof.shift_over_tau, (0,Fraction(1,2),0))
        self.assertEqual(proof.turns, (2,3))
        backward = prove_return(γ(Hurwitz(-1, 0, 1, 1), E=3))
        self.assertEqual(backward.turns, (-1,))
        self.assertEqual(backward.shift_over_tau, (Fraction(-1,3),0,0))

    def test_no_motion_is_not_a_completed_turn(self):
        for q in [(0,1,0,0),(1,0,4,0),(1,0,0,0)]:
            proof = prove_return(Particle(q))
            self.assertEqual(proof.turns, (0,))
            self.assertEqual(proof.shift_over_tau, (0,0,0))
            self.assertTrue(proof.verifies(Particle(q)))

    def test_law_matches_independent_sdk_samples_from_other_phases(self):
        for body in (γ(), σ(E=2), γ(Hurwitz(1,1,2,0)), γ(Hurwitz(-1,0,1,1)),
                     ω(Hurwitz(.5,1.5,.5,-.5), E=1.5), Photon(t=-.5,hand=1)):
            proof = prove_return(body)
            self.assertTrue(proof.verifies(body))
            period = math.tau*float(proof.duration_over_tau)
            for start in (-1.13,.22,4.52):
                p = replace(body, position=(1.5,-2,5))
                a,b = p.sample(start=start, until=period, every=period)
                self.assertLess(math.dist(a.arrow,b.arrow), 1e-12)
                for x,y,d in zip(a.site,b.site,proof.shift_over_tau):
                    self.assertAlmostEqual(y-x, math.tau*float(d))
