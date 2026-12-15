import math
import unittest

from n import Photon
from naturals import naturals


class PhotonTurns(unittest.TestCase):
    def test_first_return(self):
        self.assertEqual(list(naturals(Photon(), math.pi)), [0])
        self.assertEqual(list(naturals(Photon(), math.tau)), [0, 1])

    def test_returns_between_samples(self):
        for hand in (-1, 1):
            photon = Photon(hand=hand, x=0, y=1, z=-1)
            self.assertEqual(list(naturals(photon, 20)), [0, 1, 2, 3])

    def test_paused_and_fast(self):
        self.assertEqual(list(naturals(Photon(t=0), 20)), [0])
        photon = Photon(energy=10 * math.tau)
        self.assertEqual(list(naturals(photon, 0.21)), [0, 1, 2])


class InterpretedTurns(unittest.TestCase):
    def test_python_decides_when_to_stop(self):
        from contextlib import closing
        from naturals import turns
        from symbols import γ
        actions = []
        with closing(turns(γ())) as events:
            for event in events:
                actions.append(event.t)
                if len(actions) == 4:
                    break
        for i,t in enumerate(actions, start=1):
            self.assertLessEqual(i*math.tau,t)
            self.assertLess(t,i*math.tau+1)

    def test_split_run_retains_fractional_turn(self):
        from itertools import chain
        from naturals import crossings
        from symbols import γ
        split = 2.75*math.tau
        first = γ().sample(until=split, every=.31)
        second = γ().sample(start=split, until=3.25*math.tau, every=.27)
        self.assertEqual(len(list(crossings(first))), 2)
        self.assertEqual(len(list(crossings(second))), 3)
        self.assertEqual(len(list(crossings(chain(first,second)))), 6)

    def test_repeated_observations_and_unrelated_time_cannot_trigger(self):
        from types import SimpleNamespace
        from naturals import crossings
        arrows = [(1,0,0),(1,0,1),(0,0,1),(-1,0,1),(-1,0,0),
                  (-1,0,-1),(0,0,-1),(1,0,-1),(1,0,0)]
        path = [SimpleNamespace(arrow=a) for a in arrows for _ in range(3)]
        self.assertEqual(list(crossings(path)), [path[-3]])

    def test_observed_counts_match_exact_free_pair_witness(self):
        from returns import prove_return
        from symbols import γ
        pair = (γ(E=2), γ(E=3,r=(1,0,0)))
        proof = prove_return(*pair)
        actual = tuple(max(naturals(p,proof.duration_over_tau*math.tau)) for p in pair)
        self.assertEqual(actual, proof.turns)

    def test_frozen_and_reverse(self):
        from n import Hurwitz
        from symbols import γ
        self.assertEqual(list(naturals(γ(Hurwitz(0,-1,0,-1)))),[0])
        self.assertEqual(list(naturals(γ(Hurwitz(1,0,1,0)))),[0])
        self.assertEqual(list(naturals(γ(Hurwitz(-1,-1,0,-1)),20)),[0,1,2,3])
