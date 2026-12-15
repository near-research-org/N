from collections import Counter
from decimal import Decimal, localcontext
from itertools import product
import unittest

from n import photon
from product_probe import advance, first_return, mul, read, seed, squared, step


class ProductProbe(unittest.TestCase):
    def assertPairNear(self, actual, expected, tol="1e-23"):
        for p, q in zip(actual, expected):
            self.assertLess(max(abs(a-Decimal(b)) for a, b in zip(p, q)), Decimal(tol))

    def test_fractional_product_against_sdk(self):
        for hand, order in [(-1, "xy"), (1, "yx")]:
            for sample in photon(hand=hand, E=2.7).sample(until=5, every=.125):
                self.assertPairNear(advance(seed(1), sample.t, order),
                                    (sample.q1, sample.q2), "1e-14")

    def test_all_shifted_hurwitz_units(self):
        # Independent selection by applying the original update twice.
        candidates = [(Decimal(a)/2-1, Decimal(b)/2, Decimal(c)/2, Decimal(d)/2)
                      for a,b,c,d in product(range(-2,3), repeat=4)
                      if a != 2 and a*a+b*b+c*c+d*d == 4]
        self.assertEqual(len(candidates), 23)
        for order in ("xy", "yx"):
            periods = Counter()
            for pair in product(candidates, repeat=2):
                one = step(pair, order)
                two = step(one, order)
                if tuple(map(squared, two)) != tuple(map(squared, pair)):
                    with self.assertRaisesRegex(ValueError, "lengths"):
                        advance(pair, .5, order)
                    continue
                period = first_return(pair, order, limit=4)
                periods[period] += 1
                self.assertPairNear(advance(pair, 1, order), one)
                if period == 2:
                    with self.assertRaisesRegex(ValueError, "axis"):
                        advance(pair, .5, order)
                    continue
                half = advance(pair, .5, order)
                self.assertPairNear(advance(half, .5, order), one)
                self.assertPairNear(advance(half, -.5, order), pair)
                self.assertPairNear(advance(pair, period, order), pair)
            self.assertEqual(periods, {4:24, 3:48, 2:22})

    def test_composition_for_real_coefficients(self):
        for order in ("xy", "yx"):
            for k in ("0.0001", ".37", "1.29", "1.9999"):
                pair = seed(k)
                a = advance(pair, ".137", order)
                self.assertPairNear(advance(a, ".863", order), step(pair, order))
                self.assertPairNear(advance(a, "2.125", order), advance(pair, "2.262", order))
                self.assertPairNear(advance(a, "-.137", order), pair)
                self.assertPairNear(advance(pair, 2, order), step(step(pair, order), order))
            fixed = ((0,0,0,0), (2,1,0,0))
            self.assertEqual(advance(fixed, .43, order), fixed)

    def test_four_spins_as_two_whole_inputs(self):
        # N.Pairing.Ensemble.crossTerms, in undoubled coordinates.
        up, clock = (Decimal('-.5'),) + (Decimal('.5'),)*3, (0,0,1,0)
        a, b, c, d = (-1,0,0,0), mul(clock,up), mul(up,mul(clock,up)), clock
        def add(p, q):
            return tuple(x+y for x,y in zip(p,q))
        totals = add(a,c), add(b,d)
        self.assertEqual(add(mul(a,b),mul(c,d)), clock)
        self.assertEqual(mul(*totals), (0,0,-1,0))
        for matched in [(a,b),(c,d)]:
            with self.assertRaisesRegex(ValueError, "lengths"):
                advance(matched, .5)
        self.assertPairNear(advance(advance(totals, .5), .5), step(totals))

    def test_unit_pair_matches_sdk_even_when_optical_energy_changes(self):
        for hand, order in [(-1, "xy"), (1, "yx")]:
            for energy in [1, 2]:
                pair = seed(1)
                for sample in photon(hand=hand, E=energy).sample(until=8, every=1):
                    self.assertEqual(pair, (sample.q1, sample.q2))
                    pair = step(pair, order)

    def test_first_returns_and_measured_heading_angles(self):
        for k, period in [(0.5, 6), (1, 4), (1.5, 3)]:
            for order in ("xy", "yx"):
                self.assertEqual(first_return(seed(k), order), period)
                self.assertAlmostEqual(read(seed(k))[3], 360/period)

    def test_product_and_travel_without_renormalizing(self):
        with localcontext() as ctx:
            ctx.prec = 96
            for i in range(1, 40):
                k = Decimal(i)/20
                for order in ("xy", "yx"):
                    pair = seed(k)
                    for _ in range(120):
                        product, density, d, _ = read(pair)
                        errors = [squared(pair[0])-k, squared(pair[1])-k,
                                  mul(*pair)[0], density-k*k, d*d+(k-1)**2-1,
                                  product[0]/density+1-k, product[2]/density-d,
                                  product[1], product[3]]
                        self.assertLess(max(map(abs, errors)), Decimal("1e-48"))
                        pair = step(pair, order)

    def test_equal_lengths_and_initial_purity_alone_are_insufficient(self):
        # Hold both norms at one initially, change the common real part.
        a, b = Decimal('-0.4'), Decimal('0.34').sqrt()
        h = Decimal('0.5')
        pair = ((a, h, -b, -h), (a, h, b, -h))
        self.assertAlmostEqual(squared(pair[0]), 1)
        self.assertAlmostEqual(squared(pair[1]), 1)
        self.assertAlmostEqual(mul(*pair)[0], 0)
        self.assertAlmostEqual(squared(step(pair)[0]), Decimal('1.2'))
