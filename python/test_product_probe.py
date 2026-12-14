from decimal import Decimal, localcontext
import unittest

from n import photon
from product_probe import first_return, mul, read, seed, squared, step


class ProductProbe(unittest.TestCase):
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
