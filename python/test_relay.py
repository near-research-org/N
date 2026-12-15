import unittest
from itertools import product
from unittest.mock import patch

import relay
from n import right_angle, scatter_rays, Ray


class Relay(unittest.TestCase):
    def test_reuse(self):
        with patch.object(relay, 'scatter_rays', wraps=scatter_rays) as collide:
            frames = relay.trial((1, 1, 1))
        self.assertEqual([i for i, (_, hits) in enumerate(frames) if hits], [5, 10])
        link, out = relay.readings(frames)
        self.assertEqual(link, right_angle(relay.a, relay.b).outgoing[0])
        self.assertIs(link, collide.call_args_list[1].args[0])
        self.assertEqual(out, Ray(1, (0, 0, 1), link.hand))

    def test_all_inputs(self):
        for bits in product(range(2), repeat=3):
            for mode in ('presence', 'hand'):
                for channel in ('straight', 'turn'):
                    with self.subTest(bits=bits, mode=mode, channel=channel):
                        frames = relay.trial(bits, mode, channel)
                        link, out = relay.readings(frames)
                        if channel == 'straight':
                            self.assertIsNone(link)
                            self.assertIsNone(out)
                        elif mode == 'presence':
                            self.assertEqual(link is not None, all(bits[:2]))
                            self.assertEqual(out is not None, all(bits))
                        else:
                            self.assertEqual((link.hand, out.hand), (2*bits[0]-1,)*2)
                        for tick, (rays, _) in enumerate(frames):
                            count = 3 if tick >= 5 else 2
                            self.assertEqual(len(rays), count if mode == 'hand' else sum(bits[:count]))
                            initial = [r for (_, _, r), bit in zip(relay.sources[:count], bits)
                                       if mode == 'hand' or bit]
                            def total(items):
                                return tuple(map(sum, zip(*[(r.energy, *r.momentum) for r in items])))
                            self.assertEqual(total(r for _, r in rays.values()), total(initial))

    def test_axis_restriction(self):
        with self.assertRaises(ValueError):
            scatter_rays(relay.A, relay.A)
        with self.assertRaises(ValueError):
            scatter_rays(Ray(1, (.6, .8, 0), 1), Ray(1, (-.6, -.8, 0), 1))
