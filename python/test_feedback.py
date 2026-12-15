import math
import unittest

from feedback import flipper


class FeedbackTest(unittest.TestCase):
    def test_round_trip(self):
        ram = bytearray([1, 43])
        start, out, turn, back, end = flipper(ram, until=2, every=0.5)
        self.assertEqual(start.motion, end.motion)
        self.assertEqual([start.bit, out.bit, turn.bit, back.bit, end.bit], [1, 1, 0, 0, 1])
        self.assertEqual(out.motion.site, back.motion.site)
        self.assertEqual(out.motion.arrow, back.motion.arrow)
        self.assertAlmostEqual(out.motion.frame.x, -math.sqrt(2))
        self.assertAlmostEqual(out.motion.frame.z, 0)
        self.assertEqual(out.motion.frame.t, -back.motion.frame.t)
        self.assertAlmostEqual(turn.motion.frame.z, 1)
        self.assertEqual(turn.motion.site, (0, -1, 0))
        self.assertEqual(ram, bytearray([1, 43]))

    def test_block_write_keeps_free_motion(self):
        class Locked(bytearray):
            def __setitem__(self, index, value):
                pass

        live = flipper(bytearray([1]), until=2, every=1)
        held = flipper(Locked([1]), until=2, every=1)
        self.assertEqual(live[1].motion.arrow, held[1].motion.arrow)
        self.assertEqual(live[1].motion.site, held[1].motion.site)
        self.assertEqual([s.bit for s in held], [1, 1, 1])
        self.assertEqual(held[-1].motion.site, (0, -2, 0))
        self.assertAlmostEqual(held[-1].motion.frame.x, 1)
        self.assertAlmostEqual(held[-1].motion.frame.z, 1)

    def test_crossings_between_observations(self):
        writes = []

        class Logged(bytearray):
            def __setitem__(self, index, value):
                writes.append(value)
                super().__setitem__(index, value)

        ram = Logged([1])
        start, end = flipper(ram, E=math.pi, until=1.75, every=5)
        self.assertEqual(writes, [0, 1, 0])
        self.assertEqual(ram[0], end.bit)
        self.assertEqual(end.motion.t, -0.25)
        self.assertEqual(start.bit, 1)

    def test_slow_spin_waits_for_direction(self):
        ram = bytearray([0])
        a, b, c = flipper(ram, E=math.pi/4, until=2, every=1)
        self.assertEqual([a.bit, b.bit, c.bit], [0, 0, 1])
        self.assertEqual(ram[0], 1)
        self.assertAlmostEqual(c.motion.frame.z, -1)

    def test_invalid_inputs(self):
        for ram in [bytearray(), bytearray([2]), bytes([1])]:
            with self.assertRaises(ValueError):
                flipper(ram)
        for config in [dict(E=0), dict(until=-1), dict(every=0), dict(every=math.nan)]:
            with self.assertRaises(ValueError):
                flipper(bytearray([1]), **config)
