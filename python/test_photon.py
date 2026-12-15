import json
import math
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from n import Photon, photon, right_angle
from symbols import σ


class Playground(unittest.TestCase):
    def test_hidden_readouts_only_change_viewer_preference(self):
        a = photon(hand=1, E=1.5, position=(0,-1,0))
        b = photon(t=-1, position=(0,1,0))
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'view.html'

            def snapshot():
                return json.loads(path.read_text().split('id="photon-run">')[1].split('</script>')[0])

            for export in (a.sample, σ().sample, lambda **kw: right_angle(a,b,**kw)):
                ordinary = export(html=path)
                expected = snapshot()
                self.assertNotIn('readouts',expected)
                self.assertEqual(export(html=path,readouts=False),ordinary)
                self.assertEqual(snapshot(),dict(expected,readouts=False))
            with self.assertRaises(TypeError):
                a.sample(html=path,readouts="false")

    def test_degree_inputs_match_viewer(self):
        self.assertEqual(Photon.from_degrees(), photon())
        self.assertEqual(Photon.from_degrees(t=90).t, 0)
        self.assertEqual(Photon.from_degrees(t=180).t, -1)
        p = Photon.from_degrees(t=60, x=90, y=30, z=120)
        self.assertEqual(p.direction, (1, 0, 0))
        a, b = p.sample(until=1, every=1)
        for value, expected in zip(a.angles, (60, 90, 30, 120)):
            self.assertAlmostEqual(value, expected)
        self.assertAlmostEqual(b.site[0], .5)
        self.assertRaises(ValueError, Photon.from_degrees, x=22)
        self.assertRaises(ValueError, Photon.from_degrees, t=200)

    def test_angle_readout_and_full_turn_wrap(self):
        for start, expected in [(45, 105), (315, 15)]:
            p = Photon.pointer(start_degrees=start, rotation_degrees=60)
            last = p.sample(until=1)[-1]
            x, _, z = last.arrow
            self.assertAlmostEqual(math.degrees(math.atan2(z, x) % math.tau), expected)
            self.assertAlmostEqual(last.angles.t, 0)
            self.assertAlmostEqual(last.angles.x, expected)
            self.assertAlmostEqual(last.angles.y, 90)
            self.assertAlmostEqual(last.angles.z, abs(90 - expected))

    def test_travel_direction(self):
        for hand in (-1, 1):
            p = photon(x=0, y=-1, z=-1, hand=hand, E=math.pi/2)
            with TemporaryDirectory() as folder:
                path = Path(folder) / "ray.html"
                a, b = p.sample(until=1, every=1, html=path)
                data = json.loads(path.read_text().split('id="photon-run">')[1].split('</script>')[0])
            self.assertNotIn("direction", data)
            if hand == -1:
                self.assertEqual(data['scene']['hurwitz'], [1, 0, -1, -1])
            else:
                self.assertEqual(data['vector'], [0, -1, -1])
            self.assertEqual(a.site, (0, 0, 0))
            self.assertEqual(b.site, (1, 0, 0))
            self.assertAlmostEqual(b.arrow[2], -hand * math.pi/(2*math.sqrt(2)))
            self.assertAlmostEqual(b.frame.z, -hand)
            self.assertEqual(b.frame.t, 1)
            self.assertEqual(tuple(v-u for u,v in zip(b.q1,b.q2)), (0,1,0,0))

    def test_packed_axes_and_reverse(self):
        for i in range(3):
            seed = [-1, -1, -1]
            seed[i] = 0
            p = photon(x=seed[0], y=seed[1], z=seed[2], t=-.5, E=math.pi/2)
            for s in p.sample(until=2, every=.25):
                self.assertEqual(s.site, tuple(s.t if j == i else 0 for j in range(3)))
                for tip, v in zip(s.arrow, s.frame[1:]):
                    self.assertAlmostEqual(tip, v * p.E/math.sqrt(2))
                self.assertEqual(s.arrow[i], 0)
                self.assertAlmostEqual(math.hypot(*s.arrow),p.E)
        for a,b,c in [(0,0,0),(1,0,0),(1,1,1),(math.nan,0,1)]:
            self.assertRaises(ValueError, photon, x=a, y=b, z=c)

    def test_optical_readout(self):
        for hand in (-1, 1):
            for rate in (-.5, 0, 1):
                p = photon(t=rate, x=3, y=4, z=0, E=2, hand=hand)
                sample = p.sample(until=.25, every=.25)[-1]
                # At E=2, a quarter unit of playback gives half a radian at full rate.
                angle = hand * rate / 2
                self.assertEqual(sample.Q.t, 2 * rate)
                self.assertAlmostEqual(sample.Q.x, 1.2 * math.cos(angle) - 1.6 * math.sin(angle))
                self.assertAlmostEqual(sample.Q.y, 1.6 * math.cos(angle) + 1.2 * math.sin(angle))
                self.assertEqual(sample.Q.z, 0)
                self.assertAlmostEqual(math.hypot(*sample.Q[1:]), 2)

    def test_local_reversal(self):
        back = photon(t=-.5).sample(start=.5, until=2, every=.5)
        self.assertEqual([s.t for s in back], [.5,.25,0,-.25,-.5])
        forward = photon(t=.5).sample(start=-.5, until=2, every=.5)
        for a, b in zip(back, reversed(forward)):
            self.assertEqual(a.frame.t, -.5)
            self.assertEqual(a.site, b.site)
            self.assertEqual(a.frame[1:], b.frame[1:])
        self.assertEqual(photon(t=0).sample(start=.25)[-1].t, .25)
        self.assertRaises(ValueError, photon, t=2)

    def test_export_uses_the_same_preparation(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "photon.html"
            samples = photon(hand=1, energy=2.5).sample(until=1.1, every=0.5, html=path)
            page = path.read_text()
        self.assertEqual([s.t for s in samples], [0, 0.5, 1, 1.1])
        self.assertAlmostEqual(samples[1].x2[3], -math.sqrt(2))
        self.assertEqual(samples[-1].site, (0, 1.1, 0))
        self.assertTrue(all(s.energy == 2.5 for s in samples))
        self.assertNotIn('<script src=', page)
        self.assertNotIn('src="/app.js"', page)
        self.assertIn('<style>@font-face', page)
        run = json.loads(page.split('id="photon-run">')[1].split('</script>')[0])
        self.assertEqual((run['hand'], run['energy'], run['until']), (1, 2.5, 1.1))
        frame = run['scene']['oppositeFrames'][1]
        self.assertEqual(frame['handedness'], samples[2].h)
        self.assertEqual(frame['edge'], [list(samples[2].x2), list(samples[2].y2)])

    def test_custom_direction_and_energy(self):
        p = photon(x=1, y=2, z=0, E=math.tau/4)
        with TemporaryDirectory() as folder:
            path = Path(folder) / "tilted.html"
            a, b = p.sample(until=1, every=1, html=path)
            run = json.loads(path.read_text().split('id="photon-run">')[1].split('</script>')[0])
        self.assertEqual(run['scene']['hurwitz'], [1, 1, 2, 0])
        self.assertEqual(a.frame, (1, 1, 2, 0))
        self.assertEqual(b.site, (0, 0, 1))
        self.assertAlmostEqual(b.frame.x, 2)
        self.assertAlmostEqual(b.frame.y, -1)
        self.assertEqual(b.frame.z, 0)
        for sample in (a, b):
            self.assertAlmostEqual(math.hypot(*sample.arrow), p.E)
            for tip, coord in zip(sample.arrow, sample.frame[1:]):
                self.assertAlmostEqual(tip, sample.E * coord / math.sqrt(5))
        self.assertRaises(ValueError, photon, x=0, y=0, z=0)
        self.assertRaises(ValueError, photon, energy=1, E=2)

    def test_sampling(self):
        p = photon()
        late = p.sample(until=1000000.5, every=1000000.5)[-1]
        self.assertAlmostEqual(late.q1.x, math.sqrt(.5))
        self.assertEqual(late.q2.y - late.q1.y, 1)
        self.assertEqual(late.site, (0, 1000000.5, 0))
        self.assertAlmostEqual(late.frame.z, -math.sqrt(2))
        self.assertAlmostEqual(late.frame.x, 0)
        self.assertEqual(p.sample(until=0)[0].frame, (1,-1,0,-1))
        fine = p.sample(until=1, every=0.1)
        self.assertEqual(fine[::5], p.sample(until=1, every=0.5))
        self.assertEqual(p.sample(until=0), fine[:1])
        self.assertAlmostEqual(fine[5].x2[1], math.sqrt(2))
        self.assertRaises(ValueError, p.sample, every=0)
        self.assertRaises(ValueError, photon, hand=0)
