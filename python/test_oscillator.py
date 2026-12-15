import json
from itertools import combinations
import math
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from n import CATALOGUE, Frame, Particle, Photon, overlap
from symbols import σ
from still import standing_wave


class OscillatorTest(unittest.TestCase):
    def test_single_hurwitz_seed_and_local_time(self):
        for rate in (-1,0,1):
            seed = Frame(rate, 0, 0, 1)
            spin = Particle(q=seed, E=2)
            times = dict(until=math.pi, every=math.pi/4)
            samples = spin.sample(**times)
            self.assertEqual(samples[0].frame, seed)
            for i, sample in enumerate(samples):
                self.assertEqual(sample.t, i*rate*math.pi/4)
                self.assertEqual(sample.frame.t, rate)
                self.assertEqual(sample.site, (0,sample.t,0))
                self.assertLess(math.dist(sample.frame[1:],
                    (-math.sin(sample.t*2), 0, math.cos(sample.t*2))), 1e-12)

    def test_no_motion_selector_or_extra_inputs(self):
        for q in ('wheel', 'still', ((1,0,0), (0,1,0)), (1,1,0,0,1), (1,0,0,.5)):
            with self.assertRaises(ValueError):
                Particle(q)
        with self.assertRaises(TypeError):
            Particle(σ().q,kind='wheel')
        with self.assertRaises(ValueError):
            σ().sample(every=0)

    def test_travel_and_counterpropagating_phases(self):
        times = dict(until=10*math.tau, every=math.tau/256)
        trace = σ(r=(2,-3,5)).sample(**times)
        plus = Photon(t=1, hand=-1, x=1, y=0, z=-1).sample(**times)
        minus = Photon(t=-1, hand=1, x=1, y=0, z=1).sample(**times)
        self.assertEqual(len(trace), 2561)
        self.assertEqual(len(plus), len(trace))
        self.assertEqual(len(minus), len(trace))
        self.assertNotEqual(plus[-1].site, minus[-1].site)
        self.assertGreater(math.dist(trace[0].arrow, trace[128].arrow), 1.99)
        for s,p,q in zip(trace,plus,minus):
            self.assertEqual(s.site, (2,-3+s.t,5))
            self.assertAlmostEqual(math.hypot(*s.arrow), 1)
            a,b = standing_wave(p,q)
            self.assertLess(math.dist(s.arrow,a), 1e-12)
            self.assertLess(math.dist(a,tuple(-v for v in b)), 1e-12)
        # Reversing the second hand preserves the starting phase only.
        wrong = Photon(t=-1, hand=-1, x=1, y=0, z=1).sample(until=math.pi/2)
        self.assertGreater(math.dist(standing_wave(plus[64],wrong[-1])[0], trace[64].arrow), 1)

    def test_fixed_site_photon_pairs(self):
        # Invert HurwitzFrame.pack for every photon row, in catalogue order.
        def unpack(q):
            sign,x,y,z = (v//2 for v in q)
            d = tuple(sign*(1-v*v) for v in (x,y,z))
            i,j,k = d
            difference = (y*k-z*j, z*i-x*k, x*j-y*i)
            a = tuple((v+w)//2 for v,w in zip((x,y,z),difference))
            b = tuple((v-w)//2 for v,w in zip((x,y,z),difference))
            return d,a,b

        rows = {i:unpack(CATALOGUE[i-1]) for i in range(49,73)}
        matches = {}
        for i,j in combinations(rows,2):
            d,a,b = rows[i]
            e,c,f = rows[j]
            first = tuple(x+y for x,y in zip(a,c))
            second = tuple(x+y for x,y in zip(b,f))
            if any(first) and first == tuple(-v for v in second):
                self.assertEqual(d,tuple(-v for v in e))
                matches[i,j] = first
        self.assertEqual(len(matches),12)
        self.assertEqual({pair:a for pair,a in matches.items() if a[1]==0}, {
            (57,63):(1,0,1), (59,62):(-1,0,1),
            (58,64):(-1,0,-1), (60,61):(1,0,-1),
        })

    def test_separate_contacts_recover_each_phase(self):
        # Match the structural rate of overlap. Each pair meets just once.
        for s in σ(E=math.pi/2).sample(until=4,every=.5):
            d = s.t+.5
            p = Photon(hand=-1, t=1, position=(0,-d,0), energy=math.pi/2)
            q = Photon(hand=1, t=-1, x=1,y=0,z=1, position=(0,d,0), energy=math.pi/2)
            hit = overlap(p,q)
            self.assertLess(math.dist(s.frame[1:], tuple(v/math.sqrt(2) for v in hit.first)), 1e-12)
            self.assertLess(math.dist(hit.first, tuple(-v for v in hit.second)), 1e-12)

    def test_readout_follows_spin(self):
        a, b = σ(E=2).sample(until=math.pi/8)
        self.assertEqual(a.Q, (2,2,0,0))
        self.assertEqual(a.angles, (0,0,90,90))
        self.assertEqual(b.E, 2)
        self.assertEqual(b.arrow, tuple(2*x for x in b.frame[1:]))
        for got, expected in zip(b.angles, (0,45,90,45)):
            self.assertAlmostEqual(got, expected)

    def test_sdk_exports_preparation(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'motion.html'
            body = σ(r=(2,-3,5), E=1.25)
            samples = body.sample(until=.5,every=.25,html=path)
            self.assertEqual(samples,body.sample(until=1,every=.125)[::2][:3])
            page = path.read_text()
            self.assertNotIn('<script src=', page)
            self.assertNotIn('href="/app.css"', page)
            data = json.loads(page.split('id="photon-run">')[1].split('</script>')[0])
            self.assertEqual(data['energy'], 1.25)
            self.assertEqual(data['scene']['hurwitz'], list(body.q))
            self.assertEqual(data['position'], [2,-3,5])
            self.assertNotIn('motion', data['scene'])
