import json
import math
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from n import Frame, Hurwitz, Particle, Photon
from symbols import γ, σ, ω, add, library, line


class TrajectorySymbols(unittest.TestCase):
    def test_fixed_symbols(self):
        self.assertEqual(list(library), ['σ', 'γ', 'ω', '+'])
        with self.assertRaises(TypeError):
            library['σ'] = γ()
        a = 1 / math.sqrt(2)
        for name, start in [('σ', (1, 0, 0)), ('γ', (-a, 0, -a)), ('ω', (1, 0, 0))]:
            first, last = library[name].sample(until=math.tau, every=math.tau)
            self.assertEqual(first.site, (0, 0, 0))
            self.assertEqual(last.site, (0, math.tau, 0))
            for sample in (first, last):
                self.assertEqual((sample.E, sample.frame.t), (1, 1))
                self.assertLess(math.dist(sample.arrow, start), 1e-12)

    def test_plus_runs_the_closed_pair(self):
        self.assertIs(add, library['+'])
        for a in (0,1):
            for b in (0,1):
                self.assertEqual(library['+'](a,b),a+b)
        for invalid in (-1,2,1.5):
            with self.assertRaises(ValueError):
                add(0,invalid)

    def test_same_initial_state_has_one_trajectory(self):
        self.assertEqual(ω(), library['ω'])
        self.assertEqual(σ(), library['σ'])
        self.assertEqual(σ().q, Frame(1, 1, 0, 0))
        for E, site in [(1, (0,0,0)), (2.3, (1,-3,2))]:
            fixed, alias = σ(E=E, r=site), ω(E=E, r=site)
            self.assertEqual(fixed._preparation(), alias._preparation())
            times = dict(until=math.tau/E, every=math.tau/(256*E))
            samples = fixed.sample(**times)
            self.assertEqual(len(samples), 257)
            self.assertEqual(samples, alias.sample(**times))
            self.assertTrue(all(s.site == (site[0],site[1]+s.t,site[2]) for s in samples))

    def test_default_sigma_readings(self):
        for E in (1, 2):
            period = math.tau / E
            samples = σ(E=E).sample(until=period, every=period / 4)
            expected = [(1, 0), (0, 1), (-1, 0), (0, -1), (1, 0)]
            self.assertEqual(len(samples), len(expected))
            for s, (x, z) in zip(samples, expected):
                self.assertEqual(s.site, (0, s.t, 0))
                self.assertEqual(s.E, E)
                self.assertEqual(s.frame.t, 1)
                self.assertAlmostEqual(s.frame.x, x)
                self.assertEqual(s.frame.y, 0)
                self.assertAlmostEqual(s.frame.z, z)

    def test_signed_local_rate_drives_spin_and_travel_together(self):
        for make in (γ, σ, ω):
            v = make().q[1:]
            for rate in (-1,0,1):
                trace = make(Hurwitz(rate,*v), r=(3,-2,4), E=2).sample(until=1.25, every=.125)
                for i, s in enumerate(trace):
                    time = rate*i*.125
                    self.assertEqual(s.site, (3,-2+time,4))
                    c, z = math.cos(2*time), math.sin(2*time)
                    self.assertAlmostEqual(s.frame.x, v[0]*c-v[2]*z)
                    self.assertAlmostEqual(s.frame.z, v[2]*c+v[0]*z)

    def test_every_label_accepts_the_same_hurwitz_input(self):
        for q in (γ().q, σ().q, Hurwitz(-1,3,0,4), Hurwitz(.5,-.5,.5,1.5)):
            bodies = [make(q, (1,2,3), E=2.5) for make in (γ, σ, ω)]
            for body in bodies:
                self.assertIs(type(body), Particle)
                self.assertEqual(body._preparation(), dict(hurwitz=q, position=(1,2,3), energy=2.5))
            traces = [body.sample(until=3.5, every=.125) for body in bodies]
            self.assertEqual(traces[0][0].frame, q)
            self.assertEqual(traces[0], traces[1])
            self.assertEqual(traces[0], traces[2])
        with self.assertRaises(TypeError):
            γ(h=1)
        with self.assertRaises(ValueError):
            Hurwitz(-2.5, 3, 0, 4)

    def test_gamma_matches_the_sdk_photon(self):
        self.assertEqual(γ(), library['γ'])
        self.assertEqual(γ().q, Hurwitz(t=1, x=-1, y=0, z=-1))
        for q in [γ().q, Hurwitz(-1,0,1,-1), Hurwitz(1,1,-1,0)]:
            opts = dict(until=4, every=.125, start=-.25)
            readings = γ(q, r=(2,3,4), E=2).sample(**opts)
            photon = Photon(t=q.t,x=q.x,y=q.y,z=q.z,position=(2,3,4),energy=2)
            reference = photon.sample(**opts)
            self.assertEqual(len(readings), len(reference))
            for a,b in zip(readings,reference):
                self.assertEqual((a.site, a.t, a.E), (b.site, b.t, b.E))
                self.assertEqual(a.Q,b.Q)

    def test_line_from_a_travelling_spin(self):
        spin = σ(E=2, r=(2, 0, 1))
        samples = spin.sample(until=math.pi, every=math.pi / 4)
        self.assertTrue(all(s.site == (2, s.t, 1) for s in samples))
        for sample, expected in zip(samples, (0, 1, None, -1, 0)):
            if expected is None:
                self.assertIsNone(line(sample))
            else:
                self.assertAlmostEqual(line(sample), expected)

    def test_line_recovers_coordinates_on_both_sides_of_pole(self):
        sample = σ().sample(until=0)[0]
        for t in (-1e9, -2, -0.25, 0, 0.25, 2, 1e9):
            d = 1 + t*t
            tip = Frame(1, (1 - t*t) / d, 0, 2*t / d)
            self.assertTrue(math.isclose(line(sample._replace(frame=tip)), t))

    def test_default_photon_and_gamma_have_identical_exports(self):
        with TemporaryDirectory() as folder:
            page = Path(folder) / 'gamma.html'
            Photon().sample(until=0, html=page)
            original = page.read_bytes()
            γ().sample(until=0, html=page)
            self.assertEqual(original, page.read_bytes())

    def test_offline_titles(self):
        with TemporaryDirectory() as folder:
            for name, symbol in library.items():
                page = Path(folder) / 'example.html'
                if name == '+':
                    symbol.export(page)
                else:
                    symbol.sample(until=0, html=page)
                html = page.read_text()
                self.assertIn(f'<title>{name}</title>', html)
                data = json.loads(html.split('id="photon-run">')[1].split('</script>')[0])
                self.assertEqual(data['scene']['title'], name)
                self.assertEqual([item['label'] for item in data['library']], list(library))
                for item in data['library']:
                    self.assertEqual('run' in item, item['label'] != name)
                    run = item.get('run', data)
                    self.assertEqual(run['scene']['title'], item['label'])
                    self.assertEqual(run['start'], 0)
                    if item['label'] == '+':
                        from periodic import ENERGY, PERIOD
                        cases = run['experiments']
                        self.assertEqual([c['label'] for c in cases],
                                         ['0 + 1','0 + 0','1 + 0','1 + 1'])
                        for case in cases:
                            self.assertEqual(case['duration'],3*PERIOD)
                            self.assertEqual(case['driver'],'overlap')
                            self.assertEqual([p['energy'] for p in case['incoming']],[ENERGY,ENERGY])
                        continue
                    self.assertEqual(run['energy'], 1)
                    self.assertEqual(run['position'], [0,0,0])
                    self.assertNotIn('hand', run)
                    self.assertEqual(run['scene'], dict(kind='primeWave', id='hurwitz',
                        title=item['label'], hurwitz=list(library[item['label']].q)))
