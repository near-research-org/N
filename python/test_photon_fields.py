"""Independent checks of the photon SDK and the exact contact results."""
from collections import Counter
from dataclasses import replace
from itertools import product
import math
import unittest

from collision import a, b
from n import contact, photon
from photon_fields import Contact, Edge, Fields
from product_probe import advance, mul


class PhotonFields(unittest.TestCase):
    def near(self, x, y, tol=1e-12):
        self.assertLess(math.dist(x,y), tol)

    def test_signed_field_momentum_and_phase(self):
        for direction, hand in product((-1,1), repeat=2):
            p = photon(t=direction, E=2.5, x=3, y=4, z=0, hand=hand, position=(1,2,3))
            start, later = p.sample(until=.37, every=.37)
            for s in (start,later):
                mode = s.mode
                self.assertEqual(mode.fields.first, s.Q[1:])
                self.assertAlmostEqual(mode.energy, p.E)
                self.assertAlmostEqual(mode.fields.density, p.E**2)
                self.near(mode.momentum, (0,0,direction*p.E))
                quaternion = mul((0,*mode.fields.first), (0,*mode.fields.second))
                self.near(quaternion, (0,0,0,direction*p.E**2))
            # Travelling phase is fixed on the ray. The rotating arrow
            # at playback time gives the mode at the preparation site.
            self.near(p.wave_at(.37, later.site).fields.first, start.arrow)
            self.near(p.wave_at(.37, start.site).fields.first, later.arrow)
            self.assertGreater(math.dist(later.arrow, start.arrow), 1)
        with self.assertRaises(ValueError):
            photon(t=.5).wave_at(0,(0,0,0))
        with self.assertRaises(ValueError):
            _ = photon(t=0).sample(until=0)[0].mode

    def test_continuous_derivatives_from_independent_samples(self):
        p = photon(y=2.2,z=-1,x=0, E=.78, t=-1, hand=-1)
        site, t, step = (.7,.9,.1), 1.25, 1e-5
        mode = p.wave_at(t,site)
        for axis in range(4):
            d = tuple(int(j == axis) for j in range(3))
            expected = mode.time_derivative if axis == 3 else mode.spatial_derivative(d)
            def offset(delta):
                shifted = tuple(x+v*delta for x,v in zip(site,d))
                return p.wave_at(t + (delta if axis == 3 else 0), shifted).fields
            for u,v,w in zip(offset(step),offset(-step),expected):
                self.near(tuple((x-y)/(2*step) for x,y in zip(u,v)), w, 1e-9)

    def test_all_opposite_sdk_frames(self):
        # Independent 24 directed edges from the vertices of the sign cube.
        corners = [(-.5,*v) for v in product((-.5,.5),repeat=3)]
        edges = {(x,y) for x,y in product(corners,repeat=2) if math.dist(x,y) == 1}
        self.assertEqual(len(edges),24)
        samples = []
        for axis, sign in product(range(3),(-1,1)):
            vec = [-1,-1,-1]
            vec[axis] = 0
            p = photon(t=sign,x=vec[0],y=vec[1],z=vec[2])
            samples.extend(Edge.from_sample(s) for s in p.sample(until=3,every=1))
        self.assertEqual(set(samples),edges)
        counts = Counter()
        for u,v in product(samples,repeat=2):
            if any(x+y for x,y in zip(u.direction, v.direction)):
                continue
            hit = Contact(0,(0,0,0),(u,v),(1,1))
            offered = hit.pairings()
            self.assertIn((u,v), offered)
            counts[len(offered)] += 1
            # Determine all admissible pairs independently by intersecting
            # the field-sum constraint with the full table, no regrouping.
            known = {frozenset((x,y)) for x,y in product(samples, repeat=2)
                     if all(i+j == 0 for i,j in zip(x.direction,y.direction))
                     and x.fields.combined(y.fields) == hit.fields}
            self.assertEqual(known, {frozenset(pair) for pair in offered})
            for x,y in offered:
                self.assertEqual(Counter((*x,*y)), Counter((*u,*v)))
                if (u,v) != (x,y):
                    self.assertEqual(sum(i*j for i,j in zip(x.direction,u.direction)),0)
            self.assertEqual(len(hit._replace(energies=(1,1.0000000000000002)).pairings()),1)
        self.assertEqual(counts,{1:48,2:48})

    def test_time_alone_cannot_choose_the_axis(self):
        hit = contact(a,b)
        self.assertEqual(hit.fields,Fields((0,0,0),(0,0,-2)))
        pairs = hit.pairings()
        self.assertEqual(len(pairs),2)
        for t in ('.137','.5','1','3.75'):
            def joint(pair, orders):
                p,q = [Edge(*advance(edge,t,order)) for edge,order in zip(pair,orders)]
                return p.fields.combined(q.fields)
            for order in ('xy','yx'):
                first,second = [joint(pair,(order,order)) for pair in pairs]
                for x,y in zip(first,second):
                    self.near(x,y)
            # With opposite senses, the very next product separates them.
            if t == '1':
                self.assertNotEqual(*[joint(pair,('xy','yx')) for pair in pairs])
        initial = [p.wave_at(hit.meeting,hit.site) for p in (a,b)]
        same_time = [case for case in hit.compare(*initial) if case.time_error < 1e-12]
        self.assertEqual(len(same_time),2)
        self.assertEqual({tuple(abs(x) for x in c.modes[0].direction) for c in same_time},
                         {(1,0,0),(0,1,0)})
        for case in same_time:
            err = 0 if case.modes[0].direction[1] else math.sqrt(8)
            self.assertAlmostEqual(case.space_error, err)

    def test_contact_off_lattice_and_unequal_energy(self):
        # Change both bearings and the time to an off-lattice event.
        left = replace(a, position=(0,-.713,0), x=.3, z=-.4)
        right = replace(b, position=(0,.713,0), x=.4, z=.3)
        hit = contact(left,right)
        self.assertEqual(hit.meeting,.713)
        for edge in hit.edges:
            self.assertTrue(any(abs(t) != .5 for t in edge.x))
        self.assertIn(hit.edges, hit.pairings())
        self.assertEqual(len(contact(a, replace(b,energy=.75)).pairings()),1)
        self.assertEqual(len(contact(a, replace(b,x=.2)).pairings()),1)
        # With opposite hands the structural option may fail the optical
        # comparison even though it survives the normalized field test.
        changed = replace(b,hand=1)
        hit = contact(a,changed)
        self.assertEqual(len(hit.pairings()),2)
        modes = [p.wave_at(hit.meeting,hit.site) for p in (a,changed)]
        comparisons = list(hit.compare(*modes))
        self.assertEqual(len(comparisons),4)
        self.assertEqual(sum(c.space_error < 1e-12 for c in comparisons),1)

    def test_continuous_inverse_leaves_a_circle(self):
        # These are field decompositions. Only some reuse the four endpoints.
        f = Fields((0,0,0),(0,0,-2))
        for d in [(1,0,0),(.6,.8,0),(-.8,.6,0),(0,-1,0)]:
            left,right = f.split(d)
            self.assertAlmostEqual(left.density,1)
            self.assertAlmostEqual(right.density,1)
            self.near(left.flux,d)
            self.near(right.flux,tuple(-x for x in d))
            for x,y in zip(left.combined(right),f):
                self.near(x,y)
        for d in [(0,0,1),(1,1,0),(0,0,0)]:
            with self.assertRaises(ValueError):
                f.split(d)


if __name__ == '__main__':
    unittest.main()
