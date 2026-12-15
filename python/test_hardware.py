import math
import unittest

from n import EncounterTrial, Hurwitz, Photon, bind, run_io
from symbols import γ, σ, ω


class HardwareTest(unittest.TestCase):
    def test_tilted_direction_follows_site_tangent_in_both_senses(self):
        dt = 1e-5
        for rate in (1,-1):
            body = γ(Hurwitz(rate,1,1,1), E=2)
            port = bind(body).read([math.pi/4-rate*dt],start=float)
            (a,),(b,),(c,) = run_io(port,steps=2,interval=dt)
            tangent = [(x-y)/(2*dt) for x,y in zip(c.site,a.site)]
            self.assertLess(math.dist(b.direction,tangent),1e-9)

    def test_labels_on_existing_particles(self):
        for body in [γ(),σ(),ω(),Photon(),Photon(hand=1)]:
            memory,seen = [1,None], []
            port = (bind(body).read(memory)
                    .write(memory,1,lambda s:s.arrow)
                    .execute(seen.append,when=lambda s:s.index==2))
            rows = list(run_io(port,steps=2,interval=.125))
            self.assertEqual(memory[1],rows[-1][0].arrow)
            self.assertEqual(seen,[rows[-1][0]])
            reference = body.sample(until=.25, every=.125)
            for (s,),r in zip(rows,reference):
                self.assertLess(math.dist(s.site,r.site),1e-12)
                self.assertLess(math.dist(s.arrow,[x/body.E for x in r.arrow]),1e-12)

    def test_phase_read_does_not_translate_the_launch(self):
        for body in [γ(r=(2,4,6)),Photon(position=(2,4,6))]:
            port = bind(body).read([.7],start=float)
            (s,), = list(run_io(port,steps=0,interval=1))
            self.assertEqual(s.site,(2,4,6))
            self.assertLess(math.dist(s.arrow,body.sample(start=.7,until=0)[0].arrow),1e-12)

    def test_write_then_live_read_changes_only_next_rate(self):
        memory = bytearray([1])
        turn = lambda s: s.index==1 and s.arrow[2]<0
        body = (bind(γ()).write(memory,0,lambda s:0,when=turn)
                .read(memory,rate=lambda bit:1 if bit else -1,when=turn))
        (a,),(b,),(c,) = run_io(body,steps=2,interval=.25)
        self.assertEqual(memory[0],0)
        self.assertEqual((a.t,b.t,c.t),(1,1,-1))
        self.assertEqual(b.site,(0,.25,0))
        self.assertEqual(a.site,c.site)
        self.assertEqual(a.arrow,c.arrow)

    def test_live_contact_reads_preserve_sites(self):
        seen = []
        body = bind(γ()).read([-1],when=lambda s:s.index==1).execute(seen.append)
        trial = EncounterTrial('Live',body,Photon(position=(0,10,0)),driver='overlap',reach='rims')
        states = list(run_io(trial,steps=2,interval=.25))
        self.assertEqual(seen,[s[0] for s in states])
        self.assertLess(math.dist(seen[-1].site,seen[0].site),1e-12)
        self.assertLess(math.dist(seen[-1].arrow,seen[0].arrow),1e-10)
        self.assertEqual(seen[-1].direction,(0,-1,0))
        self.assertAlmostEqual(states[-1][1].site[1],10.5)

    def test_errors_propagate_without_later_effects(self):
        visited = []
        def stop(s):
            visited.append(s.index)
            if s.index == 1:
                raise ValueError('test stop')
        with self.assertRaisesRegex(ValueError,'test stop'):
            list(run_io(bind(γ()).execute(stop),steps=100,interval=.25))
        self.assertEqual(visited,[0,1])
