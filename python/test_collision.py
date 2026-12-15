import json
import math
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from n import Photon, encounter, overlap, right_angle, export_event, head_on
import qed


class Collisions(unittest.TestCase):
    def setUp(self):
        self.a = Photon.from_degrees(position=(2,-3,1), E=4e-19)
        self.b = Photon.from_degrees(position=(2,5,1), E=1e-19, t=180, hand=1)

    def test_translation_and_meeting(self):
        a,b = self.a,self.b
        dt,site,*_ = encounter(a,b)
        self.assertEqual(dt,4)
        self.assertEqual(site,(2,1,1))
        for p in (a,b):
            start,end = p.sample(until=dt,every=dt)
            self.assertEqual(start.site,p.position)
            self.assertEqual(end.site,site)
        for bad in ((1,2), (1,2,math.inf)):
            self.assertRaises(ValueError,Photon,position=bad)
        for bad in (a,Photon(t=-1,position=(2,-4,1)),Photon(t=-1),Photon(t=0)):
            self.assertRaises(ValueError,encounter,a,bad)

    def test_fields_are_sensitive_to_prepared_phase(self):
        combined = overlap(self.a,self.b)
        for measured, expected in zip(combined.first+combined.second,(-1,0,-1,-1,0,-1)):
            self.assertAlmostEqual(measured,expected)
        other = Photon.from_degrees(position=self.b.position,x=45,z=135,t=180)
        self.assertNotEqual(combined,overlap(self.a,other))

    def test_hand_comparison_at_five(self):
        from collision import a, b
        from dataclasses import replace
        for h in (-1, 1):
            for k in (-1, 1):
                fields = overlap(replace(a, hand=h), replace(b, hand=k))
                self.assertAlmostEqual(fields.first[0], k-h)
                self.assertAlmostEqual(fields.second[2], h+k)
                for v in (*fields.first[1:], *fields.second[:2]):
                    self.assertAlmostEqual(v, 0)

    def check_conservation(self, event):
        scale = sum(r.energy for r in event.incoming)
        self.assertAlmostEqual(sum(r.energy for r in event.outgoing)/scale,1)
        for r in event.outgoing:
            self.assertAlmostEqual(math.hypot(*r.direction),1)
            self.assertIn(r.hand,(-1,1))
        for k in range(3):
            before,after = (sum(r.momentum[k] for r in rays) for rays in
                            (event.incoming,event.outgoing))
            self.assertAlmostEqual((before-after)/scale,0)

    def test_head_on_preparation(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/'head_on.html'
            head_on(self.a,self.b,html=path)
            data = json.loads(path.read_text().split('id="photon-run">')[1].split('</script>')[0])
            self.assertFalse(data['readouts'])
            trial, = data['experiments']
            self.assertEqual(trial['driver'],'overlap')
            self.assertEqual(trial['range'],'rims')
            self.assertNotIn('outgoing',trial)
            self.assertEqual(len(trial['incoming']),2)
            for bad in (self.a,Photon(t=-1),Photon(position=(2,-5,1),t=-1)):
                self.assertRaises(ValueError,head_on,self.a,bad,html=path)

    def test_field_comparison_export(self):
        from dataclasses import replace
        from euler_heisenberg import read_experiments
        from n import export_encounters
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            config = dict(label='Test', driver='euler-heisenberg', field_fraction=.05,
                          reach='rims',first=dict(position=[0,-3,0]),
                          second=dict(position=[0,3,0], t=-1, energy=1.5))
            source = folder/'pair.json'
            source.write_text(json.dumps(config))
            trials = read_experiments(folder)
            path = Path(tmp)/'fields.html'
            export_encounters(trials,html=path,duration=6,live=True)
            data = json.loads(path.read_text().split('id="photon-run">')[1].split('</script>')[0])
            self.assertFalse(data['readouts'])
            self.assertEqual([x['file'] for x in data['experiments']],list(trials))
            for item in data['experiments']:
                self.assertEqual(item['driver'],'euler-heisenberg')
                self.assertEqual(item['fieldFraction'],.05)
                self.assertNotIn('coupling',item)
                self.assertNotIn('outgoing',item)
            self.assertTrue((folder/'fields.html.live.js').is_file())
            first = trials[source.name]
            source.write_text(json.dumps(dict(config,label='Updated')))
            self.assertEqual(read_experiments(folder)[source.name].label,'Updated')
            source.unlink()
            self.assertEqual(read_experiments(folder),{})
            for invalid in (replace(first,field_fraction=1),
                            replace(first,field_fraction=None), replace(first,reach='centre')):
                self.assertRaises(ValueError,export_encounters,[invalid],html=path,duration=6)

    def test_existing_channel(self):
        event = right_angle(self.a,self.b)
        self.check_conservation(event)
        # sqrt(4*1)/2.5 = 0.8, (4-1)/(4+1) = 0.6
        for ray,sign in zip(event.outgoing,(1,-1)):
            self.assertAlmostEqual(ray.direction[0],sign*.8)
            self.assertAlmostEqual(ray.direction[1],.6)
        self.assertEqual([x for x,r in event.at(0)],[self.a.position,self.b.position])
        self.assertEqual([x for x,r in event.at(4)],[(2,1,1)]*2)

    def test_qed(self):
        self.assertAlmostEqual(qed.weights(0,True)[0],(1+math.pi**2/4)**2)
        for same in (True,False):
            self.assertAlmostEqual(sum(qed.weights(.8,same)),sum(qed.weights(-.8,same)))
        perpendicular = Photon.from_degrees(position=(-2,1,1), x=90,y=135,E=3e-19)
        for b in (self.b,perpendicular):
            for seed in range(100):
                self.check_conservation(qed.scatter(self.a,b,seed=seed))
        event = qed.scatter(self.a,self.b,seed=0)
        self.assertEqual(event,qed.scatter(self.a,self.b,seed=0))
        self.assertNotEqual(event.angle,qed.scatter(self.a,self.b,seed=1).angle)

    def test_export(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/'collision.html'
            for event in (right_angle(self.a,self.b),qed.scatter(self.a,self.b,seed=0)):
                export_event(event,path)
                data = json.loads(path.read_text().split('id="photon-run">')[1].split('</script>')[0])
                self.assertEqual(data['collision'],json.loads(json.dumps(event.snapshot())))
