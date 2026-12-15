"""Visual tests of photon alignment. Only the initial preparations enter the SDK."""
from dataclasses import replace
from pathlib import Path

from n import EncounterTrial, Photon, export_encounters


def experiments():
    # Opposite flight and opposite hands give co-rotating arrows before entry.
    # Labels refer to the preparation, since unequal clocks can drift apart.
    left = Photon(position=(0,-3,0), x=1, y=0, z=1, hand=-1)
    right = replace(left, position=(0,3,0), t=-1, hand=1)
    crossed = replace(right,x=-1)
    opposite = replace(right,x=-1,z=-1)
    stronger = replace(left,energy=1.5)
    cases = [
        EncounterTrial('Head-on · aligned',left,right,driver='overlap',reach='rims'),
        EncounterTrial('Head-on · near opposed',left,replace(right,x=-1,z=-.2),
                       driver='overlap',reach='rims'),
        EncounterTrial('Head-on · crossed',left,crossed,driver='overlap',reach='rims'),
        EncounterTrial('Head-on · opposed',left,opposite,driver='overlap',reach='rims'),
        EncounterTrial('Aligned',left,right),
        EncounterTrial('Crossed',left,crossed),
        EncounterTrial('Opposed',left,opposite),
        EncounterTrial('Reverse spin',left,replace(right,hand=-1)),
        EncounterTrial('Offset approach',left,replace(right,position=(.6,3,0))),
        EncounterTrial('Outside reach',left,replace(right,position=(1.25,3,0))),
        EncounterTrial('Unequal · aligned',stronger,right),
        EncounterTrial('Unequal · crossed',stronger,crossed),
        EncounterTrial('Unequal · opposed',stronger,opposite),
        EncounterTrial('Rims touch',left,right,reach='rims'),
        EncounterTrial('Arrows only · crossed',left,crossed,driver='arrows'),
        EncounterTrial('Free flight',left,right,driver='free'),
    ]

    # Same energy as the high-energy example in collision.py. Move the
    # launch sites closer and magnify the encounter in both space and time.
    # This is an ideal opposing pair, not a reconstruction of a detector event.
    scale = 1e-18
    def collider(p):
        return replace(p,energy=scale,position=tuple(v*scale for v in p.position))
    for label, other in [('aligned',right), ('crossed',crossed), ('opposed',opposite)]:
        cases.append(EncounterTrial('Collider · '+label,collider(left),collider(other),unit=scale))
    return cases


if __name__ == '__main__':
    export_encounters(experiments(),html=Path(__file__).with_suffix('.html'),duration=6)
