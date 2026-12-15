"""Compute by direct overlap of spinning particles in one shared space.

The preparations below were found by searching geometries. The only variable
input is the sign of each incoming particle's local time. There are no data
transfers during flight. The output particle always has the same preparation.
"""
from array import array
from itertools import product
from math import cos, sin, tau
from pathlib import Path

from n import EncounterTrial, Photon, export_encounters, measure_encounters

# Eight seconds of playback per trial, independent of the physical duration.
DURATION = 8


def _rate(bit):
    if bit not in (0, 1):
        raise ValueError('Expected a bit')
    return 1 if bit else -1


def adder(a, b, carry):
    """Start four disjoint unit spheres. Sample only X3 at tick five."""
    sites = [(1.1,.5,0), (-1.1,.5,0), (0,-1.2,0)]
    bits = (a, b, carry)
    inputs = [Photon(position=p, x=-1, y=-1 if i==2 else 1, z=0, hand=1, t=_rate(bit))
              for i,(bit,p) in enumerate(zip(bits, sites))]
    detector = Photon(position=(0,0,-2.6), x=-1, y=1, z=0, hand=-1)
    return EncounterTrial(
        f'Full adder · {a} + {b} + {carry}', inputs[0], inputs[1],
        driver='overlap', reach='rims', unit=5/DURATION,
        others=(inputs[2],detector), labels=('X0','X1','X2','X3'),
        outputs=(('sum',3,'y',-1), ('carry',3,'x',-1)))


def vote(bits):
    """Thirty signed inputs around a fixed central particle. A tie reads zero."""
    if len(bits) != 30:
        raise ValueError('Expected 30 input bits')
    inputs = []
    for i,bit in enumerate(bits):
        angle = i*tau/30
        p = (0.375*cos(angle), 0.375*sin(angle), 0)
        inputs.append(Photon(position=p, x=1, y=-1, z=0, hand=1, t=_rate(bit)))
    detector = Photon(x=-1, y=0, z=1, hand=1)
    return EncounterTrial(
        f'Vote · {sum(bits)} of 30', inputs[0], inputs[1],
        driver='overlap', reach='rims', unit=0.11/DURATION,
        others=tuple(inputs[2:])+(detector,), labels=('',)*30+('X30',),
        outputs=(('majority',30,'y',-1),))


def run(registers, *, refinement=1):
    """Read input words at launch. Write the result at the end of the encounter."""
    if len(registers) == 4:
        trial = adder(*registers[:3])
    elif len(registers) == 31:
        trial = vote(registers[:30])
    else:
        raise ValueError('Expected 4 or 31 words')
    result, = measure_encounters([trial], duration=DURATION, refinement=refinement)
    # The detectors list the low bit first.
    registers[-1] = sum(result['outputs'][name] << k
                        for k,(name,*_) in enumerate(trial.outputs))
    return result


def export(html):
    cases = list(product(range(2),repeat=3))
    cases.remove((0,0,1))
    trials = [adder(0,0,1), *(adder(*bits) for bits in cases)]
    trials.extend(vote([1]*n + [0]*(30-n)) for n in (15,16))
    return export_encounters(trials,html=html,duration=DURATION)


if __name__ == '__main__':
    from arm_reference import arm_reference, supported

    export(Path(__file__).with_suffix('.html'))
    for bits in product(range(2),repeat=3):
        words = array('Q', [*bits, 0])
        result = run(words)
        print(bits, words[-1], result['outputs'])
        if words[-1] != sum(bits) or (supported() and words[-1] != arm_reference(bits)):
            raise RuntimeError(f'Output mismatch for {bits}')
