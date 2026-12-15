"""A reusable two-spin half adder. See periodic.md for the return argument."""

from array import array
from fractions import Fraction
from itertools import product
from math import dist, sqrt, tau
from pathlib import Path

from arm_reference import increment_word
from n import EncounterTrial, Photon, bind, run_io, symbol_library


# Opposite signs of the common displacement factor bracket a closed orbit.
BRACKET = (Fraction('2.76003905514315'), Fraction('2.76003905514316'))
ENERGY = 2.7600390551431553
PERIOD = tau/ENERGY


def mean_bounds(energy):
    """Exact alternating-series bounds on J0(2E) for 0 < E < 3."""
    e = Fraction(energy)
    if not 0 < e < 3:
        raise ValueError('Expected a positive energy below 3')
    term = total = Fraction(1)
    for k in range(1,20):
        term *= -e*e/(k*k)
        total += term
    return total, total-term*e*e/400


def check_bracket():
    low,high = BRACKET
    # Enclose π and √2 loosely. These rational inequalities establish
    # continuous contact and separate the detector signs in periodic.md.
    pi_lo,pi_hi = Fraction(314,100), Fraction(22,7)
    root_lo,root_hi = Fraction(1414,1000), Fraction(1415,1000)
    return (mean_bounds(low)[1] < 0 < mean_bounds(high)[0]
            and low < Fraction(ENERGY) < high
            and 3+2*pi_hi/low < 2*low
            and pi_hi < root_lo*low and root_hi*high < 4*pi_lo/3
            and pi_hi/2 < (2-root_hi)*low
            and (2-root_lo)*high < pi_lo/2 + Fraction(1,8))


def _dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def spin_crossing():
    """Once per cycle, when the transported spin passes one eighth of a turn."""
    first = previous = None

    def crossing(sample):
        nonlocal first,previous
        if sample.index == 0:
            first,previous = sample,1
            return False
        a,u = sample.arrow,sample.direction
        aligned = 1+_dot(u,first.direction)
        if aligned < 1e-8:
            # Transport at an antipodal heading has no unique shortest arc.
            # The chosen crossing is away from this singularity for all inputs.
            return False
        cosine = _dot(a,first.arrow)-_dot(u,first.arrow)*_dot(a,first.direction)/aligned
        hit = previous > sqrt(.5) >= cosine
        previous = cosine
        return hit
    return crossing


def _start(bit,energy):
    if bit not in (0,1):
        raise ValueError('Expected a single bit')
    return bit*tau/(2*energy)


def _output(sample):
    x,y,_ = sample.arrow
    # Two sign detectors, low bit then high bit. Neither reads the operands.
    return int(y>0) | (int(x>y)<<1)


def half_adder(words, *, energy=ENERGY):
    """Words 0 and 1 set launch phases. Word 2 receives the result, 3 counts pulses."""
    def input_port(i):
        body = Photon(energy=energy, position=(0,0,3*i-1.5), t=1-2*i, x=1,y=0,z=1)
        return bind(body).read(words,i,start=lambda bit: _start(bit,energy))

    a = input_port(0).write(words,2,_output,when=spin_crossing())
    b = input_port(1).execute(lambda _: increment_word(words,3),when=spin_crossing())
    return EncounterTrial(f'{words[0]} + {words[1]}',a,b,driver='overlap',reach='rims',reader=0)


def residual(start, end):
    """Maximum mismatch across all labelled sites, headings, spins and energies."""
    return max(max(dist(a.site,b.site),dist(a.direction,b.direction),dist(a.arrow,b.arrow),
                   abs(a.energy-b.energy),abs(a.t-b.t),abs(a.hand-b.hand))
               for a,b in zip(start,end))


def run(words, cycles=10, *, energy=ENERGY, refinement=4, samples=128):
    """One uninterrupted flight. Return observations at nominal cycle boundaries."""
    if type(cycles) is not int or cycles<1 or type(samples) is not int or samples<64:
        raise ValueError('Expected positive cycles and at least 64 observations per period')
    trial = half_adder(words,energy=energy)
    events = run_io(trial,steps=cycles*samples,interval=tau/(energy*samples),refinement=refinement)
    for i,state in enumerate(events):
        if i%samples == 0:
            yield state


def export(html, cycles=3):
    """Open the SDK library at +. Only launch data goes into HTML."""
    return symbol_library['+'].export(html, cycles=cycles)


if __name__ == '__main__':
    if not check_bracket():
        raise ArithmeticError('Failed to bracket the zero of the mean velocity')
    for a,b in product(range(2),repeat=2):
        words = array('Q',[a,b,0,0])
        states = list(run(words))
        error = max(residual(states[0],s) for s in states[1:])
        print(a,b,'output',words[2],'pulses',words[3],'max return error',f'{error:.3g}')
    export(Path(__file__).with_suffix('.html'))
