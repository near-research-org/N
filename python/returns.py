"""Exact returns up to one common translation for free SDK trajectories.

Times and shifts below are coefficients of τ = 2π. A certificate (a, d)
says that advancing any starting time by aτ restores each labelled spin
and moves every site by dτ, for every choice of initial positions.

In the SDK a moving spin turns E*t*a times in this interval. An integral
turn count restores the arrow at every starting phase. In spinTransport
the phase-dependent term is linear in the change of spin, so its endpoint
difference vanishes. The remaining translation is the constant drift times
aτ. Thus the same certificate composes for any number of repetitions.

This argument is about the ideal equations. Neither the clock reading nor
external Python state is required to repeat. The bodies evolve independently.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm

from n import Particle, Photon
from product_probe import mul, squared


def _rates(body):
    """Return signed turns per τ and the drift per unit observer time."""
    if isinstance(body, Particle):
        t, *v = body.q
        # Mirror the rotation basis in hurwitzTrajectory. Translation below
        # comes from the ordered product, including for tilted spins.
        axis = v.index(0) if v.count(0) == 1 else 1
        sense = 1
    elif isinstance(body, Photon):
        t, v = body.t, (body.x, body.y, body.z)
        axis = body.direction.index(1)
        sense = -body.hand
    else:
        raise TypeError('Expected a free SDK particle or photon')

    spin = (0, *map(Fraction, v))
    turn = (0, *(int(i == axis) for i in range(3)))
    tangent = (0, *mul(spin, turn)[1:])
    transverse = mul(turn, tangent)
    if not t or not any(transverse):
        return Fraction(0), (Fraction(0),)*3

    # The ordered product is constant under rotation of both factors.
    drift = mul(tangent, transverse)[1:]
    rate = Fraction(t)
    return sense * rate * Fraction(body.E), tuple(rate*x/squared(spin) for x in drift)


@dataclass(frozen=True)
class Return:
    """One repeatable interval. Each component of shift_over_tau is exact."""
    duration_over_tau: Fraction
    shift_over_tau: tuple
    turns: tuple

    def repeat(self, n):
        """Compose the same translation n times from successive starting phases."""
        if type(n) is not int or n <= 0:
            raise ValueError('Expected a positive whole number of repeats')
        return Return(n*self.duration_over_tau, tuple(n*x for x in self.shift_over_tau),
                      tuple(n*k for k in self.turns))

    def verifies(self, *bodies):
        """Check a proposed return directly, without searching for a period."""
        a = self.duration_over_tau
        if any(type(x) not in (int, Fraction) for x in (a, *self.shift_over_tau)):
            return False
        if not bodies or a <= 0 or len(bodies) != len(self.turns):
            return False
        for body, count in zip(bodies, self.turns):
            frequency, drift = _rates(body)
            if type(count) is not int or a*frequency != count:
                return False
            if tuple(a*x for x in drift) != self.shift_over_tau:
                return False
        return True


def prove_return(*bodies):
    """Find a common return, or None if the drifts rule out every positive one.

    The period is minimal for moving spins. A constant system repeats at
    every interval, so one τ is a witness. Float inputs use their exact
    stored binary values.
    """
    if not bodies:
        raise ValueError('Expected at least one trajectory')
    rates = [_rates(body) for body in bodies]
    drift = rates[0][1]
    if any(d != drift for _, d in rates):
        return None
    periods = [1/abs(f) for f, _ in rates if f]
    duration = (Fraction(lcm(*(p.numerator for p in periods)),
                         gcd(*(p.denominator for p in periods))) if periods else Fraction(1))
    return Return(duration, tuple(duration*x for x in drift),
                  tuple(int(duration*f) for f, _ in rates))


if __name__ == '__main__':
    from symbols import γ
    from naturals import naturals
    from math import tau

    pair = (γ(E=2), γ(E=3, r=(1,0,0)))
    proof = prove_return(*pair)
    assert proof.verifies(*pair)
    print('Interval in turns of the unit clock', proof.duration_over_tau)
    print('Common shift in units of 2π', tuple(map(str, proof.shift_over_tau)))
    print('Predicted turns', proof.turns)
    print('Observed turns', tuple(max(naturals(p, tau*float(proof.duration_over_tau))) for p in pair))
