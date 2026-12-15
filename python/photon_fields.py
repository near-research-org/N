"""N photon readings. All endpoints here use ordinary, undoubled coordinates.

The signed structural frame and the optical arrow are different readings.
Only the latter includes the photon energy. No scattering law is applied.
"""
from itertools import permutations, product
from math import hypot, isfinite, ulp
from typing import NamedTuple

from product_probe import mul, squared


def _scale(s, v):
    return tuple(s*x for x in v)


def _add(u, v):
    return tuple(x+y for x, y in zip(u, v))


def _dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def _cross(u, v):
    return mul((0, *u), (0, *v))[1:]


class Fields(NamedTuple):
    first: tuple
    second: tuple

    def combined(self, other):
        return Fields(_add(self.first, other.first), _add(self.second, other.second))

    @property
    def density(self):
        return (squared(self.first) + squared(self.second))/2

    @property
    def flux(self):
        return _cross(self.first, self.second)

    def derivative(self, signed_rate):
        """Fixed-site derivative of a circular mode, with both arms retained."""
        return Fields(_scale(signed_rate, self.second), _scale(-signed_rate, self.first))

    def split(self, axis):
        """Recover the two opposite travelling fields along a specified axis."""
        if (len(axis) != 3 or not _matches((squared(axis),), (1,))
                or any(abs(_dot(axis, arm)) > 64*ulp(hypot(*arm)) for arm in self)):
            raise ValueError("Expected a unit normal to both combined fields")
        # HeadOn.Continuous.inverse, with division by two restored.
        offset = _cross(axis, self.second)
        a = _scale(.5, _add(self.first, _scale(-1, offset)))
        b = _scale(.5, _add(self.first, offset))
        return Fields(a, _cross(axis, a)), Fields(b, _cross(_scale(-1, axis), b))


class OpticalMode(NamedTuple):
    """One fixed-site circular wave reading, in Planck units."""
    fields: Fields
    direction: tuple
    hand: int

    @property
    def energy(self):
        return hypot(*self.fields.first)

    @property
    def momentum(self):
        return _scale(self.energy, self.direction)

    @property
    def time_derivative(self):
        return self.fields.derivative(self.hand * self.energy)

    def spatial_derivative(self, along):
        """Derivative of the travelling phase along a spatial vector."""
        if len(along) != 3 or not all(map(isfinite, along)):
            raise ValueError("Expected three finite spatial coordinates")
        return self.fields.derivative(-_dot(along, self.direction) * self.hand * self.energy)


class Edge(NamedTuple):
    x: tuple
    y: tuple

    @property
    def direction(self):
        return _add(self.y[1:], _scale(-1, self.x[1:]))

    @property
    def fields(self):
        return Fields(_scale(-1, mul(self.x, self.y)[1:]), mul(self.y, self.x)[1:])

    @classmethod
    def from_sample(cls, sample):
        # The SDK stores the edge on the positive reference axis even for
        # reverse playback. Conjugating both endpoints reverses the axis
        # and exchanges A and B, leaving the packed transverse prime intact.
        if abs(sample.frame.t) != 1:
            raise ValueError("A directed photon edge requires full speed")
        def endpoint(q):
            return (q.t, *_scale(sample.frame.t, q[1:]))
        return cls(endpoint(sample.q1), endpoint(sample.q2))


def optical_mode(sample):
    """Read a mode from the measured spatial arrow and the product edge."""
    d = Edge.from_sample(sample).direction
    return OpticalMode(Fields(sample.arrow, _cross(d, sample.arrow)), d, sample.h)


# Roundoff on unit endpoints only. Energy equality is tested separately.
def _matches(v, w):
    return all(abs(a-b) <= 64*ulp(1.) for a, b in zip(v, w))


class Comparison(NamedTuple):
    """A possible reading at one point, with discrepancies in its derivatives."""
    modes: tuple
    time_error: float
    space_error: float


def _residual(a, b):
    return hypot(*(x-y for u, v in zip(a, b) for x, y in zip(u, v)))


def _rates(modes):
    a, b = modes
    dt = a.time_derivative.combined(b.time_derivative)
    space = tuple(a.spatial_derivative(v).combined(b.spatial_derivative(v))
                  for v in ((1,0,0), (0,1,0), (0,0,1)))
    return dt, space


class Contact(NamedTuple):
    meeting: float
    site: tuple
    edges: tuple
    energies: tuple

    @property
    def fields(self):
        left, right = self.edges
        return left.fields.combined(right.fields)

    def pairings(self):
        """All ways to reuse these four endpoints as two opposite photons.

        Require both structural fields and total four-momentum to agree.
        Equal energies allow a different axis. With unequal energies and
        opposite output headings the momentum fixes the original axis.
        No exchange, probability, phase or outgoing hand is assigned.
        """
        left, right = self.edges
        d = left.direction
        if not _matches(right.direction, _scale(-1, d)):
            raise ValueError("Expected opposite photon headings")
        points = (*left, *right)
        fields = self.fields
        results = []
        for i, j, k, l in permutations(range(4)):
            if i > k:  # discard the identical partition in reverse list order
                continue
            p, q = Edge(points[i], points[j]), Edge(points[k], points[l])
            u, v = p.direction, q.direction
            if (not _matches((squared(u), squared(v)), (1, 1))
                    or not _matches(u, _scale(-1, v))):
                continue
            if self.energies[0] != self.energies[1] and not (
                    _matches(d, u) or _matches(d, v)):
                continue
            candidate = p.fields.combined(q.fields)
            if not all(_matches(a, b) for a, b in zip(fields, candidate)):
                continue
            # With fields fixed the ordered decomposition is unique for
            # each axis (HeadOn.Continuous.inverse), up to ray exchange.
            if not any(_matches(u, prev.direction) or _matches(v, prev.direction)
                       for prev, _ in results):
                results.append((p, q))
        return tuple(results)

    def compare(self, first, second):
        """Compare contact decompositions to the two incoming optical modes.

        Recover the waves independently along each structural axis. Test
        every outgoing hand combination. A derivative discrepancy measures
        distinguishability, never a scattering probability.
        """
        incoming = first, second
        if any(not _matches(mode.direction, edge.direction)
               or abs(mode.energy-e) > 64*ulp(e)
               for mode, edge, e in zip(incoming, self.edges, self.energies)):
            raise ValueError("Optical modes must match the incoming rays")
        dt, space = _rates(incoming)
        total = first.fields.combined(second.fields)
        for left, right in self.pairings():
            try:
                a, b = total.split(left.direction)
            except ValueError:
                continue
            energies = self.energies
            if _matches(left.direction, second.direction):
                energies = energies[::-1]
            if any(abs(hypot(*arm.first)-e) > 64*ulp(max(energies))
                   for arm, e in zip((a, b), energies)):
                continue
            for h, k in product((-1, 1), repeat=2):
                modes = (OpticalMode(a, left.direction, h), OpticalMode(b, right.direction, k))
                t, s = _rates(modes)
                yield Comparison(modes, _residual(dt,t),
                                 hypot(*(_residual(x,y) for x,y in zip(space,s))))
