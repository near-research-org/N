"""Export σ and compare its spin phase with two counterpropagating waves."""
from math import dist, sqrt, tau
from pathlib import Path

from n import Photon
from symbols import σ


def standing_wave(plus, minus):
    """Combine the two fixed-site optical phases in the +y and -y directions.

    For each transverse field U the second field is d × U. The two waves
    have equal amplitudes 1/sqrt(2) in units of the spin magnitude.
    This compares phase readings, without moving the two photon sites together.
    """
    x, _, z = plus.arrow
    u, _, w = minus.arrow
    return ((x+u)/sqrt(2), 0, (z+w)/sqrt(2)), ((z-w)/sqrt(2), 0, (u-x)/sqrt(2))


if __name__ == '__main__':
    page = Path(__file__).with_suffix('.html')
    times = dict(until=10*tau, every=tau/256)
    trace = σ(E=1).sample(html=page, **times)
    plus = Photon(t=1, hand=-1, x=1, y=0, z=-1).sample(**times)
    minus = Photon(t=-1, hand=1, x=1, y=0, z=1).sample(**times)
    error = 0
    for s, p, q in zip(trace, plus, minus):
        a, b = standing_wave(p, q)
        error = max(error, dist(s.arrow, a), dist(a, tuple(-v for v in b)))
    print(len(trace), 'samples')
    print('Maximum displacement', max(dist(s.site, trace[0].site) for s in trace))
    print('Maximum phase comparison error', error)
    print(page.as_uri())
