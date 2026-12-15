"""Execute Python once per completed turn of an SDK spin."""

from contextlib import closing
from itertools import chain

from n import Particle, stream


def crossings(samples):
    """Yield the first observation at or past each return to the launch ray.

    Only arrows are read. The SDK's free spins move monotonically in a
    coordinate plane. Supply consecutive samples less than a quarter turn
    apart. A repeated sample cannot cause a second event.
    """
    samples = iter(samples)
    first = next(samples, None)
    if first is None:
        return
    origin = first.arrow
    moving = set()
    previous = 0
    passed_opposite = False
    for sample in samples:
        tip = sample.arrow
        if len(moving) < 2:
            moving.update(i for i in range(3) if tip[i] != origin[i])
            if len(moving) < 2:
                continue
            i, j = sorted(moving)
            scale = max(abs(origin[i]), abs(origin[j]))
            x0, y0 = origin[i]/scale, origin[j]/scale
        x, y = tip[i]/scale, tip[j]/scale
        side = x0*y - y0*x
        if x0*x + y0*y <= 0:
            passed_opposite = True
        elif passed_opposite and (previous < 0 <= side or previous > 0 >= side):
            passed_opposite = False
            yield sample
        previous = side


def turns(body, until=None, *, start=0):
    """Run until a duration is reached or the caller stops consuming events."""
    rate = body.q.t if isinstance(body, Particle) else body.t
    # Energy and rate choose the observation interval, never the count.
    speed = abs(rate)*body.E
    with closing(stream(body, until=until, start=start, every=1/max(1, speed))) as samples:
        first = next(samples)
        second = next(samples, None)
        if second is None or second.arrow == first.arrow:
            return  # A stopped free spin cannot produce a turn.
        yield from crossings(chain((first, second), samples))


def naturals(photon, until=None):
    yield 0
    for n, _ in enumerate(turns(photon, until), start=1):
        yield n


if __name__ == '__main__':
    from symbols import γ

    count = 0
    for event in turns(γ()):
        count += 1
        print(count, event.site)
        if count == 6:
            break
