"""Two successive encounters on a unit-speed lattice. Print the viewer traces.

A and B launch at 0. C launches at 5 in every trial that includes it.
No detector, coincidence flag or computed bit drives a source.
"""
from itertools import product
import json
from collections import defaultdict

from collision import a, b
from n import Ray, encounter, scatter_rays

_, _, A, B = encounter(a, b)
C = Ray(1, (-1, 0, 0), 1)
sources = ((0, a.position, A), (0, b.position, B), (5, (10, 0, 0), C))


def trial(bits, encoding='presence', channel='turn'):
    """Track all rays. A straight encounter leaves both velocities intact."""
    if encoding not in ('presence', 'hand') or channel not in ('turn', 'straight'):
        raise ValueError('Unknown encoding or channel')
    if len(bits) != 3 or any(v not in (0, 1) for v in bits):
        raise ValueError('Expected three bits')
    active = {}
    frames = []
    for tick in range(16):
        groups = defaultdict(list)
        for label, (site, ray) in active.items():
            point = tuple(x + d for x, d in zip(site, ray.direction))
            groups[point].append((label, ray))
        for label, (start, site, ray), bit in zip('ABC', sources, bits):
            if tick == start and (encoding == 'hand' or bit):
                if encoding == 'hand':
                    ray = ray._replace(hand=2*bit-1)
                groups[site].append((label, ray))
        active = {}
        contacts = []
        for site, arrivals in groups.items():
            if len(arrivals) == 2:
                (i, first), (j, second) = arrivals
                if first.direction != tuple(-v for v in second.direction):
                    raise ValueError('Only head-on pairs are supported')
                contacts.append(site)
                if channel == 'turn':
                    # Includes the original output Ray from tick 5, unchanged.
                    left, right = scatter_rays(first, second)
                    arrivals = [(i, left), (j, right)]
            elif len(arrivals) > 2:
                raise ValueError('Multiple coincident pairs')
            for label, ray in arrivals:
                active[label] = site, ray
        frames.append((active, contacts))
    return frames


def port(frame, site, direction):
    return next((r for p, r in frame[0].values()
                 if p == site and r.direction == direction), None)


def readings(frames):
    return (port(frames[5], (0, 0, 0), (1, 0, 0)),
            port(frames[15], (5, 0, 5), (0, 0, 1)))


def traces():
    for encoding, channel in product(('presence', 'hand'), ('turn', 'straight')):
        for bits in product(range(2), repeat=3):
            frames = trial(bits, encoding, channel)
            link, out = readings(frames)
            yield dict(mode=encoding, channel=channel, bits=bits,
                       link=link and link.hand, out=out and out.hand,
                       contacts=[t for t, (_, hits) in enumerate(frames) if hits],
                       paths=[{i: site for i, (site, _) in rays.items()} for rays, _ in frames])


if __name__ == '__main__':
    print(json.dumps(list(traces()), separators=(',', ':')))
