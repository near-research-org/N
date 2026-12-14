"""Conditional elastic light-by-light scattering, in Planck units.

Reference physics separate from N's free update. Use the one-loop,
massless charged-fermion approximation of Bern et al., eqs. 2.3–2.5
https://arxiv.org/pdf/hep-ph/0109079 . Appropriate for hard invariants
large compared with the active fermion masses squared. No absolute rate,
mass thresholds, weak loops, or outgoing optical phase are predicted.
"""
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate
from math import acos, cos, degrees, hypot, isfinite, log, pi, sin, sqrt, tau
from random import Random


def weights(c, same_hand):
    """Squared amplitudes at cos(theta*)=c, up to one common factor.

    The incoming helicities are taken relative to their own momenta.
    Output order relative to the first hand h is hh, h-h, -hh, -h-h.
    """
    t, u = (c-1)/2, -(1+c)/2
    if same_hand:
        r = log(t/u)
        direct = -.5*(t*t+u*u)*(r*r+pi*pi) - (t-u)*r - 1
        return direct**2, 1., 1., 1.

    def crossed(a, b):
        r = log(-a)
        f, g = (a*a+1)/(b*b), (a-1)/b
        return (-.5*f*r*r-g*r-1)**2 + (pi*(f*r+g))**2

    # In the paper theta is measured to leg 4. Here the first returned
    # photon is leg 4, so M(+--+) carries its initial hand forward.
    return 1., crossed(t,u), crossed(u,t), 1.


@lru_cache(maxsize=2)
def _cdf(same):
    # Integrate the folded distribution using c = 1 - v². The Jacobian
    # resolves the integrable forward log singularity without a hard cut.
    n = 4096
    return tuple(accumulate(v * sum(weights(1-v*v, same))
                            for v in ((i+.5)/n for i in range(n))))


def draw(h1, h2, rng):
    """Sample the joint angle and outgoing circular helicities."""
    same = h1 == h2
    cdf = _cdf(same)
    p = rng.random()*cdf[-1]
    i = bisect_right(cdf, p)
    lower = cdf[i-1] if i else 0
    v = (i+(p-lower)/(cdf[i]-lower))/len(cdf)
    c = min(1-v*v, 1-2**-53)
    if rng.random() < .5:
        c = -c
    hands = [(h1,h1), (h1,-h1), (-h1,h1), (-h1,-h1)]
    return c, tau*rng.random(), rng.choices(hands, weights(c,same))[0]


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def unit(v):
    length = hypot(*v)
    return tuple(x/length for x in v)


def cross(a,b):
    x,y,z = a
    i,j,k = b
    return y*k-z*j, z*i-x*k, x*j-y*i


def scatter(a, b, *, seed):
    """Sample one elastic event, conditional on scattering at a future intersection."""
    from n import encounter, Event, Ray
    dt, site, first, second = encounter(a,b)
    # Boost the incoming ray to the pair rest frame. Both massless
    # products there have energy M/2 and opposite momenta.
    mass = sqrt(a.E)*sqrt(b.E)*sqrt(2*(1-dot(first.direction,second.direction)))
    total = a.E+b.E
    if not 0 < mass < float('inf') or not total < float('inf'):
        raise ValueError("Energy outside numerical range for collision")
    momentum = tuple(x+y for x,y in zip(first.momentum,second.momentum))
    axis = unit(tuple(x-(a.E+mass/2)*p/(total+mass) for x,p in zip(first.momentum,momentum)))
    ref = min(((1,0,0),(0,1,0),(0,0,1)), key=lambda v:abs(dot(axis,v)))
    u = unit(cross(axis,ref))
    v = cross(axis,u)
    c, phi, hands = draw(first.hand,second.hand,Random(seed))
    normal = tuple(c*z+sqrt(1-c*c)*(cos(phi)*x+sin(phi)*y) for z,x,y in zip(axis,u,v))

    def boost(sign, hand):
        projection = sign*dot(normal,momentum)
        shift = 1 + projection/(total+mass)
        lab = tuple((sign*mass*d + shift*p)/2 for d,p in zip(normal,momentum))
        return Ray(hypot(*lab),unit(lab),hand)

    outgoing = boost(1,hands[0]), boost(-1,hands[1])
    return Event(dt,site,(first,second),outgoing,degrees(acos(abs(c))), "QED reference")
