"""The ordered quaternion update and its continuous length-preserving family.

The SDK's q1, q2 already undo the renderer's factor of two. Only k=1
in seed() is the current photon. No energy dial or angle enters the update.
"""
from decimal import Decimal, getcontext, localcontext
from math import atan2, degrees


def mul(p, q):
    a, b, c, d = p
    w, x, y, z = q
    return (a*w - b*x - c*y - d*z, a*x + b*w + c*z - d*y,
            a*y - b*z + c*w + d*x, a*z + b*y - c*x + d*w)


def seed(k):
    """Equal squared lengths k, pure products and |1+X| = |1+Y| = 1."""
    k = Decimal(k)
    if not 0 < k < 2:
        raise ValueError("Use 0 < k < 2 for a nonzero travel axis")
    h = k.sqrt()/2
    offset = (k*(2-k)).sqrt()/2
    return (-k/2, h, -offset, -h), (-k/2, h, offset, -h)


def step(pair, order="xy"):
    x, y = pair
    if order not in ("xy", "yx"):
        raise ValueError("Expected xy or yx")
    shift = mul(x, y) if order == "xy" else mul(y, x)
    return tuple(tuple(v+s for v, s in zip(q, shift)) for q in pair)


def squared(v):
    return sum(i*i for i in v)


def _conj(q):
    a, b, c, d = q
    return a, -b, -c, -d


def _unit(q):
    length = squared(q).sqrt()
    return tuple(x/length for x in q)


def _power(q, t):
    """Principal power of a unit quaternion by binary subdivision."""
    if t < 0:
        return _power(_conj(q), -t)
    result = (Decimal(1), Decimal(0), Decimal(0), Decimal(0))
    n = int(t)
    fraction = t - n
    base = q
    while n:
        if n % 2:
            result = _unit(mul(result, base))
        n //= 2
        if n:
            base = _unit(mul(base, base))

    # sqrt(q) = normalize(1+q). Near -1 use |Im q|²/(1-Re q)
    # for the scalar part to avoid losing the axis to cancellation.
    while fraction:
        w, *v = q
        q = _unit((1+w if w >= 0 else squared(v)/(1-w), *v))
        fraction *= 2
        if fraction >= 1:
            result = _unit(mul(result, q))
            fraction -= 1
        if max(map(abs, q[1:])) < Decimal(1).scaleb(-getcontext().prec):
            break
    return result


def advance(pair, t, order="xy"):
    """Real time in product steps, on pairs preserving both lengths.

    Uses the branch with no extra rotations. The rotation is shared by
    both endpoints. Inputs may be unequal in length. Returns Decimals.
    """
    if order not in ("xy", "yx"):
        raise ValueError("Expected xy or yx")
    t = Decimal(t)
    x, y = (tuple(map(Decimal, q)) for q in pair)
    if len(x) != 4 or len(y) != 4 or not all(z.is_finite() for z in (*x, *y, t)):
        raise ValueError("Expected a finite time and two finite quaternions")
    if not any(x) or not any(y):
        return x, y
    # A tolerance for rounded inputs, not a projection onto the family.
    k, l = squared(x), squared(y)
    tol = Decimal("1e-14")
    if (abs(k+2*x[0]) > tol*k or abs(l+2*y[0]) > tol*l
            or abs(mul(x, y)[0]) > tol*(k*l).sqrt()):
        raise ValueError("Both lengths must survive two product steps")
    # ToN.ProductFlow.step gives R = 1 + conj(X) + Y for order XY.
    r = (1+x[0]+y[0], *(b-a for a, b in zip(x[1:], y[1:])))
    if not any(r[1:]):
        if t != int(t):
            raise ValueError("The antipodal pair supplies no rotation axis")
        return step((x, y), order) if int(t) % 2 else (x, y)
    rotor = _power(_unit(r), t/2 if order == "xy" else -t/2)
    return tuple(mul(mul(_conj(rotor), q), rotor) for q in (x, y))


def read(pair):
    """Measure the product of the field headings and displacement separately."""
    x, y = pair
    a = tuple(-u for u in mul(x, y))
    b = mul(y, x)
    product = mul(a, b)
    density = (squared(a[1:]) + squared(b[1:]))/2
    travel = squared([v-u for u, v in zip(x[1:], y[1:])]).sqrt()
    angle = atan2(squared(product[1:]).sqrt(), -product[0])
    return product, density, travel, degrees(angle)


def first_return(pair, order, limit=24):
    """Return of the endpoints only. The site keeps moving."""
    start = pair
    # Both the normal Decimal context and the higher precision demo
    # accumulate some rounding error over a cycle.
    tol = Decimal('1e-16') * squared(pair[0]).sqrt()
    for n in range(1, limit+1):
        pair = step(pair, order)
        if max(abs(a-b) for p, q in zip(pair, start) for a, b in zip(p, q)) < tol:
            return n
    return None


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 80
        print("   k    angle °   step length   field density    return XY / YX")
        for k in ("0.5", "1", "1.5"):
            initial = seed(k)
            product, density, travel, angle = read(initial)
            xy, yx = (first_return(initial, hand) for hand in ("xy", "yx"))
            print(f"{k:>4}   {angle:7.2f}°    {travel:10.6f}    {density:10.4f}         {xy} / {yx}")
