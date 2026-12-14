"""Try real initial pairs with the bare quaternion update from tools/photon.mjs.

The SDK's q1, q2 already undo the renderer's factor of two. Only k=1
here is the current photon. No energy dial or angle enters the update.
"""
from decimal import Decimal, localcontext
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
