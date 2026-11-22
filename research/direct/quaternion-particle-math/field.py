"""Read logarithms and a harmonic field from the scalar channel of the same force."""
from math import exp, isclose, log

from turning import dot, launch, step, sub


def scalar_pair(first, second):
    p, u = first
    q, v = second
    r = sub(q, p)
    return -dot(u, v) / dot(r, r)


def opposite_pair(separation, clearance=0.0):
    return (((0., 0., 0.), (-1., 0., 0.)),
            ((separation, clearance, 0.), (1., 0., 0.)))


def accumulated(start, end, panels=192):
    """Integrate distance times the observed pair scalar over signed distance."""
    if min(start, end) <= 0:
        raise ValueError("The collinear path must stay on one side of collision")
    width = (end - start) / panels

    def reading(gap):
        return gap * scalar_pair(*opposite_pair(gap))

    total = 0.
    for i in range(panels):
        a = start + i*width
        total += width * (reading(a) + 4*reading(a + width/2) + reading(a + width))/6
    return total


def gap_at_mark(target):
    """Recover the separation at which the signed accumulation reaches target."""
    lo = hi = 1.
    if target < 0:
        while accumulated(1., lo) > target:
            hi, lo = lo, lo/2
    else:
        while accumulated(1., hi) < target:
            lo, hi = hi, 2*hi
    for _ in range(42):
        mid = (lo + hi)/2
        if accumulated(1., mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo + hi)/2


def harmonic_reading(x, height, sources):
    """Axial offsets of comoving sources relative to an antiparallel probe."""
    if height <= 0:
        raise ValueError("The selected field chart uses positive clearance")
    return height * sum(scalar_pair(*opposite_pair(x - location, height))
                        for location in sources)


def check():
    # Start at a positive miss distance. The same quaternion launcher used
    # for arithmetic gives the full passing-pair trace as the axial gap grows.
    for clearance in (0.5, 1.25):
        pair = launch(((0, -1, 0, 0), (clearance, 1, 0, 0)))
        for time in (0., 0.25, 1.):
            observed = clearance * scalar_pair(*step(pair, time))
            assert isclose(observed, harmonic_reading(2*time, clearance, (0.,)))
    for gap in (0.25, 0.5, 1., 1.5, 3., 5.):
        assert isclose(accumulated(1., gap), log(gap), abs_tol=1e-8)
    for mark in (-1., 0., 0.5, 1., 1.5):
        assert isclose(gap_at_mark(mark), exp(mark), abs_tol=1e-8)

    # Nonuniform moving source pattern. Compare independent spatial curvatures.
    sources = (-1.25, -0.5, 0.8)
    delta = 0.0002
    largest = 0.
    for h in (0.7, 1., 1.7):
        for x in (-1., -0.2, 0.5, 2.):
            def field(dx, dh):
                return harmonic_reading(x + dx, h + dh, sources)
            laplacian = (field(delta, 0) + field(-delta, 0) + field(0, delta)
                         + field(0, -delta) - 4*field(0, 0)) / delta**2
            largest = max(largest, abs(laplacian))
    assert largest < 1e-5
    print(f"Signed force integral at gap 3 = {accumulated(1., 3.):.10f}")
    print(f"Gap at accumulated mark 1 = {gap_at_mark(1.):.10f}")
    print(f"Maximum harmonic-field finite-difference residual = {largest:.3g}")


if __name__ == "__main__":
    check()
