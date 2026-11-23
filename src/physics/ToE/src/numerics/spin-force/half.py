"""003: where the 1/2 comes from (experiment).

A point at the origin moves with velocity v. Keep only the part of that motion that is pure
turning (divergence-free: "motion is spin"). That part is not at the point: it fills all of
space, as (2/3) v at the point plus (3 n(n.v) - v)/(4 pi y^3) at every distance y. Sum its
1/distance pull over every point of infinite space and read it at distance r. Compare with
the plain 1/r pull of the same motion, with no projection.

Prediction (the Darwin identity): perpendicular to v the ratio is 1/2, along v it is 1.
So the turning part pulls with (1/2)(v + n(n.v))/r: the term frame dragging needed.
"""
import numpy as np

def turning_pull(r, v, nr=200, nw=200, nphi=64):
    """Pull at x = (0,0,r) from the turning part of motion v, summed over all space (4 pi = 1 units)."""
    g, gw = np.polynomial.legendre.leggauss(nr)
    t = 0.5*(g + 1); tw = 0.5*gw
    ys = np.concatenate([r*t, r/t]); yw = np.concatenate([r*tw, r*tw/t**2])  # [0,r] and [r,inf)
    w, ww = np.polynomial.legendre.leggauss(nw)
    w = w + 1; ww = ww                         # w in [0,2], u = 1 - w^2/2 ... covers u in [-1,1]
    u = 1 - 0.5*w*w; uw = ww*w                 # du = w dw
    phi = 2*np.pi*np.arange(nphi)/nphi; pw = 2*np.pi/nphi
    Y, U, P = np.meshgrid(ys, u, phi, indexing="ij")
    W = yw[:, None, None]*uw[None, :, None]*pw
    S = np.sqrt(1 - U*U)
    n = np.stack([S*np.cos(P), S*np.sin(P), U])
    nv = np.tensordot(v, n, axes=1)
    field = (3*n*nv - v[:, None, None, None])/(4*np.pi*Y**3)   # the spread-out turning part
    dist = np.sqrt(Y*Y + r*r - 2*Y*r*U)
    spread = np.sum(field*W*Y*Y/dist, axis=(1, 2, 3))
    point = (2/3)*v/r
    return spread + point

r = 1.0
plain = 1.0/r
for name, v, comp in (("perpendicular to v", np.array([1.0, 0, 0]), 0),
                      ("along v           ", np.array([0, 0, 1.0]), 2)):
    for nr in (100, 200, 400):
        A = turning_pull(r, v, nr=nr, nw=nr)
        print(f"{name}  nodes {nr:3d}: turning/plain = {A[comp]/plain:.6f}")
print("prediction: perpendicular 0.5, along 1.0")
