"""Charge as a hedgehog of arrows (Pedro: charge is pushing vs pulling, from the spin arrows).

A charge: the arrows around a particle all point outward (+) or inward (-). Checks:
 (1) how much it can carry: the winding (how many times the arrows cover every direction on a sphere
     around the particle) is always a whole number, whatever the arrows do in between;
 (2) the force between two hedgehogs, two ways of storing the arrows' energy:
     a. flux: arrows spread out from the particle, strength ~ 1/r^2 (energy ~ |field|^2): like push, unlike pull, 1/r^2
     b. alignment: unit arrows, energy ~ how much neighbours disagree: a + and a - are held by a pull that does
        not fall with distance (energy grows ~ linearly): confinement, the quark pull's shape.
"""
import numpy as np
rng = np.random.default_rng(0)

def winding(field, R=1.0, n=200):
    # degree of the map sphere -> directions: (1/4pi) * integral of n . (d_theta n x d_phi n)
    th = np.linspace(1e-3, np.pi - 1e-3, n); ph = np.linspace(0, 2*np.pi, 2*n)
    T, P = np.meshgrid(th, ph, indexing="ij")
    X = R*np.stack([np.sin(T)*np.cos(P), np.sin(T)*np.sin(P), np.cos(T)], -1)
    N = field(X); N /= np.linalg.norm(N, axis=-1, keepdims=True)
    dT = np.gradient(N, th, axis=0); dP = np.gradient(N, ph, axis=1)
    return np.sum(np.einsum("ijk,ijk->ij", N, np.cross(dT, dP)))*(th[1]-th[0])*(ph[1]-ph[0])/(4*np.pi)
out = lambda X: X
inw = lambda X: -X
def wobbly(X):                      # outward hedgehog plus a strong random smooth disturbance
    a = rng.normal(size=3); b = rng.normal(size=3)
    return X/np.linalg.norm(X, axis=-1, keepdims=True) + 0.8*np.sin(X @ a)[..., None]*b
pair = lambda X: (X - [0.3, 0, 0])/np.linalg.norm(X - [0.3, 0, 0], axis=-1, keepdims=True)**3 + (X + [0.3, 0, 0])/np.linalg.norm(X + [0.3, 0, 0], axis=-1, keepdims=True)**3
dip = lambda X: (X - [0.3, 0, 0])/np.linalg.norm(X - [0.3, 0, 0], axis=-1, keepdims=True)**3 - (X + [0.3, 0, 0])/np.linalg.norm(X + [0.3, 0, 0], axis=-1, keepdims=True)**3
print("(1) winding (charge) on a sphere around the particles:")
for nm, f in (("outward", out), ("inward", inw), ("outward, heavily disturbed", wobbly), ("two outward inside", pair), ("one out + one in inside", dip)):
    print(f"    {nm:28s} {winding(f):+.4f}")

# (2) energy against separation d, on a grid (units arbitrary)
L, Ng = 12.0, 96
x = np.linspace(-L/2, L/2, Ng); h = x[1] - x[0]
Xg = np.stack(np.meshgrid(x, x, x, indexing="ij"), -1)
def energies(d, s1, s2):
    a = np.array([d/2, 0, 0]); r1 = Xg - a; r2 = Xg + a
    n1 = np.linalg.norm(r1, axis=-1, keepdims=True) + 0.25; n2 = np.linalg.norm(r2, axis=-1, keepdims=True) + 0.25
    F = s1*r1/n1**3 + s2*r2/n2**3                             # flux field
    E_flux = np.sum(F*F)*h**3
    U = s1*r1/n1 + s2*r2/n2; U /= np.linalg.norm(U, axis=-1, keepdims=True) + 1e-12   # unit arrows
    E_align = sum(np.sum((np.diff(U, axis=k))**2) for k in range(3))*h
    return E_flux, E_align
print("(2) energy against separation d:")
print("     d     flux: like (++)   unlike (+-)      alignment: unlike (+-)")
base = None
for d in (1.0, 2.0, 3.0, 4.0, 5.0, 6.0):
    fl, _ = energies(d, 1, 1); fu, au = energies(d, 1, -1)
    print(f"    {d:3.0f}       {fl:9.3f}       {fu:9.3f}            {au:9.2f}")
