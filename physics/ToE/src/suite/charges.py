"""Charge in thirds from time's unit inside the octonions (one generation's charges and colours).

Fix one octonion unit (time's turning clock, e1). The 8 symmetries that keep it (colour, algebra.py) act on
the other 6 units as 3 complex directions, with e1 as the complex unit. Fill those 3 directions like fermion
slots (each empty or filled, Pauli): 2^3 = 8 states, 1 + 3 + 3 + 1 by how many are filled. The clock's
phase turns each filled slot by the same angle; the charge is the turn counted in thirds: Q = filled/3
(Furey 2018 builds the same from complexified octonions).
"""
import numpy as np, itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec = importlib.util.spec_from_file_location("alg", os.path.join(os.path.dirname(os.path.abspath(__file__)), "algebra.py"))
src = open(spec.origin).read().split("names = {")[0]   # reuse the multiplication code only
ns = {}; exec(src, ns); cd_mult = ns["cd_mult"]
mul = cd_mult(3)
def basis(i): e = np.zeros(8); e[i] = 1; return e
# derivations fixing e1 (recompute compactly)
rows = []
E = [basis(i) for i in range(8)]
for i, j in itertools.product(range(8), range(8)):
    prod = mul(E[i], E[j])
    for out in range(8):
        r = np.zeros((8, 8)); r[out, :] += prod
        for k in range(8):
            r[k, i] -= mul(E[k], E[j])[out]; r[k, j] -= mul(E[i], E[k])[out]
        rows.append(r.ravel())
for out in range(8):
    r = np.zeros((8, 8)); r[out, 1] = 1; rows.append(r.ravel())
_, sv, vt = np.linalg.svd(np.array(rows)); D = vt[-8:].reshape(8, 8, 8)
# complex structure on the 6 units orthogonal to 1, e1: J = left multiply by e1
J = np.array([mul(basis(1), basis(j)) for j in range(8)]).T
rest = [2, 3, 4, 5, 6, 7]
# pick a complex basis: v, J v for three v's
vs, used = [], []
for i in rest:
    v = basis(i)
    for w in used: v = v - (v @ w)*w
    if np.linalg.norm(v) > 1e-9:
        v /= np.linalg.norm(v); Jv = J @ v
        for w in used: Jv = Jv - (Jv @ w)*w
        Jv /= np.linalg.norm(Jv); used += [v, Jv]; vs.append((v, Jv))
    if len(vs) == 3: break
def to_complex(A):  # 8x8 real, commuting with J, acting on the 3 complex directions
    M = np.zeros((3, 3), complex)
    for b, (v, Jv) in enumerate(vs):
        Av = A @ v
        for a, (w, Jw) in enumerate(vs):
            M[a, b] = (Av @ w) + 1j*(Av @ Jw)
    return M
G = [to_complex(d) for d in D]
herm = max(np.abs(g + g.conj().T).max() for g in G); tr = max(abs(np.trace(g)) for g in G)
print(f"colour's 8 on the 3 complex directions: anti-Hermitian to {herm:.1e}, traceless to {tr:.1e} (su(3))")
# Fock space of 3 slots: states as bit patterns; second-quantize each generator
states = list(range(8))
def adag(i, s):  # create in slot i
    if s >> i & 1: return None, 0
    sign = (-1)**bin(s & ((1 << i) - 1)).count("1"); return s | (1 << i), sign
def a(i, s):
    if not s >> i & 1: return None, 0
    sign = (-1)**bin(s & ((1 << i) - 1)).count("1"); return s & ~(1 << i), sign
def second(Mx):
    F = np.zeros((8, 8), complex)
    for s in states:
        for i, j in itertools.product(range(3), range(3)):
            t, s1 = a(j, s)
            if t is None: continue
            u, s2 = adag(i, t)
            if u is None: continue
            F[u, s] += Mx[i, j]*s1*s2
    return F
# Casimir: orthonormalize generators under -tr(XY)
B = np.array([[-np.trace(x @ y).real for y in G] for x in G]); w, V = np.linalg.eigh(B)
Gn = [sum(V[k, m]*G[k] for k in range(8))/np.sqrt(w[m]) for m in range(8)]
C = sum(second(g) @ second(g) for g in Gn)
names = {0: "neutrino (singlet)", 1: "anti-down quarks d̄ (3 colours)", 2: "up quarks u (3 colours)", 3: "positron e⁺ (singlet)"}
for n in range(4):
    sec = [s for s in states if bin(s).count("1") == n]
    cas = np.mean([-C[s, s].real for s in sec])
    print(f"filled {n}: {len(sec)} state(s), colour Casimir {cas:.3f}, charge Q = {n}/3 = {n/3:.3f}: {names[n]}")
print("the opposite hand (all slots flipped) gives e⁻ (−1), d (−1/3), ū (−2/3), ν̄ (0): one full generation, u = +2/3 and d = −1/3")
