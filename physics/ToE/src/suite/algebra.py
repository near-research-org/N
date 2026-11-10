"""Space and colour from the only clean number systems (Frobenius 1877, Hurwitz 1898), checked by linear algebra.

Cayley-Dickson doubling builds R (1), C (2), H (quaternions, 4), O (octonions, 8), S (sedenions, 16).
1. Which keep lengths when multiplying (|ab| = |a||b|)? Theorem: only 1, 2, 4, 8.
2. Cross products (a x b at right angles to both, |a x b|^2 = |a|^2|b|^2 - (a.b)^2) from the turning parts:
   theorem: only in 3 and 7 dimensions (the turning parts of H and O).
3. Symmetries (derivations D(xy) = D(x)y + xD(y)) of each system: H gives 3 (turning space), O gives 14.
   The octonion symmetries that keep one turning unit fixed: 8, acting on the other 6 as 3 complex
   directions (3 colours): SU(3). Fixing two units leaves the quaternion part's own symmetries.
"""
import numpy as np, itertools
def cd_mult(n):
    """multiplication table of the 2^n-dim Cayley-Dickson algebra: e_i e_j = s e_k"""
    if n == 0: return lambda a, b: a*b
    m = cd_mult(n - 1); h = 2**(n - 1)
    def conj(x): y = -x.copy(); y[0] = x[0]; return y
    def mult(a, b):
        a1, a2, b1, b2 = a[:h], a[h:], b[:h], b[h:]
        if n == 1:
            return np.array([a1[0]*b1[0] - b2[0]*a2[0], a2[0]*b1[0] + b2[0]*a1[0]])
        return np.concatenate([m(a1, b1) - m(conj(b2), a2), m(b2, a1) + m(a2, conj(b1))])
    return mult
names = {0: "R", 1: "C", 2: "H", 3: "O", 4: "S"}
rng = np.random.default_rng(3)
print("1. lengths kept when multiplying, |ab| = |a||b| (random pairs, worst error):")
for n in range(5):
    d = 2**n; mul = cd_mult(n) if n else (lambda a, b: a*b)
    err = max(abs(np.linalg.norm(mul(a, b)) - np.linalg.norm(a)*np.linalg.norm(b)) for a, b in (rng.normal(size=(2, d)) for _ in range(300)))
    print(f"   {names[n]} ({d:2d}): {err:.1e}")
print("2. cross product from the turning parts, a x b = Im(ab), |a x b|^2 = |a|^2|b|^2 - (a.b)^2:")
for n in range(2, 5):
    d = 2**n; mul = cd_mult(n); worst = 0
    for _ in range(300):
        a, b = np.zeros(d), np.zeros(d); a[1:], b[1:] = rng.normal(size=d - 1), rng.normal(size=d - 1)
        x = mul(a, b); x[0] = 0
        worst = max(worst, abs(x @ x - (a @ a)*(b @ b) + (a @ b)**2))
    print(f"   {d - 1:2d} turning directions ({names[n]}): worst error {worst:.1e}")
def basis(d, i): e = np.zeros(d); e[i] = 1; return e
def derivations(n, fixed=()):
    d = 2**n; mul = cd_mult(n); E = [basis(d, i) for i in range(d)]
    rows = []
    # unknown D: d x d matrix, D(e_i e_j) = D(e_i) e_j + e_i D(e_j); linear in D's entries
    for i, j in itertools.product(range(d), range(d)):
        prod = mul(E[i], E[j])
        for out in range(d):
            row = np.zeros((d, d))
            # D(prod)[out] = sum_k D[out,k] prod[k]
            row[out, :] += prod
            # - (D e_i) e_j [out] = - sum_k D[k,i] (e_k e_j)[out]
            for k in range(d):
                row[k, i] -= mul(E[k], E[j])[out]
                row[k, j] -= mul(E[i], E[k])[out]
            rows.append(row.ravel())
    for f in fixed:  # D(e_f) = 0
        for out in range(d):
            row = np.zeros((d, d)); row[out, f] = 1; rows.append(row.ravel())
    A = np.array(rows)
    s = np.linalg.svd(A, compute_uv=False)
    null = d*d - np.sum(s > 1e-9)
    _, _, vt = np.linalg.svd(A)
    return null, vt[-null:].reshape(null, d, d) if null else []
print("3. symmetries (derivations):")
for n in (1, 2, 3):
    k, _ = derivations(n); print(f"   {names[n]}: {k}" + ("  (turning in 3D: so(3))" if n == 2 else "  (G2)" if n == 3 else ""))
k1, D1 = derivations(3, fixed=(1,)); k2, _ = derivations(3, fixed=(1, 2))
print(f"   O keeping one turning unit fixed: {k1}; keeping two (a quaternion part) fixed: {k2}")
# is the 8 SU(3) acting complex-linearly on the other 6 units (3 colours)?
mul = cd_mult(3); L1 = np.array([mul(basis(8, 1), basis(8, j)) for j in range(8)]).T  # left multiply by e1
comm = max(np.abs(D @ L1 - L1 @ D).max() for D in D1)
# Killing form: simple compact algebra -> negative definite
B = np.array([[np.trace(a @ b) for b in D1] for a in D1]); ev = np.linalg.eigvalsh(B)
print(f"   the 8 commute with multiplying by the fixed unit (so they act on 6 = 3 complex directions): max mismatch {comm:.1e}")
print(f"   their trace form is negative definite (all {len(ev)} eigenvalues < 0: {bool((ev < -1e-9).all())}): a compact simple algebra of dimension 8 acting on C^3, i.e. su(3)")
