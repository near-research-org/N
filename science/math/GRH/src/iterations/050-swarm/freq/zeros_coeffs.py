"""050/freq — explicit-formula coefficients of each frequency h.

Heuristic (explicit formula, residues of 1/zeta): for the long part d > sqrt N,

    -(1/(pi h)) sum_{sqrt N < d <= N} mu(d) sin(2 pi h N/d)  ~  2 Re sum_{rho} N^rho c_h(rho) / zeta'(rho)

    c_h(s) = -(1/(pi h)) int_1^{sqrt N} sin(2 pi h u) u^{-s-1} du      (u = N/d)

and sum_h c_h(s) = int_1^inf psi(u) u^{-s-1} du = 1/(s-1) - 1/(2s) - zeta(s)/s, which at a zero
is 1/(rho-1) - 1/(2 rho): the frequency sum of every zero closes up to the Mellin factor of W.
We take the upper limit sqrt N -> infinity (the tail is non-stationary for gamma < 2 pi h sqrt N).

Output: zeros.npz with rho, zeta'(rho), c_h for h = 1..64 and band sums for bands [2^j, 2^{j+1}).
Run: uv run -q --with numpy --with mpmath python -B zeros_coeffs.py [K]
"""
import sys
import time
import numpy as np
import mpmath as mp

mp.mp.dps = 20
K = int(sys.argv[1]) if len(sys.argv) > 1 else 300
JB = 16
HEXP = 64
T0 = time.time()


def I_asym(p, a, terms=40):
    """int_1^inf e^{i a u} u^{-p} du for a = 2 pi h, h integer, |p| << a (e^{ia} = 1)."""
    ia = 1j * a
    t = 1.0 + 0j
    s = t
    for k in range(terms):
        t *= (p + k) / ia
        s += t
        if abs(t) < 1e-17:
            break
    return -s / ia


def I_exact(p, a):
    # E_p(z) = int_1^inf e^{-z t} t^{-p} dt with z = -i a
    return complex(mp.expint(p, mp.mpc(0, -a)))


def c_h(s, h):
    p = s + 1
    a = 2 * np.pi * h
    if a > 3 * abs(p) + 60:
        Ip, Im_ = I_asym(p, a), I_asym(p, -a)
    else:
        Ip, Im_ = I_exact(p, a), I_exact(p, -a)
    sin_int = (Ip - Im_) / 2j
    return -sin_int / (np.pi * h)


rhos, dz = [], []
for k in range(1, K + 1):
    r = mp.zetazero(k)
    rhos.append(complex(r))
    dz.append(complex(mp.zeta(r, derivative=1)))
print(f"{K} zeros, gamma_K = {rhos[-1].imag:.1f} ({time.time()-T0:.0f}s)", flush=True)

ch = np.zeros((K, HEXP), complex)
band = np.zeros((K, JB), complex)
check = np.zeros(K, complex)
for i, s in enumerate(rhos):
    hmax = 2 ** JB - 1
    # exact region, then asymptotic (vectorised) beyond
    hcut = int((3 * abs(s + 1) + 60) / (2 * np.pi)) + 1
    vals = {}
    for h in range(1, min(hcut, hmax) + 1):
        vals[h] = c_h(s, h)
    hs = np.arange(hcut + 1, hmax + 1)
    if len(hs):
        p = s + 1
        a = 2 * np.pi * hs
        out = np.zeros(len(hs), complex)
        for sgn in (1, -1):
            ia = 1j * sgn * a
            t = np.ones(len(hs), complex)
            acc = t.copy()
            for k in range(30):
                t = t * (p + k) / ia
                acc += t
            out += sgn * (-acc / ia)
        tail = -(out / 2j) / (np.pi * hs)
    allc = np.zeros(hmax + 1, complex)
    for h, v in vals.items():
        allc[h] = v
    if len(hs):
        allc[hcut + 1 :] = tail
    ch[i] = allc[1 : HEXP + 1]
    for j in range(JB):
        band[i, j] = allc[2**j : 2 ** (j + 1)].sum()
    # tail beyond 2^JB: c_h ~ -1/(2 pi^2 h^2)
    check[i] = allc.sum() - 1 / (2 * np.pi**2 * hmax) - (1 / (s - 1) - 1 / (2 * s))
    if i % 50 == 0:
        print(f"  zero {i+1}: gamma={s.imag:.2f}  |sum_h c_h - (1/(rho-1) - 1/(2rho))| = {abs(check[i]):.2e}"
              f"  sum|c_h|/|sum c_h| = {np.abs(allc).sum()/abs(allc.sum()):.1f}  ({time.time()-T0:.0f}s)", flush=True)

np.savez("zeros.npz", rho=np.array(rhos), dz=np.array(dz), ch=ch, band=band, check=check)
print("max closure error", np.abs(check).max())
