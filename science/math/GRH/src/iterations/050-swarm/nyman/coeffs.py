"""Distances ||chi - sum c_k rho(1/(kx))||^2 for structured coefficient choices,
against the least-squares optimum d_N^2 and Burnol's constant."""
import numpy as np, math
from gram import bvec
NMAX = 5000
A = np.load(f"A_{NMAX}.npy"); b = bvec(NMAX)
d2opt = np.load(f"d2opt_{NMAX}.npy")
EULER = 0.57721566490153286061
CB = 2 + EULER - math.log(4*math.pi)   # sum 1/|rho|^2 (simple zeros)

# arithmetic functions up to NMAX
mu = np.ones(NMAX+1, dtype=int); Om = np.zeros(NMAX+1, dtype=int)
sqfree = np.ones(NMAX+1, dtype=bool)
for p in range(2, NMAX+1):
    if Om[p] == 0:  # prime
        for q in range(p, NMAX+1, p):
            mu[q] *= -1
            m = q; 
            while m % p == 0: Om[q] += 1; m //= p
        for q in range(p*p, NMAX+1, p*p): sqfree[q] = False
mu[~sqfree] = 0; mu[0] = 0
lam = (-1)**Om; lam[0] = 0

def dist(a, N):
    """a = coefficients a_1..a_N with c = -a (f approximates chi)."""
    a = np.asarray(a[1:N+1], float)
    return 1 + 2*a@b[:N] + a@A[:N,:N]@a

def best_in_span(vecs, N):
    """min over span of the given coefficient vectors (each length N+1)."""
    U = np.array([v[1:N+1] for v in vecs], float).T
    G = U.T@A[:N,:N]@U; r = U.T@b[:N]
    beta = np.linalg.solve(G, -r)
    return 1 + r@beta, beta

def stacked(N, w1, w2, theta=1.0):
    """a = (lam*w1) * (mu(U) on U^2, weight w2), truncated at N; squares U^2 <= N^theta."""
    a = np.zeros(N+1)
    for U in range(1, int(math.isqrt(int(N**theta)))+1):
        if mu[U] == 0: continue
        q = U*U
        for m in range(1, N//q+1):
            a[q*m] += mu[U]*w2(q)*lam[m]*w1(m)
    return a

rows = []
k_all = np.arange(NMAX+1, dtype=float); k_all[0] = 1
for N in [50, 100, 200, 500, 1000, 2000, 5000]:
    L = math.log(N); x = np.log(k_all)/L
    lin = np.clip(1-x, 0, None)
    res = {}
    res["optimum (least squares)"] = d2opt[N-1]
    res["mu sharp"] = dist(mu, N)
    res["mu (1-x)  [BCF]"] = dist(mu*lin, N)
    res["mu (1-x)^2"] = dist(mu*lin**2, N)
    res["mu (1-x^2)"] = dist(mu*(1-x**2), N)
    for deg in [3, 6]:
        vecs = [mu*x**j for j in range(deg+1)]
        res[f"mu P(x), best deg {deg}"] = best_in_span(vecs, N)[0]
    res["lam (1-x)"] = dist(lam*lin, N)
    res["best a*lam*(1-x)"] = best_in_span([lam*lin], N)[0]
    w = lambda t: max(0.0, 1 - math.log(t)/L)
    res["stack: (lam w)*(muSq w)"] = dist(stacked(N, w, w), N)
    res["stack: (lam w)*(muSq), U^2<=N^0.5"] = dist(stacked(N, w, lambda t: 1.0, 0.5), N)
    # sizeless weight on level only
    best = 9
    for K in range(1, 12):
        v = mu*np.clip(1-Om/K, 0, None); v[0] = 0
        best = min(best, dist(v, N))
    res["mu (1-Omega/K), best K"] = best
    rows.append((N, res))

names = list(rows[0][1].keys())
print(f"Burnol constant C = 2+gamma-log(4pi) = {CB:.6f}")
print("values are dist^2 * log N  (Burnol/BCF predict -> C for optimum and BCF)")
print(f"{'choice':38s}" + "".join(f"{N:>9d}" for N, _ in rows))
for nm in names:
    print(f"{nm:38s}" + "".join(f"{r[nm]*math.log(N):9.4f}" for N, r in rows))
print("\nraw dist^2:")
for nm in names:
    print(f"{nm:38s}" + "".join(f"{r[nm]:9.5f}" for N, r in rows))

# sharp Mobius: exact lower bound (N+1) m_N^2 from sharp_moebius_error
print("\nsharp mu: (N+1) m_N^2 vs dist^2")
for N in [50,100,200,500,1000,2000,5000]:
    mN = sum(mu[k]/k for k in range(1, N+1))
    print(N, (N+1)*mN**2 + mN**2, dist(mu, N))
