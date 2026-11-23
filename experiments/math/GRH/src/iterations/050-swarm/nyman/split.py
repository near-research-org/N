"""Where does the error live?  Exact decomposition (from fract_comp_eq_drift_sub_fold):
 ||chi - f_a||^2 = D^2 + int_1^inf (1 + D y - W(y))^2 dy / y^2,
 D = sum a_k/k, W = walk of the fold of a truncated at N.  Split the integral at y = N+1.
Cross-checks the Gram-matrix value."""
import numpy as np, math
NMAX = 5000
A = np.load(f"A_{NMAX}.npy")
from gram import bvec
b = bvec(NMAX)
mu = np.ones(NMAX+1, dtype=int); sqf = np.ones(NMAX+1, bool); isp = np.ones(NMAX+1,bool)
for p in range(2, NMAX+1):
    if isp[p]:
        isp[2*p::p] = False
        mu[p::p] *= -1; sqf[p*p::p*p] = False
mu[~sqf] = 0; mu[0] = 0
def split(a, N, Y):
    a = np.asarray(a, float).copy(); a[N+1:] = 0
    D = sum(a[k]/k for k in range(1, N+1))
    F = np.zeros(Y+1)
    for d in range(1, N+1):
        if a[d] != 0: F[d::d] += a[d]
    W = np.cumsum(F)            # W[n] = fold walk at n
    n = np.arange(1, Y); c = 1 - W[1:Y]
    # exact: int_n^{n+1} (c + D y)^2 / y^2 dy = c^2 (1/n - 1/(n+1)) + 2 c D log((n+1)/n) + D^2
    seg = c*c*(1/n - 1/(n+1)) + 2*c*D*np.log1p(1/n) + D*D
    chain = seg[:N].sum()                   # y in [1, N+1)
    beyond = seg[N:].sum()                  # y in [N+1, Y)
    g = 1 + D*np.arange(Y//2, Y) - W[Y//2:Y]
    tail = np.mean(g*g)/Y
    gram = 1 + 2*a[1:N+1]@b[:N] + a[1:N+1]@A[:N,:N]@a[1:N+1]
    return D, D*D, chain, beyond + tail, D*D + chain + beyond + tail, gram
print(f"{'choice':10s} {'N':>5s} {'D':>9s} {'D^2':>9s} {'chain[1,N]':>11s} {'beyond N':>10s} {'total':>9s} {'Gram':>9s}")
for N in [100, 1000]:
    Y = 2_000_000
    k = np.arange(NMAX+1, dtype=float); k[0] = 1; x = np.log(k)/math.log(N)
    aopt = np.zeros(NMAX+1); aopt[1:N+1] = -np.linalg.solve(A[:N,:N], b[:N])
    for name, a in [("mu sharp", mu*1.0), ("BCF 1-x", mu*np.clip(1-x,0,None)),
                    ("1-x^2", mu*np.clip(1-x*x,0,None)), ("optimum", aopt)]:
        r = split(a, N, Y)
        print(f"{name:10s} {N:5d} " + " ".join(f"{v:9.5f}" for v in r))
