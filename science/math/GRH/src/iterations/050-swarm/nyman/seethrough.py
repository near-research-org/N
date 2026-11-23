"""Does a see-through (Liouville / squares) component improve the Mobius mollifier
at fixed N?  Compare spans: mu*P(x) vs mu*P(x) + (lam-mu)*Q(x) vs optimum."""
import numpy as np, math
from gram import bvec
NMAX = 5000
A = np.load(f"A_{NMAX}.npy"); b = bvec(NMAX); d2opt = np.load(f"d2opt_{NMAX}.npy")
mu = np.ones(NMAX+1, dtype=int); Om = np.zeros(NMAX+1, dtype=int); sqf = np.ones(NMAX+1, bool)
for p in range(2, NMAX+1):
    if Om[p]==0:
        for q in range(p, NMAX+1, p):
            mu[q]*=-1; m=q
            while m%p==0: Om[q]+=1; m//=p
        for q in range(p*p, NMAX+1, p*p): sqf[q]=False
mu[~sqf]=0; mu[0]=0
lam = (-1.0)**Om; lam[0]=0
def span(vecs, N):
    U = np.array([v[1:N+1] for v in vecs], float).T
    G = U.T@A[:N,:N]@U; r = U.T@b[:N]
    beta = np.linalg.lstsq(G, -r, rcond=None)[0]
    return 1 + r@beta, beta
# p^2-part features: f_p(k) = mu(k/p^2) if p^2 | k and p does not divide k/p^2
def fp(p):
    f = np.zeros(NMAX+1)
    for m in range(1, NMAX//(p*p)+1):
        if m % p: f[p*p*m] = mu[m]
    return f
kk = np.arange(NMAX+1, dtype=float); kk[0]=1
print(f"{'N':>5} {'opt':>8} {'muP6':>8} {'muP6+(lam-mu)Q3':>16} {'muP6+f2,f3,f5 Q3':>18} {'gap closed lam':>15} {'gap closed f_p':>15}  (dist^2 * log N)")
for N in [100, 200, 500, 1000, 2000, 5000]:
    L = math.log(N); x = np.log(kk)/L
    base = [mu*x**j for j in range(7)]
    d0 = span(base, N)[0]
    d1, beta = span(base + [(lam-mu)*x**j for j in range(4)], N)
    fps = [fp(2), fp(3), fp(5)]
    d2 = span(base + [f*x**j for f in fps for j in range(4)], N)[0]
    o = d2opt[N-1]
    print(f"{N:5d} {o*L:8.4f} {d0*L:8.4f} {d1*L:16.4f} {d2*L:18.4f} {(d0-d1)/(d0-o):15.3f} {(d0-d2)/(d0-o):15.3f}")
# regress the optimal non-squarefree coefficients on f_2, f_3 at N=1000
N = 1000
a = -np.linalg.solve(A[:N,:N], b[:N]); a = np.concatenate([[0], a])
for p in [2,3,5]:
    f = fp(p)[:N+1]; msk = f != 0
    print(f"p={p}: optimal a_k / mu(k/p^2) on k=p^2 m, p∤m: mean {np.mean(a[msk]/f[msk]):.4f} sd {np.std(a[msk]/f[msk]):.4f}  (n={msk.sum()})")
nsf = (~sqf[:N+1]); nsf[0]=False
cov = np.zeros(N+1, bool)
for p in [2,3,5]: cov |= fp(p)[:N+1] != 0
print("share of non-squarefree optimal energy on k=p^2 m (p<=5, p∤m):", (a[cov]**2).sum()/(a[nsf]**2).sum())
