"""Shape of the least-squares optimal coefficients vs mu(k) V(log k / log N)."""
import numpy as np, math
from gram import bvec
exec(open("coeffs.py").read().split("def dist")[0].split("d2opt =")[0])  # A, b
NMAX=5000
mu = np.ones(NMAX+1, dtype=int); Om = np.zeros(NMAX+1, dtype=int); sqf = np.ones(NMAX+1, bool)
for p in range(2, NMAX+1):
    if Om[p]==0:
        for q in range(p, NMAX+1, p):
            mu[q]*=-1; m=q
            while m%p==0: Om[q]+=1; m//=p
        for q in range(p*p, NMAX+1, p*p): sqf[q]=False
mu[~sqf]=0; mu[0]=0
for N in [200, 1000, 5000]:
    a = -np.linalg.solve(A[:N,:N], b[:N])   # a = -c_opt
    k = np.arange(1, N+1); x = np.log(k)/math.log(N)
    sf = sqf[1:N+1]
    ratio = a[sf]/mu[1:N+1][sf]
    nsf = np.abs(a[~sf])
    print(f"N={N}: |a| on squarefree mean {np.abs(a[sf]).mean():.4f}, on non-squarefree mean {nsf.mean():.4f}, max {nsf.max():.4f}")
    print("  share of a^2 on non-squarefree k:", (a[~sf]**2).sum()/(a**2).sum())
    # binned V(x) = a/mu on squarefree
    bins = np.linspace(0,1,11)
    idx = np.digitize(x[sf], bins)-1
    V = [ratio[idx==i].mean() if (idx==i).any() else np.nan for i in range(10)]
    sd = [ratio[idx==i].std() if (idx==i).any() else np.nan for i in range(10)]
    print("  V(x) bins :", " ".join(f"{v:6.3f}" for v in V))
    print("  spread    :", " ".join(f"{v:6.3f}" for v in sd))
    print("  first a_k :", " ".join(f"{a[i]:.3f}" for i in range(12)))
