"""Controls for seethrough.py: is the gain from (lam-mu)Q(x) arithmetic, or just 4 more dof?"""
import numpy as np, math
exec(open("seethrough.py").read().split("# regress")[0].split("kk = np.arange")[0])
kk = np.arange(NMAX+1, dtype=float); kk[0]=1
rng = np.random.default_rng(1)
nsfmask = (~sqf).astype(float); nsfmask[0]=0
print(f"{'N':>5} {'muP6':>8} {'muP10':>8} {'+(lam-mu)Q3':>12} {'+randNSF Q3':>12} {'+rand all Q3':>13} {'+mu(k/4)Q3':>11} {'opt':>8}")
for N in [200, 1000, 5000]:
    L = math.log(N); x = np.log(kk)/L
    base = [mu*x**j for j in range(7)]
    r = lambda vecs: span(base+vecs, N)[0]*L
    out = [span(base, N)[0]*L, span([mu*x**j for j in range(11)], N)[0]*L,
           r([(lam-mu)*x**j for j in range(4)])]
    vals = []
    for t in range(5):
        s = rng.choice([-1.0, 1.0], NMAX+1)*nsfmask
        vals.append(r([s*x**j for j in range(4)]))
    out.append(np.mean(vals))
    vals = []
    for t in range(5):
        s = rng.choice([-1.0, 1.0], NMAX+1); s[0]=0
        vals.append(r([s*x**j for j in range(4)]))
    out.append(np.mean(vals))
    f4 = np.zeros(NMAX+1); f4[4::4] = mu[1:NMAX//4+1]   # mu(k/4) on multiples of 4: (1+c 4^-s)M(s)
    out.append(r([f4*x**j for j in range(4)]))
    out.append(d2opt[N-1]*L)
    print(f"{N:5d}" + "".join(f"{v:>10.4f}" for v in out))
