"""Where the M/S anticorrelation comes from, at the worst split (r*, m*), all characters mod q.

Compares four coefficient choices for the long detector, against the same plain detector S:
  mu       : M = N1^-1/2 sum mu(n) chi(n)                    (the real Moebius detector)
  rsign    : fixed random signs on the squarefree n (same support, not multiplicative)
  liouv    : Liouville lambda(n) (multiplicative, like mu but not squarefree-supported)
  one      : plain 1 on (N1, 2N1]  (same Euler direction as S: should correlate POSITIVELY)
Reports the tail ratio joint/independence, mixed moments E|M|^2k|S|^2k / (E|M|^2k E|S|^2k),
and the correlation of log|M|^2, log|S|^2 with the small-prime Euler proxy P = Re sum_{p<=y} chi(p)/p^(1/2).

Usage: python analyze.py q [q ...]
"""
import sys
import numpy as np
from joint import index_table, mobius, detector, RSTAR, MSTAR, DELTA


def tail_curve(a, b, ps):
    Nf = len(a)
    out = []
    for p in ps:
        A = a >= np.quantile(a, 1 - p)
        B = b >= np.quantile(b, 1 - p)
        out.append(((A & B).sum(), A.sum() * B.sum() / Nf))
    return out


def run(q, rng):
    g, ind = index_table(q)
    N1, N2 = int(round(q ** RSTAR)), int(round(q ** MSTAR))
    mu, primes = mobius(2 * N1 + 2)
    lam = np.ones(2 * N1 + 3, dtype=np.int8)
    # Liouville: lambda = (-1)^Omega via sieve on prime powers
    for p in primes:
        pk = p
        while pk < len(lam):
            lam[pk::pk] *= -1
            pk *= p
    rs = (rng.integers(0, 2, len(mu)) * 2 - 1).astype(np.int8) * (mu != 0)
    one = np.ones_like(mu)
    S = detector(q, ind, one, N2)[1:]
    b = np.abs(S) ** 2
    # small-prime Euler proxy P(chi_j) = Re sum_{p<=y} chi_j(p) p^-1/2, chi_j(p) = e(-j ind(p)/(q-1)) (fft sign)
    y = N2
    ps_ = primes[primes <= y]
    Ap = np.bincount(ind[ps_], weights=ps_ ** -0.5, minlength=q - 1)
    P = np.fft.fft(Ap).real[1:]
    print(f"\n==== q={q}: worst split N1={N1}, N2={N2}; Euler proxy over p <= {y}")
    print(f"  corr(log|S|^2, P) = {np.corrcoef(np.log(b + 1e-12), P)[0,1]:+.3f}")
    ps = [0.3, 0.1, 0.03, 0.01, 0.003, 0.001, 3e-4]
    print("  coeff | corr(log|M|^2,P) | Spearman(|M|^2,|S|^2) | joint/indep at p = " + ", ".join(f"{p:g}" for p in ps))
    rows = {}
    for name, coef in [("mu", mu), ("rsign", rs), ("liouv", lam), ("one", one)]:
        M = detector(q, ind, coef, N1)[1:]
        a = np.abs(M) ** 2
        ra, rb = np.argsort(np.argsort(a)), np.argsort(np.argsort(b))
        sp = np.corrcoef(ra, rb)[0, 1]
        cP = np.corrcoef(np.log(a + 1e-12), P)[0, 1]
        tc = tail_curve(a, b, ps)
        print(f"  {name:6s}| {cP:+.3f} | {sp:+.4f} | " +
              ", ".join(f"{J}/{e:.3g}={J/e:.2f}" if e >= 3 else f"{J}/{e:.2g}" for J, e in tc))
        mm = []
        for k in (1, 2, 3):
            mm.append((a ** k * b ** k).mean() / ((a ** k).mean() * (b ** k).mean()))
        print(f"        mixed moments E|M|^2k|S|^2k/(E|M|^2k E|S|^2k), k=1,2,3: " + ", ".join(f"{v:.3f}" for v in mm))
        rows[name] = (a, M)
    a, M = rows["mu"]
    # conditional view at the zero-detection thresholds
    V1, V2 = N1 ** DELTA, N2 ** DELTA
    Sbig = b >= V2
    print(f"  worst-split thresholds V1=N1^delta={V1:.1f}, V2=N2^delta={V2:.2f}:  #|S|^2>=V2 = {Sbig.sum()}"
          f" (log_q = {np.log(max(Sbig.sum(),1))/np.log(q):.3f}; 4th-moment bound log_q = {np.log((b*b).sum()/V2**2)/np.log(q):.3f})")
    print(f"     on that set: mean|M|^2 = {a[Sbig].mean():.3f} (all: {a.mean():.3f}), max|M|^2 = {a[Sbig].max():.2f} (all: {a.max():.2f}),"
          f" mean P = {P[Sbig].mean():+.2f} (all: {P.mean():+.3f}, sd {P.std():.2f})")
    Mbig = a >= np.quantile(a, 1 - 1e-3)
    print(f"     top 0.1% of |M|^2: mean P = {P[Mbig].mean():+.2f}, mean|S|^2 = {b[Mbig].mean():.3f};"
          f"  top 0.1% of |S|^2: mean P = {P[b >= np.quantile(b, 1-1e-3)].mean():+.2f}, mean|M|^2 = {a[b >= np.quantile(b, 1-1e-3)].mean():.3f}")
    # |M S|: the product polynomial has coefficients c(n) = sum_{ab=n} mu(a)
    prod = a * b
    print(f"  product: E|MS|^2 = {prod.mean():.4f}; max|MS|^2 = {prod.max():.2f}; max(|M|^2)*max(|S|^2) = {a.max()*b.max():.1f};"
          f" shuffled max|MS|^2 = {(a*b[rng.permutation(len(b))]).max():.2f}")


if __name__ == "__main__":
    rng = np.random.default_rng(7)
    for q in [int(x) for x in sys.argv[1:]] or [100003, 1000003]:
        run(q, rng)
