"""Joint large values of the Moebius detector M and the plain detector S over all
Dirichlet characters mod a prime q (exact tables via a primitive root, one FFT per detector).

  M(chi) = N1^(-1/2) sum_{N1<n<=2N1} mu(n) chi(n),   S(chi) = N2^(-1/2) sum_{N2<n<=2N2} chi(n)
  N1 = q^r, N2 = q^m, family = the q-2 nonprincipal characters, U = q.

Usage: python joint.py q [q ...]      (prints tables; saves npz of |M|^2,|S|^2 at the worst split)
"""
import sys, time
import numpy as np

DELTA, RSTAR, MSTAR = 0.38858, 0.71563, 0.40859   # critical class and worst split (worstsplit.py)


def factor(n):
    f, p = [], 2
    while p * p <= n:
        if n % p == 0:
            f.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        f.append(n)
    return f


def primroot(q):
    fs = factor(q - 1)
    for g in range(2, q):
        if all(pow(g, (q - 1) // p, q) != 1 for p in fs):
            return g


def index_table(q):
    """ind[a] = k with g^k = a (mod q), for a = 1..q-1."""
    g = primroot(q)
    B = 1 << 12
    base = np.empty(B, dtype=np.int64)
    x = 1
    for i in range(B):
        base[i] = x
        x = x * g % q
    GB = x  # g^B
    nblk = (q - 1 + B - 1) // B
    mult = np.empty(nblk, dtype=np.int64)
    y = 1
    for j in range(nblk):
        mult[j] = y
        y = y * GB % q
    pw = (mult[:, None] * base[None, :] % q).ravel()[: q - 1]
    ind = np.zeros(q, dtype=np.int64)
    ind[pw] = np.arange(q - 1)
    return g, ind


def mobius(n):
    mu = np.ones(n + 1, dtype=np.int8)
    mu[0] = 0
    is_p = np.ones(n + 1, dtype=bool)
    is_p[:2] = False
    for p in range(2, int(n ** 0.5) + 1):
        if is_p[p]:
            is_p[p * p :: p] = False
    primes = np.nonzero(is_p)[0]
    for p in primes:
        mu[p::p] *= -1
        mu[p * p :: p * p] = 0
    return mu, primes


def detector(q, ind, coef, N):
    """Values over all characters chi_j (j = 0..q-2) of N^(-1/2) sum_{N<n<=2N} coef(n) chi_j(n)."""
    n = np.arange(N + 1, 2 * N + 1)
    c = coef[n].astype(float)
    keep = n % q != 0
    A = np.bincount(ind[n[keep] % q], weights=c[keep], minlength=q - 1)
    return np.fft.fft(A) / np.sqrt(N)


def tails(a, b, levels):
    """For marginal quantile level p: joint count vs independence N p^2."""
    out = []
    Nf = len(a)
    for p in levels:
        ta, tb = np.quantile(a, 1 - p), np.quantile(b, 1 - p)
        ca, cb = (a >= ta).sum(), (b >= tb).sum()
        J = ((a >= ta) & (b >= tb)).sum()
        out.append((p, ca, cb, J, ca * cb / Nf))
    return out


def run(q, splits, rng):
    t0 = time.time()
    g, ind = index_table(q)
    Nmax = max(int(round(q ** max(r, m))) for r, m in splits)
    mu, primes = mobius(2 * Nmax + 2)
    one = np.ones_like(mu)
    print(f"\n==== q = {q}  (g = {g}, family = {q-2} nonprincipal characters; setup {time.time()-t0:.1f}s)")
    saved = None
    for r, m in splits:
        N1, N2 = int(round(q ** r)), int(round(q ** m))
        M = detector(q, ind, mu, N1)[1:]
        S = detector(q, ind, one, N2)[1:]
        a, b = np.abs(M) ** 2, np.abs(S) ** 2
        Nf = len(a)
        EM, ES, ES4, EMS = a.mean(), b.mean(), (b * b).mean(), (a * b).mean()
        perm = rng.permutation(Nf)
        ra, rb = np.argsort(np.argsort(a)), np.argsort(np.argsort(b))
        spear = np.corrcoef(ra, rb)[0, 1]
        print(f"-- r={r:.4f} m={m:.4f} (t=r+m={r+m:.3f}): N1={N1}, N2={N2}")
        print(f"   E|M|^2={EM:.4f}  E|S|^2={ES:.4f}  E|S|^4={ES4:.4f}  "
              f"E|M|^2|S|^2/(E|M|^2 E|S|^2) = {EMS/(EM*ES):.4f}  (shuffled: {(a*b[perm]).mean()/(EM*ES):.4f})  "
              f"Spearman={spear:+.4f}  max|M|^2={a.max():.2f}  max|S|^2={b.max():.2f}")
        print("   quantile p | #M | #S | joint | indep N p^2 | joint/indep")
        for p, ca, cb, J, ind_ in tails(a, b, [1e-1, 1e-2, 1e-3, 1e-4]):
            if ind_ * 10 < 1 and J == 0:
                print(f"   {p:8.0e} | {ca} | {cb} | {J} | {ind_:.3g} | (too few)")
            else:
                print(f"   {p:8.0e} | {ca} | {cb} | {J} | {ind_:.3g} | {J/ind_ if ind_>0 else float('nan'):.3f}")
        # scaled zero-detection thresholds V1 = q^(th r), V2 = q^(th m)
        print("   theta | V1 | V2 | #M>=V1 | #S>=V2 | joint | indep | min(moment bounds) | #|MS|^2>=V1V2 | sum of #M,#S")
        for th in [0.05, 0.1, 0.15, 0.2, 0.25, 0.3, DELTA]:
            V1, V2 = q ** (th * r), q ** (th * m)
            A_, B_ = a >= V1, b >= V2
            J = (A_ & B_).sum()
            mb = min(a.sum() / V1, (b * b).sum() / V2 ** 2)
            prod = (a * b >= V1 * V2).sum()
            print(f"   {th:.3f} | {V1:.2f} | {V2:.2f} | {A_.sum()} | {B_.sum()} | {J} | {A_.sum()*B_.sum()/Nf:.3g} | {mb:.4g} | {prod} | {A_.sum()+B_.sum()}")
        if abs(r - RSTAR) < 1e-9:
            saved = (a, b, M, S)
    print(f"   [q={q} done in {time.time()-t0:.1f}s]")
    return g, ind, primes, saved


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    qs = [int(x) for x in sys.argv[1:]] or [10007, 100003, 1000003]
    t = RSTAR + MSTAR
    splits = [(RSTAR, MSTAR), (t - 0.5, 0.5), (0.9, t - 0.9), (2 / 3, 1 / 3), (1.0, 0.5)]
    for q in qs:
        g, ind, primes, saved = run(q, splits, rng)
        a, b, M, S = saved
        np.savez_compressed(f"worst_{q}.npz", a=a.astype(np.float32), b=b.astype(np.float32))
