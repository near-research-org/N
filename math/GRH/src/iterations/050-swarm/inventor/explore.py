# Constructs 2-6 numerics: rotations, half-glyph walks, class dilation, entropy, root tracking.
import numpy as np, time, sys, math
from scipy.special import gamma as Gamma
from common import primes_upto
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7
t0 = time.time()
P = primes_upto(N)
om = np.zeros(N+1, np.int8)      # Omega
omA = np.zeros(N+1, np.int8)     # glyph count over odd-index primes p_1=2, p_3=5, p_5=11, ...
om3 = np.zeros(N+1, np.int8)     # glyph count over primes = 3 mod 4
rng = np.random.default_rng(1)
rnd = rng.random(len(P)) < 0.5
omR = np.zeros(N+1, np.int8)     # glyph count over a random half of the primes
for i, p in enumerate(P):
    p = int(p); pk = p
    while pk <= N:
        om[pk::pk] += 1
        if i % 2 == 0: omA[pk::pk] += 1
        if p % 4 == 3: om3[pk::pk] += 1
        if rnd[i]: omR[pk::pk] += 1
        pk *= p
print("sieve", round(time.time()-t0,1), "s", flush=True)
sgn = lambda a: (1 - 2*(a & 1)).astype(np.int8)
lam = sgn(om); lam[0] = 0
L = np.cumsum(lam, dtype=np.int64)
cps = [10**k for k in range(3, 20) if 10**k <= N]
if N not in cps: cps.append(N)

print("\n== C2 rotations: P_N(w) = sum z^Omega at roots of unity vs Selberg-Delange N (log N)^(w-1) G(w)/Gamma(w)")
def G(z):
    pp = P[P < 10**6].astype(float)
    return np.exp(np.sum(-np.log(1 - z/pp) + z*np.log(1 - 1/pp)))
for k in (2, 3, 4, 6):
    w = np.exp(2j*np.pi/k)
    for n in cps[-3:]:
        PN = np.sum(w ** om[1:n+1].astype(float))
        main = n*np.log(n)**(w-1)*G(w)/Gamma(w)
        print(f"  k={k} N={n:>10}: |P_N(w)|={abs(PN):12.1f}  |main|={abs(main):12.1f}  P/main={PN/main:.3f}"
              f"  |P|/sqrtN={abs(PN)/np.sqrt(n):9.2f}")
    # level mod k counts
    n = cps[-1]; cnt = np.bincount((om[1:n+1] % k).astype(np.int64), minlength=k)
    print(f"  k={k}: counts of Omega mod k minus N/k at N={n}:", (cnt - n/k).round(1), " scale N/(log N)^(1-cos(2pi/k)) =",
          round(n/np.log(n)**(1-np.cos(2*np.pi/k)),1))

print("\n== C4 half-glyph walks W_S(N) = sum (-1)^{Omega_S(n)}")
for name, a in (("primes=3mod4", om3), ("odd-index primes", omA), ("random half", omR)):
    W = np.cumsum(sgn(a[1:]).astype(np.int64))
    xs = np.unique(np.geomspace(100, N, 400).astype(np.int64))
    r = W[xs-1] / np.sqrt(xs)
    print(f"  {name:18s}: W(N)/sqrtN at N=10^k:", [float(round(W[c-1]/np.sqrt(c),3)) for c in cps],
          f" max|W|/sqrtx over x in[100,N]: {np.max(abs(r)):.3f}, max|W| = {np.max(abs(W[:])) }")
r = L[xs]/np.sqrt(xs); print(f"  {'lambda (all)':18s}: L(N)/sqrtN:", [float(round(L[c]/np.sqrt(c),3)) for c in cps], f" max|L|/sqrtx: {np.max(abs(r)):.3f}")
# exact: for S = primes 3 mod 4 the half-direction is chi_4 of the odd part
n = min(N, 10**6); m = np.arange(1, n+1); odd = m.copy()
while True:
    e = odd % 2 == 0
    if not e.any(): break
    odd[e] //= 2
chi = np.where(odd % 4 == 1, 1, -1)
print("  check (-1)^{Omega_3mod4(n)} == chi4(odd part of n) for n<=", n, ":", bool(np.all(chi == sgn(om3[1:n+1]))))

print("\n== C3 class dilation: sum_{d<=N squarefree} L(N/d) == 1")
sqf = np.ones(N+1, bool); sqf[0] = False
for p in P:
    p = int(p)
    if p*p > N: break
    sqf[p*p::p*p] = False
ok = True
for n in list(range(1, 3000)) + list(rng.integers(1, N, 30)) + [N]:
    d = np.nonzero(sqf[1:n+1])[0] + 1
    if int(np.sum(L[n // d])) != 1: ok = False; print("FAIL", n)
print("  holds at 3029 cutoffs:", ok)
# mirror split of the class dilation at U = floor(sqrt N): short = sum_{d<=U} |mu(d)| L(N/d)
Q = np.cumsum(sqf.astype(np.int64))
lamf = lam.astype(float)
for n in cps[-3:]:
    U = math.isqrt(n); d = np.arange(1, U+1)
    short = int(np.sum(sqf[1:U+1] * L[n // d]))
    longarm = int(np.sum(lam[1:U+1].astype(np.int64) * Q[n // d]))
    sq = int(Q[U] * L[U])
    print(f"  N={n}: short={short}  long={longarm}  -Q(U)L(U)={-sq}  sum={short+longarm-sq}  (each / N^(3/4): {short/n**.75:.3f} {longarm/n**.75:.3f} {-sq/n**.75:.3f})")

print("\n== C5 block entropy of directions (bits per step), N =", N)
b = (lam[1:] < 0).astype(np.int64)
for k in (1, 2, 4, 8, 12, 16, 20):
    code = np.zeros(len(b)-k+1, np.int64)
    for j in range(k): code = code*2 + b[j:len(b)-k+1+j]
    c = np.bincount(code, minlength=2**k).astype(float); pr = c[c > 0]/c.sum()
    H = -np.sum(pr*np.log2(pr))
    print(f"  k={k:2d}: H_k/k = {H/k:.6f}   patterns seen {np.count_nonzero(c)}/{2**k}   finite-sample cap log2(n)/k={np.log2(len(code))/k:.3f}")
print("done", round(time.time()-t0,1), "s")
