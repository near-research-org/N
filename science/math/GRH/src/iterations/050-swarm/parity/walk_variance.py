"""Two-point correlations versus the walk L(N) = sum_{n<=N} lambda(n).

Checks, for X = 2*10^7:
 (a) the exact identity L(N)^2 = N + 2 sum_{h=1}^{N-1} A_h(N-h),
     A_h(M) = sum_{n<=M} lambda(n) lambda(n+h)   (all h at once, by FFT);
 (b) size of A_h(N-h) per shift, against sqrt(N-h) (square-root cancellation);
 (c) how the h-sum of A_h(N-h) cancels: partial sums over h <= K;
 (d) short-window variance V(H) = (1/X) sum_{x<X} (L(x+H)-L(x))^2 against H,
     and the exact identity V(H) X = H X + 2 sum_{h<H} sum_{i<H-h} (A_h(X+i) - A_h(i));
 (e) the Matomaki-Radziwill L1 quantity (1/X) sum_x |L(x+H)-L(x)| / H.
"""
import numpy as np

X = 20_000_000
HMAX = 200_000
N = X + HMAX + 2

# Omega(n) by prime-power slicing.
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(N ** 0.5) + 1):
    if sieve[p]:
        sieve[p * p::p] = False
primes = np.nonzero(sieve)[0]
omega = np.zeros(N + 1, dtype=np.int8)
for p in primes:
    q = int(p)
    while q <= N:
        omega[q::q] += 1
        q *= p
lam = np.where(omega % 2 == 0, 1, -1).astype(np.int64)
lam[0] = 0
L = np.cumsum(lam)                     # L[n] = sum_{m<=n} lambda(m)
print("L(10^k):", [int(L[10 ** k]) for k in range(1, 8)])

# (a)-(c): full autocorrelation of lambda on [1, X] by FFT.
v = lam[1:X + 1].astype(np.float64)
F = np.fft.rfft(v, 2 * X)
ac = np.fft.irfft(F * np.conj(F), 2 * X)[:X]
A = np.rint(ac).astype(np.int64)       # A[h] = sum_{n=1}^{X-h} lam(n) lam(n+h)
print("\n(a) identity L(X)^2 = X + 2 sum_h A_h(X-h):",
      int(L[X]) ** 2, "=", X + 2 * int(A[1:].sum()))

h = np.arange(1, X)
r = A[1:] / np.sqrt(X - h)
print("\n(b) A_h(X-h)/sqrt(X-h) over all shifts 1<=h<X:")
for lo, hi in [(1, 10), (10, 1000), (1000, 10 ** 5), (10 ** 5, 10 ** 6), (10 ** 6, X // 2), (X // 2, X)]:
    s = r[lo - 1:hi - 1]
    print(f"   h in [{lo},{hi}): mean {s.mean():+.4f}  rms {np.sqrt((s**2).mean()):.4f}  max|.| {np.abs(s).max():.2f}")
print("   first shifts A_h(X-h):", [int(a) for a in A[1:11]])
print("   fixed-h log saving test: A_1(M)/M at M = 10^5,10^6,10^7:",
      [float((lam[1:M + 1] * lam[2:M + 2]).sum() / M) for M in (10 ** 5, 10 ** 6, 10 ** 7)])

cs = np.cumsum(A[1:])
print("\n(c) partial sums P(K) = sum_{h<=K} A_h(X-h), against what RH needs (~X):")
for K in [10, 10 ** 3, 10 ** 5, 10 ** 6, 5 * 10 ** 6, 10 ** 7, X - 1]:
    print(f"   K={K:>9}:  P(K) = {int(cs[K - 1]):>14}   P(K)/X = {cs[K-1]/X:+.3f}"
          f"   sum_h<=K |A_h|/X = {np.abs(A[1:K+1]).sum()/X:.1f}")
print("   final: (L(X)^2 - X)/2 =", (int(L[X]) ** 2 - X) // 2,
      "; triangle-inequality budget sum|A_h| =", int(np.abs(A[1:]).sum()),
      f"~ X^{np.log(np.abs(A[1:]).sum())/np.log(X):.3f}")

# (d)-(e): short windows.
print("\n(d,e) short windows S_H(x) = L(x+H)-L(x), x = 0..X-1:")
print("    H      V(H)/H    E|S_H|/H   sqrt(2/(pi H))")
for H in [1, 2, 3, 5, 10, 30, 100, 300, 1000, 3000, 10 ** 4, 3 * 10 ** 4, 10 ** 5, 2 * 10 ** 5]:
    S = (L[H:X + H] - L[0:X]).astype(np.float64)
    print(f"  {H:>7}  {np.mean(S*S)/H:8.4f}  {np.mean(np.abs(S))/H:9.5f}   {np.sqrt(2/(np.pi*H)):9.5f}")

# exact variance identity for small H, with A_h on prefixes computed directly
for H in [2, 5, 10]:
    S = (L[H:X + H] - L[0:X]).astype(np.int64)
    lhs = int((S * S).sum())
    rhs = H * X
    for hh in range(1, H):
        prod = np.concatenate(([0], np.cumsum(lam[1:N - hh] * lam[1 + hh:N])))  # prod[M] = A_h(M)
        for i in range(0, H - hh):
            rhs += 2 * int(prod[X + i] - prod[i])
    print(f"   variance identity H={H}: {lhs} = {rhs}  ({lhs == rhs})")
