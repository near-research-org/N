"""First page of the prime-birth computation, checked on the tables (N = 1e7).

Notation: sigma = 1/2 + 1/q,  J(y) = int_1^y M(x) x^{-sigma-1} dx  (= J q (log y)),
          M_S = tally of the birth set S,  I_S(y) = int_1^y M_S(x) x^{-sigma-1} dx (= tallyHorizon).

(1) sqrt-renewal identity (exact, births of the primes in (sqrt X, X]):
        J(X) = I_{p<=sqrt X}(X) - 2 * sum_{sqrt X < p <= X} p^{-sigma} J(X/p)
    and the size of the two pieces (ill-conditioning).
(2) total Euler damping  prod_{p<=X} (1 - p^{-sigma})^2 * I_empty(X).
(3) renormalised Euler product:  -1/zeta(sigma) = lim exp(li(T^{1-sigma})) * prod_{p<=T} (1 - p^{-sigma}).
(4) "ghost-birth" probe.  For sqrt x <= T <= x let
        G_T(x) = M(x) + 2 * [ sum_{T<p<=x} M(x/p) - int_T^x M(x/u) du/log u ]
    (primes <= T born, primes in (T, x] replaced by their PNT density).  First-page prediction from
    the explicit formula:  M(x) - G_T(x) = -2 log(1 - delta) * M(x) * (1 + O(1/log x)),  T = x^{1-delta}:
    the error of the probe is a fixed multiple of the signal, i.e. zero power gain.
(5) inert-first births through Q(omega):  M(x) = sum_{n<=x, floor(x/n) = 1 mod 3} c_K(n),
    c_K(n) = sum_{N(a) = n} mu_K(a)  (Dirichlet series 1/zeta_K, K = Q(sqrt(-3))).

    n/experiments/math/rh-search/.venv/bin/python n/experiments/math/rh-search/numerics/gen/sieve-births/births_first_page.py
"""
import sys

import mpmath
import numpy as np
from scipy.special import expi

sys.path.insert(0, "n/experiments/math/rh-search/numerics")
from common import tables  # noqa: E402

N = 10 ** 7
mu, M, primes = tables(N)
nn = np.arange(N + 1, dtype=np.float64)
nn[0] = 1.0


def li(u):
    return expi(np.log(u))


def section(title):
    print("\n" + "=" * 100)
    print(title)
    print("=" * 100)


for q in (3, 5):
    sigma = 0.5 + 1.0 / q
    w = nn ** (-sigma)
    F = np.cumsum(mu * w)          # F[n] = sum_{k<=n} mu(k) k^-sigma
    limit = float(1 / (sigma * mpmath.zeta(sigma)))

    def J(y, idx):
        """J at real y >= 1 with idx = floor(y)."""
        return (F[idx] - M[idx] * y ** (-sigma)) / sigma

    section(f"(1) sqrt-renewal identity, q = {q}, sigma = {sigma:.5f}, forced limit {limit:+.6f}")
    print("        X        J(X)   I_sqrt(X)   -2*sum_p p^-s J(X/p)   identity residual   X^((1-s)/2)/log X")
    for X in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
        r = int(np.sqrt(X))
        arrow = np.ones(X + 1, dtype=np.int8)
        arrow[0] = 0
        for p in primes[primes <= r]:
            p = int(p)
            arrow[p::p] *= -1
            arrow[p * p::p * p] = 0
        MS = np.cumsum(arrow, dtype=np.int64)
        IS = (np.sum(arrow[1:] * w[1:X + 1]) - MS[X] * X ** (-sigma)) / sigma
        pl = primes[(primes > r) & (primes <= X)]
        idx = X // pl
        tail = -2.0 * np.sum(pl ** (-sigma) * J(X / pl, idx))
        JX = J(float(X), X)
        print(f"  {X:>9d}  {JX:+.6f}  {IS:+11.4f}  {tail:+21.4f}  {JX - IS - tail:+18.2e}  "
              f"{X ** ((1 - sigma) / 2) / np.log(X):>18.4f}")

    section(f"(2) total Euler damping, q = {q}")
    for X in (10 ** 2, 10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
        pl = primes[primes <= X]
        logdamp = 2.0 * np.sum(np.log1p(-pl ** (-sigma)))
        I0 = (np.sum(w[1:X + 1]) - X * X ** (-sigma)) / sigma
        print(f"  X = 1e{len(str(X)) - 1}:  prod (1-p^-s)^2 = exp({logdamp:+9.3f}),  I_empty(X) = {I0:10.3f},"
              f"  damped part = {np.exp(logdamp) * I0:.3e}   (J(X) = {J(float(X), X):+.6f})")

    section(f"(3) renormalised Euler product at sigma = {sigma:.5f}:  target -1/zeta(sigma) = "
            f"{float(-1 / mpmath.zeta(sigma)):.8f}")
    for T in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
        pl = primes[primes <= T]
        val = np.exp(li(T ** (1 - sigma)) + np.sum(np.log1p(-pl ** (-sigma))))
        target = float(-1 / mpmath.zeta(sigma))
        print(f"  T = 1e{len(str(T)) - 1}:  exp(li(T^(1-s))) prod_(p<=T)(1-p^-s) = {val:.8f}   rel.dev = "
              f"{val / target - 1:+.3e}   rel.dev * T^(s-1/2) * log T = "
              f"{(val / target - 1) * T ** (sigma - 0.5) * np.log(T):+.3f}")

section("(4) ghost-birth probe: Err(x) = M(x) - G_T(x) = -2 [ sum_{T<p<=x} M(x/p) - int_T^x M(x/u) du/log u ]")
deltas = [0.05, 0.1, 0.2, 0.3, 1 - np.exp(-0.5), 0.5]
xs = np.unique(np.round(np.exp(np.linspace(np.log(2e5), np.log(N), 500))).astype(np.int64))
rows = {d: [] for d in deltas}
sharp = {d: [] for d in deltas}
for x in xs:
    x = int(x)
    pl = primes[primes <= x]
    Mv = M[x // pl].astype(np.float64)
    csum = np.concatenate(([0.0], np.cumsum(Mv)))          # csum[k] = sum over first k primes
    for d in deltas:
        T = x ** (1 - d)
        k0 = int(np.searchsorted(pl, T, side="right"))      # primes > T start at k0
        Sp = csum[-1] - csum[k0]
        mmax = int(x // T) + 1
        m = np.arange(1, mmax + 1, dtype=np.float64)
        a = np.maximum(x / (m + 1), T)
        b = np.minimum(x / m, float(x))
        ok = b > a
        Ic = float(np.sum(M[1:mmax + 1][ok] * (li(b[ok]) - li(a[ok]))))
        rows[d].append(-2.0 * (Sp - Ic))
        sharp[d].append(-2.0 * Sp)
Mx = M[xs].astype(np.float64)
sq = np.sqrt(xs.astype(np.float64))
lg = np.log(xs.astype(np.float64))
print(f"  {len(xs)} values of x in [2e5, 1e7];  rms M(x)/sqrt(x) = {np.sqrt(np.mean((Mx / sq) ** 2)):.4f}")
print("  fit  Err/sqrt(x) = a * M(x)/sqrt(x) + b / log x   (least squares)")
print("   delta   predicted a = -2 log(1-delta)   fitted a   fitted b   corr(Err, M)   rms Err/sqrt(x)"
      "   rms sharp-truncation error/sqrt(x)")
for d in deltas:
    E = np.array(rows[d])
    A = np.column_stack([Mx / sq, 1.0 / lg])
    coef, *_ = np.linalg.lstsq(A, E / sq, rcond=None)
    corr = np.corrcoef(E / sq, Mx / sq)[0, 1]
    print(f"  {d:6.4f}  {-2 * np.log(1 - d):>27.4f}  {coef[0]:>9.4f}  {coef[1]:>9.4f}  {corr:>13.4f}  "
          f"{np.sqrt(np.mean((E / sq) ** 2)):>15.4f}  {np.sqrt(np.mean((np.array(sharp[d]) / sq) ** 2)):>20.2f}")
print("  G_T(x) = M(x) - Err(x): the probe carries the fraction 1 + 2 log(1-delta) of the signal; it vanishes to")
print("  first order at T = x^(1/sqrt e) (delta = 0.3935) and never isolates a power-smaller remainder.")

section("(5) inert-first births through K = Q(sqrt(-3)):  M(x) = sum_{n<=x, floor(x/n) = 1 mod 3} c_K(n)")
N5 = 10 ** 6
chi = np.array([0, 1, -1], dtype=np.int64)[np.arange(N5 + 1) % 3]
b = mu[:N5 + 1].astype(np.int64) * chi                      # mu * chi_{-3}
cK = np.zeros(N5 + 1, dtype=np.int64)
for dd in range(1, N5 + 1):
    if mu[dd] != 0:
        k = N5 // dd
        cK[dd::dd][:k] += int(mu[dd]) * b[1:k + 1]
rng = np.random.default_rng(1)
worst = 0
for x in list(rng.integers(1, N5 + 1, size=40)) + [N5]:
    x = int(x)
    n = np.arange(1, x + 1)
    val = int(np.sum(cK[1:x + 1][(x // n) % 3 == 1]))
    worst = max(worst, abs(val - int(M[x])))
print(f"  checked 41 values of x <= {N5:,}:  max |identity residual| = {worst}")
print(f"  c_K(p): p=3 -> {cK[3]}, p=2 -> {cK[2]}, p=7 -> {cK[7]}, p=5 -> {cK[5]};  c_K(4) = {cK[4]}, c_K(49) = {cK[49]}")
