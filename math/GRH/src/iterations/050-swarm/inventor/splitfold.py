# Construct 2 (split fold) and construct 4 (prime dilation) checks.
import numpy as np, math
from common import primes_upto
N = 10**7
P = primes_upto(N)
om = np.zeros(N+1, np.int8); omA = np.zeros(N+1, np.int8); w = np.zeros(N+1, np.int8)
for i, p in enumerate(P):
    p = int(p); w[p::p] += 1; pk = p
    while pk <= N:
        om[pk::pk] += 1
        if i % 2 == 0: omA[pk::pk] += 1
        pk *= p
sg = lambda a: (1 - 2*(a.astype(np.int64) & 1))
lam = sg(om); lamA = sg(omA); lamB = sg(om - omA); lam[0] = lamA[0] = lamB[0] = 0
# pointwise: lambda = lambda_A * lambda_B (pointwise product)
assert np.all(lam == lamA*lamB)
# Dirichlet convolution lambda_A * lambda_B on n <= 10^6
n0 = 10**6; conv = np.zeros(n0+1, np.int64)
for d in range(1, n0+1):
    conv[d::d][: n0//d] += lamA[d] * lamB[1:n0//d+1]
sq = np.zeros(n0+1, np.int64); r = np.arange(1, math.isqrt(n0)+1); sq[r*r] = 1
print("split fold lambda_A * lambda_B == see-through on n <= 1e6:", bool(np.all(conv[1:] == sq[1:])))
WA = np.cumsum(lamA); WB = np.cumsum(lamB); L = np.cumsum(lam)
for n in (10**5, 1234567, 10**7):
    U = math.isqrt(n); d = np.arange(1, n+1)
    full = int(np.sum(lamA[1:n+1] * WB[n // d]))
    e = np.arange(1, U+1)
    a1 = int(np.sum(lamA[1:U+1]*WB[n//e])); a2 = int(np.sum(lamB[1:U+1]*WA[n//e])); sqp = int(WA[U]*WB[U])
    print(f"N={n}: sum_d lamA(d) W_B(N/d) = {full}, floor sqrt = {U};  mirror: {a1} + {a2} - {sqp} = {a1+a2-sqp}")
# prime dilation: sum lambda*omega = - sum_p L(N/p); Omega version
z2 = math.pi**2/6
for n in (10**5, 10**6, 10**7):
    lw = int(np.sum(lam[1:n+1]*w[1:n+1])); pp = P[P <= n]
    rhs = -int(np.sum(L[n // pp]))
    lO = int(np.sum(lam[1:n+1]*om[1:n+1]))
    print(f"N={n}: sum lam*omega = {lw}, -sum_p L(N/p) = {rhs}, equal={lw==rhs};  sum lam*Omega = {lO};"
          f"  ratios to zeta(2)N/log^2N: {lw/(z2*n/math.log(n)**2):.3f}, {lO/(z2*n/math.log(n)**2):.3f}")
# the constant: sum_{n<=x} lambda(n) log n / n -> -zeta(2)
x = N; nn = np.arange(1, x+1)
print("sum_{n<=1e7} lambda(n) log n / n =", float(np.sum(lam[1:]*np.log(nn)/nn)), " -zeta(2) =", -z2)
