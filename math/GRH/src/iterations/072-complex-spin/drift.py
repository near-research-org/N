"""072 records: home is exceptional by one drift only?

Home walk at weight s: H_x(s) = sum over prime powers p^k <= x of p^(-ks)/k  (log of the home train).
The agreeing line's own count of new centers gives one drift, Ei((1 - s) log x) (the pole).
Explicit formula: H_x(s) - Ei((1-s) log x) = log zeta(s) - sum over zeros rho of Ei((rho - s) log x) + small,
so the corrected home walk converges iff no zero has Re rho >= sigma, and its error shrinks like
x^(max Re rho - sigma). RH: like x^(1/2 - sigma) for every sigma > 1/2.
Almost every turning: sum omega_p p^(-s) converges with spread sqrt(sum_{p>x} p^(-2 sigma)) ~ x^(1/2 - sigma).
"""
import numpy as np, mpmath as mp
mp.mp.dps = 25
X = 10**8
sieve = np.ones(X+1, bool); sieve[:2] = False
for i in range(2, int(X**.5)+1):
    if sieve[i]: sieve[i*i::i] = False
P = np.nonzero(sieve)[0].astype(np.float64); del sieve
logP = np.log(P)
checks = [10**k for k in range(3, 9)]
idx = np.searchsorted(P, checks, side="right")
print("sigma   x        |corrected home - log zeta|   random spread   ratio")
for sig in (0.6, 0.75, 0.9):
    s = complex(sig, 50.0)
    terms = np.exp(-s*logP)
    cum = np.cumsum(terms)
    lz = complex(mp.log(mp.zeta(s)))
    tail2 = np.cumsum((P**(-2*sig))[::-1])[::-1]       # sum_{p >= P_i} p^(-2 sigma)
    errs, rnds = [], []
    for x, j in zip(checks, idx):
        H = cum[j-1]
        k = 2                                            # prime powers p^k <= x, k >= 2
        while 2**k <= x:
            q = P[P <= x**(1/k)]; H += np.sum(np.exp(-k*s*np.log(q)))/k; k += 1
        corr = H - complex(mp.ei((1 - s)*mp.log(x)))
        d = corr - lz - 1j*np.pi                         # Ei's branch: log(1-s) = -log(s-1) + i pi here
        d = complex(d.real, (d.imag + np.pi) % (2*np.pi) - np.pi)
        beyond = X**(1 - 2*sig)/((2*sig - 1)*np.log(X))  # primes past 1e8, by the line count
        rnd = np.sqrt((tail2[j] if j < len(P) else 0.0) + beyond)
        errs.append(abs(d)); rnds.append(rnd)
        print(f"{sig:4.2f}   1e{int(np.log10(x))}      {abs(d):.3e}                  {rnd:.3e}      {abs(d)/rnd if rnd==rnd else float('nan'):.2f}")
    lx = np.log10(checks[1:]); e = np.log10(errs[1:]); r = np.log10(rnds[1:])
    print(f"      exponent of x (1e4..1e8): home {np.polyfit(lx, e, 1)[0]:+.3f}   random {np.polyfit(lx, r, 1)[0]:+.3f}   RH predicts {0.5 - sig:+.3f}\n")
