"""Probe: where does the chain-shift anti-correlation in system A come from?"""
import numpy as np, systems as S, sys
X = float(sys.argv[1]) if len(sys.argv) > 1 else 1e7
b = 0.8
rng = np.random.default_rng(7)
K = int(S.Li_beta(np.array([X]), b)[0] * 1.2 + 100)
t = np.cumsum(rng.exponential(1.0, K))
P_pois = S.invert_Li(t[t < S.Li_beta(np.array([X]), b)[0]], b, X)
P_det = S.primes_A(b, X)
def report(name, P):
    v, om, sf = S.generate(P, X)
    lam = 1 - 2 * om.astype(np.int32)
    L = np.cumsum(lam)
    out = []
    for e in range(4, int(round(np.log10(X))) + 1):
        k = np.searchsorted(v, 10 ** e)
        out.append(round(float(np.sum(lam[:k-1] * lam[1:k]) / k), 4))
    # correlation at chain distance h (words h apart on the chain), top decade
    lo = np.searchsorted(v, X / 10)
    hs = [1, 2, 3, 5, 10, 50]
    corr = [round(float(np.mean(lam[lo:-h] * lam[lo + h:])), 4) for h in hs]
    print(f'{name:28s} c={v.size/X:.3f} L(X)/X^b={L[-1]/X**b:.3f} chain-shift ratio by decade {out}  corr at chain distance {dict(zip(hs, corr))}', flush=True)
report('A det (p_k=Li^-1(k-1/2))', P_det)
report('A Poisson primes', P_pois)
report('A det without first prime', P_det[1:])
report('A det without first 3 primes', P_det[3:])
