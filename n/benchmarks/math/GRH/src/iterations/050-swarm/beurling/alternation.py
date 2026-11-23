"""The ◆-alternation law: 'W contains the first glyph ◆  <=>  W sits at an even place on the chain'.
Equivalently pos(◆W) = 2 pos(W). Where does it first fail in each system?"""
import numpy as np, systems as S
X = 1e6
def check(name, v, has):
    pos = np.arange(1, v.size + 1)
    bad = np.nonzero((pos % 2 == 0) != has)[0]
    first = int(bad[0]) + 1 if bad.size else None
    print(f'{name:22s} first failure at chain place {first}' + (f' (word size {v[bad[0]]:.4f})' if bad.size else '') +
          f'; law holds at {100 * (1 - bad.size / v.size):.1f}% of places up to 1e6')
primes, om, sf, _ = S.sieve_integers(X)
n = np.arange(1, int(X) + 1)
check('N', n.astype(float), n % 2 == 0)
dels = S.deleted_primes(primes, 0.8, X, 1000.0)
inB = np.ones(int(X) + 1, bool); inB[0] = False
for q in dels: inB[q::q] = False
b = np.nonzero(inB)[0]
check('B(0.8,u0=1000)', b.astype(float), b % 2 == 0)
for name, P in [('A(0.8)', S.primes_A(0.8, X)), ('Ap(0.8)', S.primes_A_poisson(0.8, X)), ('C', S.primes_C(X))]:
    p1 = P[0]
    # generate with the glyph flag: words divisible by p1 = p1 * (all words <= X/p1)
    v, _, _ = S.generate(P, X)
    w = v[:np.searchsorted(v, X / p1, 'right')] * p1
    has = np.isin(np.round(v, 6), np.round(w, 6))
    check(name, v, has)
