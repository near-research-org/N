"""071 records beyond trains.py.

R1 independence: no small whole-number balance among the time turns of 2, 3, 5, 7 (placement law).
R2 the time line reaches any turns of 2, 3, 5, 7 (Kronecker), at the expected frequency.
R4 the home train is not the limit of home trains: partial products at home miss zeta on the
   zero-free disc; the fitted turns that do match are spread around, not at home.
R5 zeros are full turns: around a circle, each prime gear's state makes 0 full turns; zeta makes as
   many full turns as it has zeros inside.
"""
import itertools, numpy as np, mpmath as mp
from trains import fit, primes_upto
mp.mp.dps = 20
L = np.log([2, 3, 5, 7])

best = min(abs(np.dot(k, L)) for k in itertools.product(range(-6, 7), repeat=4) if any(k))
print(f"R1: smallest |k2 log2 + k3 log3 + k5 log5 + k7 log7| over whole k in [-6, 6], not all 0: {best:.3e} (never 0)")

rng = np.random.default_rng(1); delta = 0.3; hits = 0; T = 2_000_000
tau = np.arange(0, T, 0.05); target = rng.uniform(0, 2*np.pi, 4)
d = np.abs(((np.outer(tau, L) - target + np.pi) % (2*np.pi)) - np.pi).max(axis=1)
freq = (d < delta).mean()
print(f"R2: time turns of 2,3,5,7 within {delta} of random target turns: fraction {freq:.2e}; expected (delta/pi)^4 = {(delta/np.pi)**4:.2e}")

c, r = 0.75 + 50j, 0.05
S = c + r*np.exp(2j*np.pi*np.arange(40)/40); Z = np.array([complex(mp.zeta(complex(s))) for s in S])
print("R4: home trains (all turns 0) against zeta on the zero-free disc 0.75 + 50i:")
for P in (30, 100, 1000, 10000):
    ps = primes_upto(P).astype(float)
    Fh = np.exp(-np.sum(np.log(1 - np.exp(-np.outer(np.log(ps), S))), axis=0))
    print(f"    primes <= {P:5d}: largest error {np.abs(Fh - Z).max():.2e}")
err, _, _ = fit(c, r, 300); th = fit.turns
R = abs(np.exp(1j*th).mean())
print(f"    fitted train (primes <= 300, error {err:.1e}): turns spread, mean resultant length {R:.3f} (1 = all at home, ~{1/np.sqrt(len(th)):.2f} = spread evenly)")

def full_turns(f, c, r, n=4000):
    s = c + r*np.exp(2j*np.pi*np.arange(n+1)/n)
    v = np.array([complex(f(complex(z))) for z in s])
    return np.sum(np.angle(v[1:]/v[:-1]))/(2*np.pi)
rho1 = 0.5 + 14.134725141734693j
print("R5: full turns of the state around a circle")
for p in (2, 3, 101):
    print(f"    gear {p:3d} alone, circle at the zero: {full_turns(lambda z: 1/(1 - p**(-z)), rho1, 0.05):+.3f}")
print(f"    zeta, circle holding the zero 1/2 + 14.1347i: {full_turns(mp.zeta, rho1, 0.05):+.3f}")
print(f"    zeta, zero-free circle at 0.75 + 50i:        {full_turns(mp.zeta, c, r):+.3f}")

print("R4b: home trains on a disc closer to the pole, 0.75 + 5i (the drift ~ P^(1-s)/((1-s) log P) is less hidden):")
c2 = 0.75 + 5j; S2 = c2 + r*np.exp(2j*np.pi*np.arange(40)/40); Z2 = np.array([complex(mp.zeta(complex(s))) for s in S2])
for P in (30, 100, 1000, 10000, 100000, 1000000):
    ps = primes_upto(P).astype(float)
    Fh = np.exp(-np.sum(np.log(1 - np.exp(-np.outer(np.log(ps), S2))), axis=0))
    drift = P**0.25/(abs(1 - c2)*np.log(P))
    print(f"    primes <= {P:7d}: largest |log(home train) - log zeta| {np.abs(np.log(Fh/Z2)).max():.3f}   growth scale P^(1-sigma)/(|1-s| log P) {drift:.3f}")
