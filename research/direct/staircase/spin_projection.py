"""Do the +1 / -1 / 0 spins come from projections of the balls e^(i tau t/n)?

Numerical checks (pure Python). ball(n, t) = e^(i tau t / n), as in FTN.lean.
Ticks a and n are "strangers" when no born ball is home at both: gcd(a, n) = 1.
"""
import cmath, math, random
from math import gcd, cos, sin, tau

def mobius_sieve(N):
    mu = [1]*(N+1); mu[0] = 0; comp = [False]*(N+1)
    for p in range(2, N+1):
        if not comp[p]:
            for m in range(p, N+1, p):
                if m > p: comp[m] = True
                mu[m] = -mu[m]
            for m in range(p*p, N+1, p*p): mu[m] = 0
    return mu

def ball(n, t): return cmath.exp(1j*tau*t/n)

print("1. spin(n) = sum over earlier stranger ticks a of the projection cos(tau a/n)")
N = 3000; mu = mobius_sieve(N); worst = 0.0; worst_im = 0.0
for n in range(1, N+1):
    s = sum(ball(n, a) for a in range(n) if gcd(a, n) == 1)
    worst = max(worst, abs(s.real - mu[n])); worst_im = max(worst_im, abs(s.imag))
print(f"   n = 1..{N}: largest |sum of projections - mu(n)| = {worst:.2e}; turning parts cancel to {worst_im:.2e}")
for n in (4, 5, 6, 12, 30):
    terms = [round(cos(tau*a/n), 3) for a in range(n) if gcd(a, n) == 1]
    print(f"   n = {n}: effects {terms} -> total {round(sum(terms), 6)} (mu = {mu[n]})")

print("2. where each value comes from (one ball p)")
for p in (2, 3, 5, 7, 11):
    lap = sum(ball(p, a) for a in range(p))
    away = sum(ball(p, a) for a in range(1, p))
    deep = sum(ball(p*p, a) for a in range(p*p) if a % p)
    print(f"   p = {p}: whole lap {abs(lap):.1e}, lap without home {away.real:+.6f}, depth two {abs(deep):.1e}")

print("3. the walk is the total arrow of the stranger pairs (Farey arrows)")
N = 4000; mu = mobius_sieve(N)
tot = 0j; K = 0; M = 0
marks = {10, 100, 1000, 2000, 4000}
rng = random.Random(1)
for n in range(1, N+1):
    for a in range(n):
        if gcd(a, n) == 1:
            tot += ball(n, a); K += 1
    M += mu[n]
    if n in marks:
        print(f"   reach {n}: {K} arrows, total arrow {tot.real:+.6f} (walk = {M}); "
              f"random arrows would give ~{math.sqrt(K):.0f}; K^(1/4) = {K**0.25:.1f}")

print("4. pair form among the arrows: sum over pairs of cos(angle between) = (walk^2 - K)/2")
for N2 in (30, 60):
    arrows = [tau*a/n for n in range(1, N2+1) for a in range(n) if gcd(a, n) == 1]
    K2 = len(arrows); M2 = sum(mu[1:N2+1])
    pair = sum(cos(arrows[i]-arrows[j]) for i in range(K2) for j in range(i))
    print(f"   reach {N2}: {K2} arrows, pair sum {pair:+.6f}, (walk^2 - K)/2 = {(M2*M2-K2)/2:+.1f}, perfectly even sky = {-K2/2:+.1f}")

print("5. the single effects are continuous; only the totals are +1, -1, 0")
N3 = 1000; vals = [cos(tau*a/n) for n in range(2, N3+1) for a in range(1, n) if gcd(a, n) == 1]
pos = sum(v > 0 for v in vals); neg = sum(v < 0 for v in vals); zero = sum(abs(v) < 1e-12 for v in vals)
ints = sum(min(abs(v-1), abs(v+1), abs(v)) < 1e-12 for v in vals)
print(f"   reach {N3}: {len(vals)} effects; attract {pos}, repel {neg}, exactly orthogonal {zero}; exactly +1/-1/0: {ints}")

print("6. does a force that turns the clocks keep the births? (births = primes when it does)")
def run(mode, kappa, T=60, sub=200, tol=1e-3):
    balls = []  # [omega, theta, label]
    births = []
    def deriv(th):
        out = []
        for i, (w, _, _) in enumerate(balls):
            f = 0.0
            for j in range(len(balls)):
                if i != j:
                    d = th[j]-th[i]
                    f += sin(d) if mode == "turn" else cos(d)
            out.append(w + kappa*f)
        return out
    dt = 1.0/sub
    for t in range(1, T+1):
        for _ in range(sub):
            if balls:
                th = [b[1] for b in balls]
                k1 = deriv(th); k2 = deriv([x+dt/2*k for x, k in zip(th, k1)])
                k3 = deriv([x+dt/2*k for x, k in zip(th, k2)]); k4 = deriv([x+dt*k for x, k in zip(th, k3)])
                for b, a, bb, c, d in zip(balls, k1, k2, k3, k4): b[1] += dt/6*(a+2*bb+2*c+d)
        if t >= 2:
            home = any(abs(cmath.exp(1j*b[1])-1) < tol for b in balls)
            if not home:
                balls.append([tau/t, 0.0, t]); births.append(t)
    return births
primes = [p for p in range(2, 61) if all(p % d for d in range(2, int(p**0.5)+1))]
for mode, kappa in (("turn", 0.0), ("turn", 1e-4), ("turn", 1e-3), ("turn", 1e-2), ("turn", 1e-1),
                    ("speed", 1e-4), ("speed", 1e-3), ("speed", 1e-2), ("speed", 1e-1)):
    for tol in (1e-3, 1e-1):
        b = run(mode, kappa, tol=tol)
        bad = next((x for x in sorted(set(b) ^ set(primes))), None)
        print(f"   {mode:5s} strength {kappa:<7g} home tolerance {tol:g}: "
              + ("births are the primes up to 60" if bad is None else f"first wrong birth at tick {bad}"))

print("7. log clock: total projection of the prime arrows p^(-i g), sum over p <= X of cos(g log p)/sqrt(p)")
X = 200000; comp = bytearray(X+1); ps = []
for p in range(2, X+1):
    if not comp[p]:
        ps.append(p)
        for m in range(p*p, X+1, p): comp[m] = 1
lp = [(math.log(p), p**-0.5) for p in ps]
def P(g): return sum(w*cos(g*l) for l, w in lp)
zeros = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062]
for g in zeros: print(f"   at zero height {g}: {P(g):+.2f}")
grid = [10 + 0.05*k for k in range(0, 500)]
vals = [P(g) for g in grid]
print(f"   over heights 10..35: mean {sum(vals)/len(vals):+.2f}, min {min(vals):+.2f} at {grid[vals.index(min(vals))]:.2f}, max {max(vals):+.2f}")
