"""Two linked spins (CHSH): instructions carried through space, against one shared frame in one now.

A pair made together composes into one spin-0 frame (spins compose). Measure A along a, B along b;
score S = |E(a,b) - E(a,b') + E(a',b) + E(a',b')| at the best angles. Measured: 2.70 (Aspect 1982),
2√2 = 2.83 ideal.
1. Carried instructions: each particle leaves with its own hidden settings (an axis in 3D, or phases on
   any number of time circles) and answers from them alone. Random search over such rules.
2. One shared frame, one universal now: the pair stays one frame until the first measurement, which
   sets the frame's axis; the other spin is then opposite, and answers by the single-spin rule
   cos²(θ/2) (suite: all primes ≤ 1e5, 0.32%).
"""
import math, random
random.seed(2)
A, A2, B, B2 = 0, math.pi/2, math.pi/4, 3*math.pi/4
def S(E): return abs(E(A, B) - E(A, B2) + E(A2, B) + E(A2, B2))
# ---- 1: carried instructions ----
def local_rule(K):
    w = [random.gauss(0, 1) for _ in range(K)]; ph = [random.uniform(0, 2*math.pi) for _ in range(K)]
    def out(setting, lam, sign):  # answer from own setting and the carried phases only
        return sign*(1 if sum(wi*math.cos(li - ki*setting + pi) for wi, li, pi, ki in zip(w, lam, ph, range(1, K + 1))) >= 0 else -1)
    def E(a, b, n=1500):
        tot = 0
        for _ in range(n):
            lam = [random.uniform(0, 2*math.pi) for _ in range(K)]
            tot += out(a, lam, 1)*out(b, lam, -1)
        return tot/n
    return E
best, bestE = 0, None
for K in (1, 2, 3, 5, 8):
    for _ in range(12):
        E = local_rule(K); v = S(E)
        if v > best: best, bestE = v, E
recheck = abs(bestE(A, B, 30000) - bestE(A, B2, 30000) + bestE(A2, B, 30000) + bestE(A2, B2, 30000))
print(f"1. carried instructions (hidden phases on 1-8 circles, 60 random rules): best S = {best:.2f} on a quick sample, {recheck:.2f} rechecked (Bell: never above 2)")
# ---- 2: one shared frame ----
def shared(n=200000):
    def E(a, b):
        tot = 0; nb = 0
        for _ in range(n//4):
            sa = random.choice((1, -1))                 # first measurement: either way, sets the frame to sa along a
            pplus = math.cos(((a + (0 if sa < 0 else math.pi)) - b)/2)**2   # other spin is opposite: along -sa a
            sb = 1 if random.random() < pplus else -1
            tot += sa*sb; nb += sb
        return tot/(n//4)
    return E
E2 = shared()
print(f"2. one shared frame, one now: S = {S(E2):.3f} (2√2 = {2*math.sqrt(2):.3f}); E(θ) = -cos θ")
# no signalling: B's own average does not depend on A's setting
def bmean(a, b, n=100000):
    s = 0
    for _ in range(n):
        sa = random.choice((1, -1)); p = math.cos(((a + (0 if sa < 0 else math.pi)) - b)/2)**2
        s += 1 if random.random() < p else -1
    return s/n
print(f"   no signalling: B's average with A at 0 = {bmean(0, B):+.3f}, A at 90° = {bmean(math.pi/2, B):+.3f} (both 0: nothing usable is sent)")
