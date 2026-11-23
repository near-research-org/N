#!/usr/bin/env python3
"""Press play and listen: N1's movie, run with its own rules and checked by its kernel, then read in turning time.

    python3 -B loop/listen.py N

1. Press play for N ticks (tactics/play.py's run: play.start, play.home, play.birth, S1's clicks); the kernel
   checks every frame.
2. Read the pull off the frames: the Mobius arrow mu(n) of the flower drawn at each tick.
3. Turning time (MODEL.md 1): prime p's stick turns at speed log p, so at rhythm tau a tick n turns by tau log n.
   For each rhythm tau, add the births' arrows at the equal split, sum mu(n) n^(-1/2) e^(-i tau log n), smoothed
   at the edge of reach. Where the births lock to a rhythm the sum is loud. The loudest rhythms are reported.
   Nothing about the zeros is put in; known zero heights are printed afterwards only to compare.
"""
import cmath, math, os, sys, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FTN = os.environ.get('FTN') or os.path.join(os.path.dirname(ROOT), 'N')  # fundamental-theory-of-n checkout
assert os.path.isdir(os.path.join(FTN, 'src', 'lang')), f'set FTN to the fundamental-theory-of-n checkout (tried {FTN})'
LANG = os.path.join(FTN, 'src', 'lang')
sys.path.insert(0, LANG); sys.path.insert(0, os.path.join(LANG, 'tactics'))
import play
from kernel import app, check_theorem
from n import World

N = int(sys.argv[1])
sys.setrecursionlimit(max(10000, 20 * N))
t0 = time.time()
w = World(quiet=True); w.load('play')
frames, order, lines, rolls = play.run(N, False)
last = order[-1]; lab, F, Cs, K, Acc = frames[last]
check_theorem('movie', [], app('frame', [last, F, Cs, K, Acc]), lines, w.rules)
print(f"pressed play for {N} ticks: {len(lines)} steps, every frame checked by the N1 kernel ({time.time() - t0:.0f}s)", flush=True)
mu = [0] * (N + 1)
for i, t in enumerate(order):
    n = i + 1
    mu[n] = 1 if n == 1 else play.mu_value(frames[t][1])
M = sum(mu[1:])
print(f"the pull at tick {N}: M = {M:+d} (sqrt(N) = {N ** 0.5:.1f})", flush=True)
def loudness(tau):
    s = 0j
    for n in range(1, N + 1):
        if mu[n]:
            w_ = 1 - n / (N + 1)                     # smooth at the edge of reach
            s += mu[n] * w_ * n ** -0.5 * cmath.exp(-1j * tau * math.log(n))
    return abs(s)
taus = [t / 50 for t in range(50, 50 * 52)]          # rhythms 1.0 .. 52 in steps of 0.02
loud = [loudness(t) for t in taus]
peaks = [(loud[i], taus[i]) for i in range(1, len(taus) - 1) if loud[i] > loud[i - 1] and loud[i] >= loud[i + 1]]
peaks.sort(reverse=True)
top = sorted(t for _, t in peaks[:10])
ZEROS = [14.1347, 21.0220, 25.0109, 30.4249, 32.9351, 37.5862, 40.9187, 43.3271, 48.0052, 49.7738]
print("the rhythms where the births lock hardest (found by N1, nothing put in):", flush=True)
for t in top:
    near = min(ZEROS, key=lambda z: abs(z - t))
    print(f"   tau = {t:6.2f}    nearest zeta zero height {near:7.3f}   (off by {t - near:+.2f})", flush=True)
