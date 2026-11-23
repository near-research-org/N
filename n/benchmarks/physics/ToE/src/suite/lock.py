"""The lock: Pedro's compass picture of spin, written as a model and checked.

Model (candidate formalization of Pedro's idea, 2026-11-04):
  every particle always moves at c along its spin direction s(t) (motion is spin);
  the spin direction wobbles, like a compass in the pull of everything else;
  what we see as the particle's velocity is the average: v = c <s>;
  a particle whose spin no longer wobbles is locked: it moves at c (a photon).

The spin's own sense is locked to the instantaneous motion with one hand (left): this is chirality
(in Dirac's theory, spin projected on the instantaneous velocity c*alpha is 3*gamma5).

Checks:
  (1) the measured helicity is the average: -<s . v_hat> = -v/c exactly, and -1 when locked
      (no zero state). Measured: beta electrons -v/c (Frauenfelder 1957), photons +-1 only,
      neutrinos -1 (Goldhaber 1958);
  (2) a helix with drift v and loop speed u, v^2 + u^2 = c^2: its loop turns slow by
      sqrt(1 - v^2/c^2), the time-dilation factor;
  (3) chunking: a compass driven by a turning neighbour (Adler / Shapiro equation)
      locks to whole-number turn rates over finite ranges of the drive.
"""
import numpy as np

rng = np.random.default_rng(0)

# (1) helicity for random wobbles of any shape
print("(1) random wobbles: drift speed v/c, and helicity <s . v_hat>")
for bias in (0.0, 0.3, 0.7, 0.95, 1.0):
    n = 200000
    s = rng.normal(size=(n, 3)); s /= np.linalg.norm(s, axis=1)[:, None]
    lock = rng.random(n) < bias                       # some of the time the spin points along z
    s[lock] = [0, 0, 1]
    v = s.mean(axis=0); speed = np.linalg.norm(v)
    hel = (s @ (v/speed)).mean() if speed > 1e-3 else float("nan")
    print(f"    v/c = {speed:.4f}   helicity = {hel:.4f}")
print("    (the same number: helicity = v/c for any wobble; = 1 when fully locked)\n")

# (2) the clock on a helix
c = 1.0
print("(2) helix clock: loop turn rate / rate at rest, against sqrt(1 - v^2/c^2)")
for gamma in (1.0, 2.0, 29.3):
    v = c*np.sqrt(1 - 1/gamma**2); u = np.sqrt(c*c - v*v)
    L = 1.0; rate = u/L; rate0 = c/L                   # loop of fixed length L
    print(f"    gamma {gamma:5.1f}: {rate/rate0:.6f}  vs  {1/gamma:.6f}")
tau, g = 2.1969811, 29.3
print(f"    muon at gamma {g}: lifetime {tau*g:.1f} us; measured in the storage ring 64.378 us\n")

# (3) chunking: d theta/dt = D - K sin(theta) + A sin(W t)
print("(3) compass driven by a turning neighbour: average turn rate / drive rate")
K, A, W = 1.0, 1.5, 1.0
D = np.linspace(0.0, 3.0, 61)
th = np.zeros_like(D); dt = 2*np.pi/W/400; T = 300
t = 0.0; start = None
for i in range(int(T*400)):
    f = lambda th, t: D - K*np.sin(th) + A*np.sin(W*t)
    k1 = f(th, t); k2 = f(th + dt/2*k1, t + dt/2); k3 = f(th + dt/2*k2, t + dt/2); k4 = f(th + dt*k3, t + dt)
    th = th + dt/6*(k1 + 2*k2 + 2*k3 + k4); t += dt
    if i == 100*400: start = th.copy(); t0 = t
rate = (th - start)/(t - t0)/W
print("    drive D:   " + " ".join(f"{d:4.2f}" for d in D[::4]))
print("    rate/W:    " + " ".join(f"{r:4.2f}" for r in rate[::4]))
steps = {}
for d, r in zip(D, rate):
    k = round(r)
    if abs(r - k) < 1e-3: steps.setdefault(k, []).append(d)
print("    locked to whole numbers: " + ", ".join(f"{k} for D in [{min(v):.2f}, {max(v):.2f}]" for k, v in sorted(steps.items())))
