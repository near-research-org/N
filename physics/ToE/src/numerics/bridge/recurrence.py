"""005: the prime-spin universe returning to its own state (experiment).

The state of the prime spins at time tau is zeta(s + i tau) on a small disc (the sticks p^(-s) turning
at speeds log p). Bagchi (1981): RH holds  <=>  for every disc in 1/2 < Re s < 1 and every eps, the
times tau at which the state comes back within eps of zeta itself have positive density
(strong recurrence). Voronin: the state comes near every state with no zeros. RH says zeta itself
is such a state. This only illustrates; numerics cannot prove a density stays positive.

First run (recurrence_first.txt): disc around s = 3/4 on the real line: no returns up to tau = 3000.
zeta(3/4) = -3.44 is a rare value (near the pole), so the spins must line up unusually.
Second run: a disc at a typical height (base 3/4 + 50i), radius 0.05; report fractions and the closest returns.
"""
import mpmath as mp
mp.mp.dps = 12
base = mp.mpf("0.75") + 50j; rad = mp.mpf("0.05")
K = [base] + [base + rad*mp.expjpi(mp.mpf(k)/2) for k in range(4)]
ref = [mp.zeta(z) for z in K]
eps_list = (0.5, 0.3, 0.2, 0.1)
hits = {e: 0 for e in eps_list}; n = 0; best = []
tau = mp.mpf(2); T = 3000
while tau < T:
    d = max(abs(mp.zeta(z + 1j*tau) - r) for z, r in zip(K, ref))
    for e in eps_list:
        if d < e: hits[e] += 1
    best.append((float(d), float(tau))); n += 1; tau += mp.mpf("0.25")
    if n % 2000 == 0:
        print(f"tau up to {float(tau):5.0f}: fraction back within eps  " +
              "  ".join(f"{e}: {hits[e]/n:.4f}" for e in eps_list), flush=True)
best.sort()
print("closest returns (distance, tau):", ", ".join(f"({d:.3f}, {t:.2f})" for d, t in best[:6]))
