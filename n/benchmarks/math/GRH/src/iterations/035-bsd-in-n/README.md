# 035 — Birch–Swinnerton-Dyer, one gear at a time

**N reading.** On each prime ring `τp`, count the points of an elliptic curve:
this is one gear at a time. Globally, the rational points have r independent
spins, the **rank**: adding points generates them, the way primes generate the
naturals. The original BSD heuristic says the product over gears up to x of
(points on `τp`) / p grows like (log x)^r. The gear product would then count
the global spins.

**Experiment** ([bsd_gears.py](bsd_gears.py)). Classic Cremona curves, slope =
log(product) / log log x:

| curve | rank | x = 1000 | 3000 | 10000 | 20000 |
| --- | --- | --- | --- | --- | --- |
| 11a | 0 | 0.43 | 0.48 | 0.41 | 0.40 |
| 37a | 1 | 1.50 | 1.53 | 1.53 | 1.45 |
| 389a | 2 | 2.52 | 2.41 | 2.50 | 2.39 |
| 5077a | 3 | 3.41 | 3.23 | 3.21 | 3.34 |

The slopes step up by about 1 per rank. There is a constant offset of about
0.4, which comes from the constant C in the product formula. The gears do count
the spins.

**Where it stalls: the same wall.** Goldfeld (1982) proved that if the gear
product really grows like C·(log x)^r, then the curve's own L-function
satisfies its Riemann hypothesis. The one-gear-at-a-time form of BSD is
therefore at least as hard as RH: moving from a product over finitely many
gears to all gears is the cutoff wall again (031, 032).

**Classical results.** When the analytic rank is 0 or 1, Gross–Zagier/Kolyvagin
establish rank equality and finite Sha, using Heegner points. This does not by
itself assert the complete BSD leading-coefficient formula. The general
higher-rank comparison remains open; none of these results is proved here.

## Status

Finite elliptic-curve product records and classical context; no local Lean
proof of BSD, or implication from Dirichlet GRH to BSD, is supplied.
