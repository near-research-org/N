# 049 — Where the record lives: the levers of the 7/8 method

The goal is a zero-free half-plane Re s > θ with θ below Liu's record,
0.874957019… (arXiv 2610.12234, 8 Oct 2026). OpenAI proved 7/8 (30 Sept 2026).
Through the 047/048 dictionary, any such θ is the same as a glyph walk exponent θ.

## How the record is made (Liu, §18 and §29–30)

- **The bound.** B = 11/12 − ℓ/4, where ℓ is the total selected-prime length.
  A smaller B needs a larger ℓ.
- **What limits ℓ.** For every zero class δ = 2a − 1 ∈ (0, 5/6] and amplitude
  class x ∈ [0, 1/2], the nonprincipal exponent must stay ≤ 0:

  E = −1/4 + b/6 + 5ℓ/4 + (1/2 + ℓ)δ + ℓxδ − h(1 − R),  h = (1 + b + 3ℓ)/2.

- **The count.** R is the count exponent: how many characters can carry a zero of
  class δ. It comes from simultaneous large values of a Möbius-weighted detector
  and an unweighted detector:

  R = 1 − δ + (α − δ)δP/(2J),  J = (α − δ)D + δP,  D = 3 − (1 + c)x,
  P = (2 − cx)(1 − x),  c = 2/(3κ),  α = 5/6.

- **The bootstrap.** The fourth moment needs κ ≥ 2B − 1, so each proved bound feeds
  the next. Liu's record is the fixed point of that loop.
- **The critical class.** The worst class is δ = ξ ≈ 0.38858, x = 1/2, where R = 2/3
  exactly. That class decides the record: ξ is the root of
  1188ξ³ − 2160ξ² + 171ξ + 190 = 0, and B = (18ξ + 7)/(18ξ + 9).

[levers.py](levers.py) rebuilds this system and reproduces **B = 0.874957**.
Liu proves (Theorem 34.4) that no parameter choice inside this system does better.
Only a new analytic estimate can move it.

## Which estimate to improve ([sweep.py](sweep.py))

The payoff for improving one input by η:

| lever | dB per unit η |
| --- | --- |
| a constant saving in the nonprincipal exponent (contour, Gram or functional-equation estimates) | −0.188 |
| **a lower count exponent R** (fewer characters with simultaneous large values) | **−0.153** |
| a lower slope in the joint conductor-deficit bound (the δ/2 term) | −0.073 |
| a lower amplification exponent α (sixth-power amplification) | −0.005 |
| an unconditional fourth moment at κ = 13/18, with no bootstrap | B = 0.874940 |

- **The count lever is local.** Lowering R only on δ ∈ [ξ − 0.1, ξ + 0.1] with
  x near 1/2 already gives the full −0.153. Within ±0.05 it gives only −0.09,
  because other classes take over.
- **Size of the target.** To reach, say, 0.8748 (a clear new record), we need about
  1·10⁻³ off the count exponent near the critical class, or about 8·10⁻⁴ of
  constant saving in E.
- **α is not worth fighting for.** Liu lists a smaller amplification exponent first,
  but its payoff is about 30 times smaller than the count lever.

## The count is a density-hypothesis loss ([count.py](count.py), [density.py](density.py))

[count.py](count.py) rebuilds R from its pieces: the two large values, the Möbius
second moment (9.1), the fourth moment (9.4) and the amplification (9.3). It
matches Liu's closed form to about 10⁻⁵. The closed form splits as

  R = (1 − δ) + λ·loss,  loss = (α − δ)δP/(2J),  λ = 1 today.

**1 − δ is exactly the density hypothesis** for the sextic family (U^(2(1−a))
characters with a zero of real part ≥ a). The loss is what the moments cost on top
of it, about 0.055 at the critical class. The record as a function of λ:

| λ (share of the loss kept) | θ |
| --- | --- |
| 1 (today) | 0.874957 |
| 0.99 | 0.874873 (a new record) |
| 0.95 | 0.874536 |
| 0.75 | 0.872853 |
| 0 (density hypothesis for the family) | 0.866667 = 13/15 |

- Removing **1% of the loss** near the critical class beats the record.
- **13/15 is the method's floor.** Even the full density hypothesis for this family
  stops at 13/15. Going below it needs a different method, not better counting.
- **Moment upgrades are weak.** A 10% longer prime length in the Möbius moment
  lowers R by 0.003, which is worth only about 0.0005. A 10% longer length in the
  fourth moment is worth about 0.00004.
- **Why the obvious tricks fail.** At the critical class R = 2/3 < 1, so any
  moment of L over the whole family (Cauchy–Schwarz or Hölder) loses to the
  pointwise bound. A gain has to count the bad characters themselves, as a
  zero-density estimate.

## What the count is, in N terms

The critical class counts characters ψ, the rings' turning patterns, for which
two detector words are large at the same time:

- the Möbius-weighted detector Σ μ(n)ψ(n)n^(−s): the class walk, turned by ψ;
- the unweighted detector Σ ψ(n)n^(−s).

Liu (§34.1 and §34.3) names "a relation between the large values arising from
different detector choices" and "a joint moment estimate for the detecting
polynomials" as changes that would move the system. In N, that is the class walk
and the plain chain being large together on the same ring. The stacking identities
(046, 047) relate exactly these two walks through the see-through words.

## Next

1. Read OpenAI §5 (simultaneous large values (5.5)) and §9 (the moments (9.1) and
   (9.4)) to see what the 2/3 at the critical class is made of.
2. Look for a joint estimate: does a large Möbius detector force structure on the
   unweighted detector at the same ψ, for example via μ = λ * (μ on squares) (047)?
3. Any saving η > 0 near δ ≈ 0.39, x = 1/2 is a new record of about 0.15·η.

Sources: Liu, arXiv 2610.12234 v2 (§18, §29, §30, §34); OpenAI, "The
Quasi-Riemann Hypothesis" (30 Sept 2026). The equations above are transcribed
from Liu's paper, and the numbers come from the rebuilt system.

## Status

Numerical reconstruction and sensitivity analysis, not a new detector
estimate or zero-free record. The later
[split audit](../050-swarm/codex-split-theory/README.md) and
[scalar certificates](../050-swarm/codex-scoreboard/README.md) distinguish
model predictions from analytic hypotheses.
