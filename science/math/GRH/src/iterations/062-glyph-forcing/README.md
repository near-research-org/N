# 062 — Glyph forcing: positivity regenerates the glyphs

In N the next glyph is the first word not built from the earlier ones. This note finds the
same rule in Weil positivity. Start from the chain side alone and grow the support. Each
time positivity fails, the only way to restore it is a new glyph, and the only sizes that
work form a tiny window whose lower edge sits just below the next prime.

## The semilocal forms

W_k = the chain side (archimedean place, poles) plus the first k glyphs with all their
powers, at support S = 2L. For S < log p_{k+1} this is exactly Weil's form, which is
Connes' semilocal picture with the places {∞, 2, …, p_k}.

## Where each W_k fails (numerics; S* drift down slowly with the basis and are converging)

| form | next glyph enters | W_k fails at S* | overshoot | λ = e^(S*/2) |
| --- | --- | --- | --- | --- |
| W_0 = chain alone | log 2 = 0.6931 | 0.8209 (J = 80; 0.8226, 0.8216 at J = 48, 64) | +0.128 | 1.507 |
| W_1 = chain + ◆ | log 3 = 1.0986 | 1.1448 (J = 80; 1.1472, 1.1458 at J = 48, 64) | +0.046 | 1.773 |
| W_2 = chain + {2, 3} | log 5 = 1.6094 | 1.6331 (J = 36, 96 digits; 1.6426 at J = 24) | +0.024 | |
| W_3 = chain + {2, 3, 5} | log 7 = 1.9459 | 1.9642 (J = 36, 96 digits; 1.9752 at J = 24) | +0.018 | |

For W_0 and W_1 the t-space cutoff must grow with the basis (`control*.py`). With the default
cutoff, J ≥ 64 loses the high-frequency part of the chain side, and the full Weil form reads
≈ 10⁻¹⁴ at every support. With the cutoff tripled the thresholds converge as listed. They do
not converge to log p. In particular, the chain-alone form stays positive up to λ ≈ 1.507,
beyond Connes–Consani's √2.

The overshoot shrinks from glyph to glyph: 0.128, 0.047, 0.024, 0.018. Heuristically, W_k fails
once the missing glyph's (indefinite) term beats λ_min, and λ_min at the entry falls doubly
exponentially, so the overshoot should go to 0.

W_0 is positive at S = log 2 (Connes–Consani prove this, for the interval [2^(−1/2), 2^(1/2)])
and fails shortly after. Each W_k survives a little past the entry of the next glyph, then
needs it.

## What restores positivity (`force_scan.py`, `probe.py`, `hiforce.py`)

Add one new glyph of size q (words q, q², …, weight log q) and scan every q from the last
glyph up to e^S:

| base | support S | the only admissible q | relative to the prime |
| --- | --- | --- | --- |
| chain alone | 0.9 | [1.999732, 2.033033] | [−1.3e−4, +1.7e−2] |
| chain alone | 1.0 | [1.999988, 2.005814] | [−5.9e−6, +2.9e−3] |
| chain + ◆ | 1.2 | [2.999914, 3.005489] | [−2.9e−5, +1.8e−3] |
| chain + ◆ | 1.25 | [2.999993, 3.000685] | [−2.2e−6, +2.3e−4] |
| chain + {2, 3} | 1.6726 | [4.99999427, 5.00040818] | [−1.2e−6, +8.2e−5] |
| chain + {2, 3, 5} | 2.0052 | [6.99999944, 7.00005950] | [−8.1e−8, +8.5e−6] |
| chain + {2, 3} (J = 36) | 1.6631 | [4.99999222, 5.00045258] | [−1.6e−6, +9.1e−5] |
| chain + {2, 3, 5} (J = 36) | 1.9942 | [6.99999988, 7.00001129] | [−1.8e−8, +1.6e−6] |

In every scan the admissible set is a single window containing the prime, and the prime sits
just above its lower edge. **The next glyph is the smallest size that restores positivity,**
in the limit of large support, exactly as in N it is the smallest word not built from earlier
ones. Caveat: the scans are on grids, so windows narrower than the grid spacing elsewhere
cannot be excluded; the λ profiles show no other near-positive bump.

**The weight is forced too** (`weight_forcing.py`). Let the first glyph have size q and a free
weight w on all its powers. For each q the admissible w form an interval, because λ_min is
concave in w. At S = 1.0, no weight works for any q away from 2. At q = 2 the admissible
interval is w ∈ [0.670499, 0.693217], and the true weight log 2 = 0.693147 sits 7·10⁻⁵ inside
its upper edge.

The second glyph's weight is forced the same way (`weight_forcing2.py`). Base chain + ◆, new
glyph of size q with free weight: at S = 1.25, no weight works for q = 2.99 or 3.01. At q = 3 the
admissible interval is w ∈ [1.089740, 1.098709], and log 3 = 1.098612 sits 10⁻⁴ inside its upper
edge.

**Extremal pattern: each glyph is as small and as heavy as positivity tolerates.** Its size sits
at the lower edge of its window and its weight at the upper edge. More glyph mass at small scale
breaks positivity at once. The integers saturate "chain side ≥ glyph side", which in spectral
terms is 061's statement that Weil's spectrum vanishes between the zeros.

## Why: rigidity, and positivity cannot be patched

Write Q_B for Weil's form of a glyph system B that differs from the integers by a summable
change D of glyph sizes and weights (Σ |Δweights| n^(−1/2) < ∞; for example, resizing finitely
many glyphs). In t-space, D(t) is an almost-periodic sum of cosines with no constant term.

**(a) Rigidity, under RH.** By 061, Weil's spectrum for the integers is exactly 0 between the
zeros. If D ≠ 0 it is negative on some interval: `NudgeRigidity.lean` proves this exactly
(`nudge_rigid`: a cosine sum with distinct positive frequencies that is ≥ 0 everywhere is 0;
`nudge_rigid_summable`: the same for absolutely summable series, which covers resizing a glyph
together with all its powers; `nudge_rigid_approx`: if it is ≥ −ε then every |c_k| ≤ 4ε). Take test functions concentrated on that interval
and vanishing at the zeros in it. Then Q_B < 0 at large support. So under RH the integers are
the only Weil-positive system in their summable neighbourhood, and the windows above must
shrink to the primes.

**(b) Off-line zeros cannot be patched (sketch).** Suppose ζ has a zero at 1/2 + δ + iγ with
δ > 0. Test functions f ≈ e^(δ|u|) sin(γ|u|) on [−L, L], made orthogonal to the pole
direction, give Q(f)/‖f‖² ≈ −e^(2δL)/(2δ). The real zeros contribute only O(L·e^(2δL)). So
inf Q/‖f‖² = −∞. A summable change D moves the form by at most 2 Σ|Δc| ‖f‖², a bounded amount.

**Test of (b) on a function with off-line zeros** (`dh.py`). The Davenport–Heilbronn function
has a functional equation of the same kind as ζ's (Γ-factor (5/π)^(s/2) Γ((s+1)/2)) but no Euler
product, and a zero at 0.808517 + 85.699348 i (δ = 0.3085). Its Weil form, in a basis modulated
at that height, against ζ's in the same basis:

| L | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| λ_min, ζ | ≈ 0 | ≈ 0 | ≈ 0 | ≈ 0 | ≈ 0 | ≈ 0 | ≈ 0 |
| λ_min, Davenport–Heilbronn | +1.1e-4 | −0.29 | −3.19 | −9.45 | −21.6 | −46.3 | −92.4 |
| local slope of log(−λ_min) | | | | 1.05 | 0.83 | 0.71 | 0.68 |

ζ stays at the discretization floor (|λ| ≲ 5·10⁻⁴). The Davenport–Heilbronn slope approaches
2δ = 0.617 from above, and the size is of the predicted order e^(2δL)/(2δ) (122 at L = 7,
observed 92). The values are stable in the basis (J0 = 12 and 14 agree to 3%).

**Consequences.**
- RH ⇔ some system in the summable neighbourhood of the integers is Weil-positive ⇔ the
  integers are, and then it is the integers (a).
- **RH ⇔ Weil's form is bounded below uniformly in support:** Q(f) ≥ −C‖f‖² for some C.
  With words up to x = e^(2L), the negative part grows like x^(Θ−1/2), the same exponent as the
  walk M(x)/√x of 047.

**Correction to 059.** 059 said no proof can be robust. That holds only for proving the
exact positivity directly. RH has robust equivalents, statements with slack that survive
glyph perturbations: the walk bound M(x) = O(x^(1/2+ε)) (047/048), and the semi-boundedness
above. A resized-glyph system has the same zeros as ζ in Re s > 0, plus a lattice on Re s = 0
from the moved Euler factor. Its walk bound therefore still holds iff RH, while its Weil
positivity fails because of that lattice (059 §3).

## Honest status

- **Proved in Lean:** `nudge_rigid`, `nudge_rigid_approx`, `nudge_rigid_summable`, with
  standard axioms only.
- **Numerics:** double precision for 2 and 3, 96-digit arb/mpmath for 5 and 7. Exploratory,
  not certified. The S* values are basis-dependent upper bounds.
- (b) is confirmed numerically on Davenport–Heilbronn (exploratory, double precision).
- **(a) and (b) are sketches** with standard explicit-formula estimates, not formalized. (b)
  needs the usual care with other off-line zeros of the same real part.
- Forcing shows the integers are the only candidate; whether the
  candidate wins is still RH.
