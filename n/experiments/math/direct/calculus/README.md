# Calculus in ε: the rate and the total

Written 2026-11-10. Proposal; `FTN.lean` is unchanged. No RH proof is claimed.

`Calculus.lean` (standard axioms only):

- `N.rate f t`: how fast f is changing at time t.
- `N.total f a b`: f added up over continuous time from a to b.
- `N.TotalFinite f a`: the total of f from a over all later time is finite.
- `rate_eps`, `total_eps`: ε is its own rate and its own total.
- `total_rate`, `rate_total`: the rate and the total undo each other.
- `total_turn`: a whole turn of τ totals zero.
- `birthAt_iff_total`: the births' law is one total being finite.

Its RH target fails with exactly one goal, for every δ > 0:

    TotalFinite (fun t => (birthPower ⌊t⌋₊ − t) ^ 2 / t ^ (2 + 2 * δ)) 1

## Numerical evidence (not proof)

`total_evidence.py` → `total-evidence-results.txt`: partial totals of that
exact integrand up to T = 10⁷ for δ = 0, 0.01, 0.05, 0.1, 0.25. For δ > 0 the
growth per factor of 10 in T shrinks (0.0017 at δ = 0.25, 0.145 at δ = 0.1);
at δ = 0 the total keeps growing by about 3 per factor of 10.

`total_error.py` → `total-error-results.txt`: the plain total of the error,
∫₁ˣ (power − t) dt, divided by x^(3/2). It stays between −0.92 and −0.71 for
the births and between −0.20 and +0.02 for the full product up to 10⁷. That
single-power form is classical but is not connected to RH in Lean here.

Build needs `n/experiments/math/direct/births` and `n/experiments/math/direct/epsilon` first.

## The gap with no discount: the births' total (2026-11-10, later)

`TotalLaw.lean`, `BirthTotal.lean`, `RHTotal.lean` (standard axioms only):

- `M_eq_total`: for Re s > 1, the transform of the error is (s + 1) times the
  transform of its total. The total is traded for the rate across the jumps at
  the lifts, using the right-hand rate.
- `RH_of_total`: if the product's error, added up from 1 to t, stays within
  C·t^(3/2), the Riemann Hypothesis follows.
- `abs_A_sub_Ab_le`: later lifts add at most a t^(3/2) share to the total.
- `RH_of_birthTotal`, `N.RH_of_birthTotalLaw`: the same from the births alone.

`RHTotal.lean` is the RH target. It fails with exactly one goal:

    ∃ C, ∀ t ≥ 1, |total (fun x => birthPower ⌊x⌋₊ − x) 1 t| ≤ C * t ^ (3/2)

There is no δ and no discount. `Calculus.lean` now holds only the definitions
and the earlier `birthAt_iff_total`; its δ-form target is superseded by this.
Numerics for this exact quantity are in `total-error-results.txt`: the births'
total over t^(3/2) stays between −0.92 and −0.71 up to 10⁷.

Build order: `127-boom-bust` chain, `TotalLaw`, `BirthTotal`; then with
`n/experiments/math/direct/births` and `n/experiments/math/direct/epsilon`: `Calculus`, `RHTotal`.

## The failing theorem, with no "for all": the growth of the births' total

`RHGrowth.lean` (standard axioms only):

- `N.birthTotal t`: the births' power minus the time, added up over continuous
  time from 1 to t.
- `N.growth f`: the power of the time that f grows like.
- `RH_of_growth`: `growth birthTotal ≤ 3/2` gives Mathlib's `RiemannHypothesis`.

The target `riemann_hypothesis : RiemannHypothesis` in that file is Mathlib's
statement (declared in `Mathlib.NumberTheory.LSeries.RiemannZeta`). Compiling
it gives exactly one error, the unsolved goal

    ⊢ N.growth N.birthTotal ≤ 3 / 2

and no `sorry`, `admit` or added axiom appears anywhere in the chain. This
supersedes the `∃ C, ∀ t` form in `RHTotal.lean`, which is kept and still
implies RH (`TotalLaw.lean` now proves the growth form, `RH_of_totalGrowth`,
and derives the constant form from it).

Time in the failing goal is t only: ball 1 at time t is ε^(i·τ·t). The earlier
log-clock rewriting of growth was removed.

`RHGrowth.lean` now defines growth with ε as the only thing raised to a power:
`N.timePower t` is the power of ε that equals the time, and `N.growth f` is the
least p such that f at time t stays within a constant times
ε ^ (p * timePower t). The failing goal is unchanged in form:
`N.growth N.birthTotal ≤ 3 / 2`.

## Names (2026-11-10, later)

The FTN-level names are now `N.derivative`, `N.integral`, `N.IntegralFinite`
and `N.birthIntegral` (earlier called rate, total, TotalFinite, birthTotal in
the sections above). The failing goal in `RHGrowth.lean` reads

    ⊢ N.growth N.birthIntegral ≤ 3 / 2

`N.birthIntegral` now starts at time 0. `birthIntegral_eq_Ab` proves that starting
at 0 or at 1 differs only by a constant (the part before the first tick), so the
growth and the bridge to RH are unchanged.

## Limits, derivatives and integrals defined in FTN (2026-11-10, latest)

`Calculus.lean` no longer renames the standard objects. It defines, from the
same limit ε is defined by:

- `N.limit s`: what the readings s 0, s 1, s 2, … settle to (`eps_eq_limit`:
  ε is the limit of the root of the product).
- `N.derivative f t`: the limit of the change of f over a shrinking step.
- `N.integral f a b`: the limit of the sums of f over finer and finer steps.

Proved: `derivative_eq` (it is the standard derivative where that exists),
`derivative_eps`, `integral_eps` (ε is its own derivative and integral),
`integral_eq` (it is the standard integral for a difference of two rising
readings) and `integral_birth` (so for the births' power minus the time).
The earlier δ-discount theorem `birthAt_iff_total` was dropped from this file.

## The failing theorem, for any time t

`RHIntegral.lean` is the current target. `N.birthIntegral t` is FTN's integral
from 0 to t of (the births' power minus the time); `N.timePower t` is the power
of ε equal to the time. It fails with exactly one goal:

    ⊢ ∃ C, ∀ t, 0 < t → |birthIntegral t| ≤ C * ε ^ (3/2 * timePower t)

`RH_of_birthIntegralLaw` proves this gives Mathlib's `RiemannHypothesis`
(standard axioms only). No limit at infinity appears in the statement. The
growth form in `RHGrowth.lean` and the constant form in `RHTotal.lean` remain
and also give RH.
