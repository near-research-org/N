# The spin as a sum of projections, and the staircase of arrows

Direct derivation from Pedro's discussion on 2026-11-10. `FTN.lean` and
`n/experiments/math/GRH/RH.lean` are unchanged. No RH proof or new bound is claimed.

## Lean-checked (standard axioms only)

`SpinProjection.lean`
- `spin_eq_sum_ball`, `spin_eq_sum_cos`: at every tick n ≥ 1 the spin is the sum
  of `ball n a = e^(iτ·a/n)`, equivalently of cos(τ·a/n), over the earlier ticks
  a < n that share no home ball with n (`a.Coprime n`).
- `walk_eq_sum_ball`: the walk is the total of those arrows up to the reach.
- `lap_sum`: a ball's whole lap sums to zero.

`Staircase.lean`
- `staircase_eq`: the number of arrows a/n in (0, x] is Σ ⌊m·x⌋ · walk(T/m).
- `deviation_eq_sawtooth`: staircase minus the straight line is
  −Σ walk(T/m) · frac(m·x).
- `wave_one`: τ · ∫₀¹ deviation · sin(τx) dx = walk(T).

`RHStaircase.lean` is a copy of `n/experiments/math/GRH/RH.lean` with `wave_one` applied. It is
expected to fail with exactly one unsolved goal, for 0 < ε < 1/2:

    ∃ C, ∀ n ≥ 1, |τ · ∫₀¹ deviation n x · sin(τ·x) dx| ≤ C · n^(1/2 + ε)

This is the same inequality as the open goal in `RH.lean`, restated; `wave_one`
is an equality, so the gap is unchanged in strength.

These identities are classical (Ramanujan sums, Farey fractions, Franel 1924).
What is new is that they are checked against FTN's own definitions.

## Numerics (floating point or exact at finite reach; not proofs)

- `spin_projection.py` → `results.txt`: the identity for n ≤ 3000; the walk as a
  total of arrows to reach 4000; turning the clocks by a sin or cos law breaks
  the births; the log-clock projection at the first zero heights.
- `three_values.py`: why the total is only ever +1, −1 or 0.
- `staircase.py` → `staircase-results.txt`: sawtooth and sine-wave identities;
  mean-square deviation ≈ 0.2 × reach up to reach 20000.
- `cross_ball.py` → `cross-ball-results.txt`: each ball's own wobble against the
  whole staircase's.

## Build

Compile in order with the pinned Mathlib and a built `FTN.olean` on `LEAN_PATH`:
`SpinProjection.lean`, `Staircase.lean`, then (with `RHBridge` and `Statements`
from `n/experiments/math/GRH`) `RHStaircase.lean`.

## The gap in continuous form

`WalkLawBridge.lean` extracts the energy leg unchanged from
`n/experiments/math/GRH/src/iterations/093-ftm/RH.lean` and proves, against the current
`FTN.lean` and `RHBridge.lean`, standard axioms only:

- `N.RH_of_walkLaw`: FTN's own continuous law `N.WalkLaw` gives RH.
- `N.swayAt_of_half_lt`: the law holds for every ε > 1/2.

`RHContinuous.lean` is the RH target stated through it. It is expected to fail
with exactly one unsolved goal, for 0 < ε ≤ 1/2:

    IntegrableOn (fun u => N.sway u ^ 2 * Real.exp (-2 * ε * u)) (Set.Ioi 0)

Here `N.sway u` is the walk at time e^u divided by the root e^(u/2). This goal
asks only that an integral over continuous log-time is finite. It needs no
constant and no bound at each tick, so it is weaker in form than the goal in
`n/experiments/math/GRH/RH.lean`; 093 proves the two are equivalent.

Build order adds `WalkLawBridge.lean` (after `RHBridge`) and `RHContinuous.lean`.

## The gap narrowed to the attraction between pairs

`Alignment.lean` (standard axioms only):

- `walk_sq`: `walk n ^ 2 = count n + 2 * pairs n`. The squared force is the
  number of nonzero spins plus twice the sum, over pairs of ticks, of the
  product of their spins.
- `swayAt_iff_alignment`: the count's share of the sway's energy is finite for
  every ε > 0, so `SwayAt ε` holds exactly when the pairs' share is finite.
- `neg_half_le_alignment`: the pairs per unit time are never below −1/2.
- `swayAt_iff_attraction`: so only the positive part can carry infinite energy.

`RHContinuous.lean` now fails with exactly this goal, for 0 < ε ≤ 1/2:

    IntegrableOn (fun u => N.attraction u * Real.exp (-2 * ε * u)) (Set.Ioi 0)

`N.attraction u` is max(pairs at time e^u / e^u, 0). Still equivalent to RH.
Build order adds `Alignment.lean` after `WalkLawBridge.lean`.
