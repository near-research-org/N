# FTN calculus in two variables, and the gap in it

Written 2026-11-10. Extends `research/direct/ftn-proper/FTNCalculus.lean`.

`MultiCalculus.lean` (standard axioms only):

- `partial₁`, `partial₂`: the derivative in one variable, the other held still.
- `integral₂ f s t`: the integral over two variables, up to s in the first and
  t in the second.
- `spinAt x`: the spin of the tick in progress at time x.
- `force t`: the integral of the spins up to t. `force_nat`: at a tick it is the
  walk. `derivative_force`: its derivative is the spin.
- `integral₂_spin`: the two-variable integral of two spins composed is
  `force s · force t`: the force composed with itself.
- `partial₁_pairs`, `partial₂_partial₁_pairs`: the differential equation it
  solves. Its derivative in s is the spin at s times the force at t, and the
  derivative of that in t is the two spins composed.
- `integral₂_spin_nonneg`: on the diagonal it is never negative.
- `pairIntegral_of_one_le`: with room for a second power of time or more, the
  law holds (plain counting).
- `RH_of_pairIntegralLaw`: if on the diagonal it stays within time, the Riemann
  Hypothesis follows.

`RHPairs.lean` is `riemann_hypothesis : RiemannHypothesis` (Mathlib's
statement). It fails with exactly one goal, for 0 < δ < 1:

    ⊢ ∃ C, ∀ t ≥ 1, integral₂ (fun a b => spinAt a * spinAt b) t t ≤ C * t ^ (1 + δ)

No 1/2 appears. Only two variables are done here, not any number.

Build order: everything for `FTNCalculus`, plus `math/GRH/RHBridge`,
`Statements`; then `MultiCalculus`, `RHPairs`.
