# Auxiliary scalar calculus and its RH bound

Written 2026-11-10. Extends `n/experiments/math/direct/ftn-proper/FTNCalculus.lean`.

Scope correction: this file constructs an auxiliary function of two real
integration limits. It does not define partial differentiation with respect
to prime bases, and `spinAt` is a step function of derived readings, not a
continuous individual spin. The equality to the existing RH bound at integer
times is proved; equivalence to the conversation's proposed integral of the
native origin composition `p^(t·τ) · q^(t·τ)` is not. The later projection
target is in `../pair-projection`.


`MultiCalculus.lean` (standard axioms only):

- `partial₁`, `partial₂`: the derivative in one variable, the other held still.
- `integral₂ f s t`: the integral over two variables, up to s in the first and
  t in the second.
- `spinAt x`: the scalar reading `spin (floor x + 1)`, held across an interval.
- `force t`: the primitive of those held readings. `force_nat`: at a natural
  endpoint it is the walk. `derivative_force`: its right derivative is `spinAt`.
- `integral₂_spin`: the two-variable integral of the ordinary scalar product
  `spinAt a * spinAt b` equals the ordinary product `force s * force t`.
  Neither multiplication denotes origin-meeting composition.
- `partial₁_pairs`, `partial₂_partial₁_pairs`: the differential equation it
  solves. Its derivative in the first endpoint is `spinAt s * force t`, and
  the derivative of that in the second endpoint is `spinAt s * spinAt t`.
- `integral₂_spin_nonneg`: on the diagonal it is never negative.
- `pairIntegral_of_one_le`: with room for a second power of time or more, the
  law holds (plain counting).
- `RH_of_pairIntegralLaw`: if on the diagonal it stays within time, the Riemann
  Hypothesis follows.

`RHPairs.lean` is `riemann_hypothesis : RiemannHypothesis` (Mathlib's
statement). After applying `PDEEnergy.pde_inequality_of_ticks` (in namespace `N`),
it fails with exactly one goal at natural-number ticks, for 0 < δ < 1:

    ⊢ ∃ C, ∀ (n : ℕ), 1 ≤ n,
        integral₂ (fun a b => spinAt a * spinAt b) n n ≤ C * (n : ℝ) ^ (1 + δ)

The variables here are real integration endpoints. Prime-coordinate calculus
at one shared physical time is separately implemented in
`../ftn-proper/FTNBaseCalculus.lean`; this file is not that construction.

Build order: everything for `FTNCalculus`, plus `src/math/GRH/RHBridge`,
`Statements`; then `MultiCalculus`, `PDEEnergy`, `RHPairs`.


## Proved PDE reduction

`PDEEnergy.lean` uses the existing `spinAt`, `force`, `integral₂`, and
right-derivative definitions without changing FTN.

- `force_affine_on_tick` integrates the source exactly on each tick interval.
- `force_interpolate_tick` writes the solution using its two endpoint values.
- `pde_inequality_between_ticks` proves that for powers between 0 and 2,
  the squared-force inequality at both endpoints implies the inequality
  throughout the interval, with the same constant and the same power.
- `pde_inequality_of_ticks` lifts the tick inequalities to every real time.

`RHPairs.lean` applies the last result after discharging the already-proved
large-power case. The remaining natural-number endpoint inequality is
still unproved. No improvement in its required growth exponent is claimed.
All new supporting theorems compile with only `propext`, `Classical.choice`,
and `Quot.sound`; the existing unconditional RH target still fails openly.
