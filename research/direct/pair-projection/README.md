# The pairs, continuous

Written 2026-11-10. This replaces the stepped reading in
`research/direct/multi-calculus` (which used the spin of each tick, +1, −1 or 0).

The arrows of reach R are ε ^ (i·τ·a/n) for ticks a < n ≤ R sharing no spin at
the origin. Each is a continuous direction.

`PairProjection.lean` (standard axioms only):

- `sum_arrows`: the force is the total of the arrows.
- `ball_mul_conj`: one arrow against another is the projection, the cosine of
  the turn between them. A continuous amount between −1 and +1.
- `pairProjection R`: over every two arrows, the projection of one on the other.
- `pairProjection_eq`: it is the force composed with itself.
- `RH_of_pairProjectionLaw`: if it stays within time, the Riemann Hypothesis
  follows.

Its target `riemann_hypothesis : RiemannHypothesis` fails with exactly one goal,
the law. No +1, −1, 0 and no 1/2 appear in the statement.

Build order: `math/GRH/RHBridge`, `Statements`,
`research/direct/staircase/SpinProjection`, then `PairProjection`.
