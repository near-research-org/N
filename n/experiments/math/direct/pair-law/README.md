# The gap with no half in it: the pairs stay within time

Written 2026-11-10. Nothing here is imported from the statement of RH.

FTN's own objects (`n/experiments/math/direct/staircase/Alignment.lean`):

- `count t`: each spin with itself, added up to time t. Proved: at most t.
- `pairs t`: each spin with every other spin, added up to time t.
- `walk_sq`: force² = count + 2·pairs. Proved.

`PairLaw.lean` (standard axioms only):

- `N.PairLaw`: the pairs at time t stay within time itself (within a constant
  times any power of t above the first).
- `RH_of_pairLaw : PairLaw → RiemannHypothesis`.

Its target `riemann_hypothesis : RiemannHypothesis` fails with exactly one
goal, `PairLaw`. The number 1/2 does not appear in the law. It comes out of the
square in `walk_sq`: if the pairs stay within time, force² stays within time,
so the force stays within the root.

Build order: `src/math/GRH/RHBridge`, `Statements`,
`docs/direct/staircase/WalkLawBridge`, `Alignment`, then `PairLaw`.
