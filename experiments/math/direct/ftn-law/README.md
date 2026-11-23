# The gap in FTN.lean's own terms

**Historical implementation record.** The user later rejected the invented
`own` notation. This file records the earlier Lean change; it must not be read
as evidence that its displayed law is in the user's accepted FTN syntax.
See `inventions/n/NOTATION.md` for the corrected source of notation.

Written 2026-11-10. This changes `FTN.lean` itself, at Pedro's instruction.

## What changed in FTN.lean

Added, right after the product:

- `N.ε`: the base of time. The limit of the t-th root of the product.
- `N.own b`: a base's own number, the power of ε that equals it.

Changed:

- `N.ProductLaw` no longer uses θ, C or `Real.exp`. It now reads: the least a
  for which `own (product t) − t` stays within a constant times
  `ε ^ (a * own t)` is at most 1/2. In words: everything the spins have
  composed by time t is ε ^ t, with ε's exponent off by no more than
  ε ^ (½ × t's own number).

Nothing else in `FTN.lean` changed. `product_bounds_iff` and the other laws are
as before.

## Proved (standard axioms only)

`ProductLawBridge.lean`: `spinLaw_of_productLaw` and
`RH_of_productLaw : ProductLaw → RiemannHypothesis`, for the new definition.

`RHLaw.lean` is `riemann_hypothesis : RiemannHypothesis` (Mathlib's statement).
It fails with exactly one goal, `N.ProductLaw` unfolded:

    ⊢ sInf {a | (fun t => own (product t) − t) =O[atTop] fun t => ε ^ (a * own t)} ≤ 1 / 2

## Knock-on effects

- `experiments/math/direct/epsilon/Epsilon.lean` and
  `experiments/math/direct/ftn-proper/FTNCalculus.lean` no longer define ε and `own`;
  they use `FTN.lean`'s. Both recompile.
- `experiments/math/GRH/src/iterations/093-ftm/RH.lean` (historical) uses the old shape of
  `ProductLaw` in `spinLaw_of_productLaw` and `productLaw_iff_law`; those two
  no longer match and have not been updated.
- `.build/FTN.olean` in the repo is from before this change; `check.py`
  rebuilds it.

Build order: `127-boom-bust` chain, `docs/direct/births/Births`,
`docs/direct/epsilon/Epsilon` (needs `MuPNT`), then `ProductLawBridge`,
`RHLaw`.
