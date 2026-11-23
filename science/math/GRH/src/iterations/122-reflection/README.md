# 122: the gap as reflection positivity across home (the Big Bang)

## Statement

- **The mirror across home:** mir(f)(x) = conj f(−x), f reflected through x = 0 (home, the Big Bang);
  "the universe before the Big Bang is our mirror image" (physics MODEL.md). It is the movie's mirror
  S6 (lib/mirror.n1) read on configurations, and Zeta23's `EF.tilde` exactly.
- **The universe's weight** on a test function k: home and mirror (pole terms at ±i/2), minus the
  births (each n read at ±log n with weight Λ(n)/√n), plus space's slowing (the Γ term). It is
  Zeta23's `EF.literatureRHS` exactly.
- **Reflection positivity:** every pole-free configuration, paired with its own mirror image
  (f ⋆ mir f) through the universe's weight, has energy ≥ 0.

    RH_iff_reflection_positive : RiemannHypothesis ↔ ReflectionPositive

## Proved

Lean (`Reflection.lean`, axioms `propext`, `Classical.choice`, `Quot.sound` only):
`mirror_mirror` (the mirror is its own inverse), `mirror_poleFree` (the mirror of a pole-free
configuration is pole-free: the mirror's transform at ±i/2 is the conjugate of f's at ∓i/2),
`universeWeight_eq` (the weight term by term), `weil_eq_reflection` (Weil's pairing W(f, f) is the
universe's weight on f ⋆ mir f), `RH_iff_reflection_positive`.

N1 (`reflection.n1`, 10 theorems, N1 kernel): the statement in N's terms with marks mir, pairw,
weight, polefree, nonneg, reflpos; the imported Lean facts (layer import, named after their Lean
theorems, checked by Lean, not N1-package receipts); `reflpos.at`, `reflpos.mirror` (reflecting a
configuration keeps its energy non-negative), `reflpos.twice` (mir(mir F) pairs like F),
`rh.iff.reflect.forth/back`.

    N1_PATH=src/iterations/122-reflection python3 N/src/lang/n1.py check reflection

## Piece by piece (`Places.lean`, Lean, standard axioms only)

Time is the product of every prime's circle and space is the prime at infinity (MODEL.md); the weight
splits the same way:

- `births_eq_circles`: the births regroup by prime circle, circle_p(k) = Σ_{j≥1} (log p/p^{j/2})
  (k(j log p) + k(−j log p)), the circle of p with its tower p, p², …;
- `weight_pieces`: weight = home and mirror − Σ_p circle_p + space;
- `homeMirror_zero`: home and mirror vanish on a pole-free configuration paired with its mirror;
- `reflection_iff_space`: **reflection positivity ⇔ for every pole-free configuration paired with its
  mirror, space's energy ≥ the prime circles' energy** (`SpaceBeatsCircles`).

- `space_energy`: space's energy on f paired with its mirror is (1/2π) ∫ |F(r)|² · (space's slowing at r) dr;
- `circles_vanish`: a curve reaching less than log 2 from home sees no prime circle;
- `short_reach`: for such curves, positivity is exactly ∫ |F(r)|² · (space's slowing at r) dr ≥ 0:
  space alone (the base chunk; the window up to log 2 is Connes–Consani's case).

## Status

The gap, stated exactly in N's terms: the universe is reflection-positive across home. Lean-checked
equivalence with RH (Weil's criterion read through the mirror). Reflection positivity, equivalently SpaceBeatsCircles, is the open step.
RH is not proved here.
