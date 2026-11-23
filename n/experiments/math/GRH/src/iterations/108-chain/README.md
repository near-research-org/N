# 108 — The whole chain to the Riemann hypothesis, checked in Lean

`Chain.lean` proves Mathlib's `RiemannHypothesis` from exactly five named hypotheses. Everything else
in the chain is a checked theorem. Lean reports that `N.Chain.RH_of_chain` depends only on
`propext`, `Classical.choice` and `Quot.sound`: no `sorry`, no extra axioms.

## The chain

```
5.1, 5.2, 5.3  --hodge_index (proved here)-->  Hodge index on the square
               --hsquare-->                    Weil positivity on curves meeting neither fibre
               --hbridge-->                    Gaussian zero sums >= 0
               --RH_of_zeroSide_nonneg (020)--> RiemannHypothesis
```

| piece | status |
| --- | --- |
| `hodge_index`: 5.1 + 5.2 + 5.3 ⇒ D·D ≤ 0 whenever D·H = 0 (Grothendieck, Hartshorne V.1.9) | **proved in Lean here**, with real quantifiers |
| Weil's pairing equals the zero sum (`NWeilBridge.pair_explicit_formula`, 093) | **Lean**, imported |
| Gaussian zero sums ≥ 0 ⇒ `RiemannHypothesis` (`GaussianConverse.RH_of_zeroSide_nonneg`, 020) | **Lean**, imported; now builds (below) |
| **h51** (5.1): Riemann–Roch growth on the square | hypothesis: open |
| **h52** (5.2): effective curves meet the ample class positively | hypothesis: open (on the square; holds on each C_p) |
| **h53** (5.3): D + nH is ample when D·H = 0 | hypothesis: proved numerically on the cone of graphs and fibres (094); as an ampleness statement on the square it needs 5.2 |
| **hsquare**: the square is a surface whose pairing is Weil's, on curves meeting neither fibre | hypothesis: the pairing exists (093, 099); the surface structure carrying 5.1–5.3 is what 5.1 must build |
| **hbridge**: Weil positivity on compactly supported curves meeting neither fibre ⇒ positivity of the Gaussian zero sums | **proved in Lean** (`HBridgeApprox.hbridge`, below) |

So the chain is complete in Lean apart from 5.1 and 5.2, with three further named links: hsquare (the
surface that 5.1 builds), h53 (5.3 on that surface), and hbridge (a formalization of a known
criterion).

## Folded into the square: `RH_of_square`

`hsquare` is not a separate gap: it is the defining property of the object 5.1 builds. `WeilSquare`
bundles that object (curves, pairing, H, effective and ample curves) with the field `weil`: its
pairing is Weil's on curves meeting neither fibre. Then

    RH_of_square : (∃ S : WeilSquare, S.RiemannRoch ∧ S.Effectivity ∧ S.Ampleness) → hbridge → RiemannHypothesis

with standard axioms only. The chain's open content is now exactly: **a square carrying Weil's
pairing with 5.1 (Riemann–Roch) on it, 5.2 (effectivity), 5.3 (ampleness)**, and hbridge, a known
criterion being formalized separately.

## Conditional on 5.1 and 5.2 only: `RH_of_51_52`

With ampleness defined numerically (Nakai–Moishezon: positive square, positive on every nonzero
effective curve), **5.3 is a theorem given 5.2** (`WeilSquare'.ampleness_of_effectivity`): 5.2 says
effective curves meet H positively and every curve is bounded by H on them (on the cone of graphs and
fibres that bound is 094's `Twist`); with H·H > 0, D + nH is ample for large n. Then

    RH_of_51_52 : (∃ S : WeilSquare', S.RiemannRoch ∧ S.Effectivity) → hbridge → RiemannHypothesis

standard axioms only. The open mathematics in the chain is exactly **5.1 and 5.2 on a square carrying
Weil's pairing**; hbridge is a known criterion being formalized separately.

## The built square: conditional on 5.2 alone: `RH_of_52`

`theSquare` is built in Lean: curves are finite real combinations of H and the pole-free test functions,
H·H = 2, H·D_f = 0, and D_f·D_g = −Re W(f, g) (symmetrized), so `weil` holds by construction. A curve carries
sections when D·D > 0 (h⁰ = ½ D·D, 110). Then 5.1 is a theorem (`theSquare_riemannRoch`), and

    RH_of_52 : theSquare.Effectivity → hbridge → RiemannHypothesis

standard axioms only. On this square, 5.2's first half says: every curve with positive self-intersection meets
home + mirror. Curves made only of pole-free test functions meet them zero times, so it says no such curve has
positive self-intersection: Re W ≥ 0 on their span, Weil positivity. **5.2 is now the single open point of the
chain** (with hbridge, a known criterion being formalized).

## Making it build

- 020's criterion needed PrimeNumberTheoremAnd's Kadiri and Hadamard modules, never compiled in the
  slice: built with Lake (3,843 jobs, about 52 s; only missing modules were compiled).
- `WeilZeroSideProved`, `GaussianMaximizer`, `PhaseRecurrence`, `GaussianConverse` then compile.
- Importing both Weil sources in one file clashed: Zeta23 carries its own copy of PNT's `Rectangle`
  (`RectangleBorder`). The repo's compatibility overlay (020 `compatibility-overlay/build.py`) recompiles
  four Zeta23 adapters against canonical PNT, writing only to `bridge/pnt-build/`. With it first on the
  Lean path, `NWeilBridge` (standard axioms) and `Chain.lean` compile together.

```sh
O=N/src/.build/chain-overlay; export LEAN_PATH=$(cat $O/LEAN_PATH)
(cd src/iterations/108-chain && $(cat ../../../../../$O/LEAN) Chain.lean)
```

## Fresh-kernel replay

`RH_of_chain` and `hodge_index` round-tripped into an N1 package (request `N/src/requests/lean/chain-to-rh.json`):
62,559 declarations, audit and fresh-kernel replay passed, statements and values identical, no `sorryAx`,
axioms `propext`, `Classical.choice`, `Quot.sound` (`n1-package/receipt.json`).

## hbridge proved: `RH_of_52'`

`HBridgeZeros.lean`, `HBridgeGauss.lean`, `HBridgeFourier.lean`, `HBridgeApprox.lean` prove hbridge.
The Gaussian probe `u·e^{-u²/2a² - icu}` is truncated to compact support, two fixed compactly
supported functions with prescribed values at ±i/2 are subtracted to kill home and mirror, and
Weil's form of these pole-free approximants converges to the Gaussian zero sum (dominated
convergence over the zeros, weighted transform bounds on the strip |Im z| ≤ 1/2). Then

    RH_of_52' : theSquare.Effectivity → RiemannHypothesis

with axioms `propext`, `Classical.choice`, `Quot.sound` only. Build: `./build.sh` each module
in the order Zeros, Fourier, Gauss, Approx, Chain with `-o olean/M.olean`.

## Correction: `theSquare` effectivity is false; the cone square (P1)

`theSquare` defined effective as D·D > 0. That takes both halves of the positive cone: `-H` has
square 2 and H-degree −2. `theSquare_not_effectivity : ¬ theSquare.Effectivity` is proved, so
`RH_of_52'` holds only vacuously, and "5.1 discharged" was an artifact of that definition.

`ConeSquare`: effective := nonnegative finite combination of named curves `gen i` (fibres,
diagonal, graphs of the growing motion), defined without the pairing, as on C×C. Proved:

    ConeSquare.effectivity : P3 → P5 → toSquare.Effectivity
    RH_of_cone : ∀ S : ConeSquare, S.P3 → S.P4 → S.P5 → RiemannHypothesis

with P3 (each named curve meets H positively), P4 (Riemann–Roch onto the cone: 5.1 for this
effectivity) and P5 (the uniform twist bound |D·gen i| ≤ C·(gen i·H)). hbridge is proved.
Locality (P2: distinct named curves meet non-negatively) is not used by this implication;
it is a tool for P4.

## Correction: P4 onto named curves is false even over finite fields

Take a supersingular elliptic curve E over F_{p^2}. There Frobenius is multiplication by ±p, so every
Frobenius graph is the graph of an integer multiplication, and fibres plus graphs span only the
rank-3 lattice <F1, F2, Δ> in NS(E×E), which has rank 6. Pick δ ≠ 0 orthogonal to that span
(δ·δ < 0) and D = H + εδ: D·D = 2 + ε²δ·δ > 0 and D·H = 2 > 0, so P4 (in Lean's `ConeSquare.P4`
and in 112's N1 hypothesis) asks for a multiple mD in the cone of fibres and graphs. But mD has a
nonzero δ-component and the cone has none. So P4 fails on E×E, where Weil's theorem holds.

Weil's proof uses effective = **all** curves on C×C: Riemann–Roch produces curves that are not
combinations of graphs. Restricting P4 to pole-free D (D·H = 0) makes it true under RH, but then it
is Weil positivity itself. So `RH_of_cone` and `verita.hodge` are valid implications whose P4
hypothesis is too strong to be the route. The same obstruction blocks the smoothed-graph square
(graphs at every log(m/n), effective as limits): a single-test limit only matches a ratio, and
generic pole-free directions are not reached. What the chain needs is a notion of **actual curve**
on the square, not only graphs.

## Status

Lean-checked, standard axioms only: for any square carrying Weil's pairing on pole-free curves
with named curves satisfying P3, P4, P5, RiemannHypothesis holds. No concrete square with named
curves is built yet; P4 on it is the open content. RH is not proved here.
