# 093 — Step 4: the square of the birth universe

Read against [083](../083-structure-map/README.md) (W4–W6), [091](../091-weil-steps/README.md)
(the law Square) and [092](../092-step1-frobenius/README.md) (step 1's count).

## N1 statement

The square's curves are the functions of growth: a smooth, compactly supported f on the log scale
of growing time gives the curve D_f. The graph Γ_λ of growing by λ is the point mass at λ. The
intersection of two curves is Weil's pairing, read on either side of the explicit formula:

    D_f · D_g  =  W(f, g)  =  Σ over zeros ρ, with multiplicity  (zero side)
                          =  poles + births + ruler                (prime side)

| on the square | in the pairing | source |
| --- | --- | --- |
| D_f · D_g | W(f, g) | `NWeilBridge.pair_explicit_formula` |
| Γ_λ · Δ (step 1's count) | the births term: Λ(λ) at λ = p^k | 092 (`isppw`, `vmappw`, `chpval`) |
| D · F₁, D · F₂ (home, mirror) | the pole terms at s = 1 and s = 0 | prime side of the formula |
| the genus terms Δ², Γ² | the ruler's (archimedean, Gamma) term | prime side of the formula |
| D · D is real | `square_im_zero` | `NWeilBridge` |
| D · D, zero side = prime side | `square_eq_primeQuadratic` | `NWeilBridge` |

## N proof: what is checked

`src/iterations/020-last-mile/rh-in-n/bridge/NWeilBridge.lean` proves, with no RH or explicit-formula
hypothesis, that W(f, g) converges absolutely, equals the explicit formula's prime side, and that
W(f, f) is real and equals the real prime-side quadratic. The November 4 AWS source check
(`src/provenance/check-20261104.json`) lists `NWeilBridge` as **passed**. It imports the explicit
formula from the `Zeta23` slice (`upstream/openai-slice`). **N1 package, November 6:** a fresh local build of `NWeilBridge.lean` (standard axioms only) and an N1
round trip of the six theorems: 63,405 declarations, audit and fresh-kernel replay passed, statements
and values identical, no `sorryAx`, axioms `propext`, `Classical.choice`, `Quot.sound`
(`n1-package/receipt.json`, request `N/src/requests/lean/weil-square.json`).

## What step 4 shows

1. **The square's pairing exists, unconditionally:** every curve D_f has an intersection with every
   other, and W5's numbers have their places: births (Γ · Δ, step 1), poles (the fibres), ruler (the
   genus terms).
2. **Γ_λ itself has infinite self-intersection.** A point mass is not a test function; at it the
   ruler's term diverges. Over a curve, Γ_F² = q(2 − 2g) is finite because the genus is finite; the
   birth universe has no finite genus (083). So 091's W7 cannot be run on D = rΓ_λ + sΔ directly.
   Run on smoothed curves D_f instead, W7 becomes positivity of D_f · D_f for every f that meets
   neither fibre.
3. **That positivity is step 5.** Hodge index on this square, for curves meeting neither fibre, is
   W(f, f*) ≥ 0: Weil positivity. 020 proves it equivalent to RH (`RH_iff_primeSide_nonneg`,
   `RH_iff_zeroSide_nonneg`; those files are blocked by external dependencies in the November 4 run,
   so their status there is historical).

## Status

Step 4: the square's intersection pairing is Weil's pairing, Lean-checked through `NWeilBridge`
(passed on AWS, November 4) and round-tripped into an N1 package (63,405 declarations, fresh kernel). Γ_λ's self-intersection is infinite, so the curve
proof's W7 runs only on smoothed curves, where it is step 5. Step 5 (Hodge index on the square) is
Weil positivity and remains open. RH is not proved here.
