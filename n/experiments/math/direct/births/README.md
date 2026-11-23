# The gap on the births alone

Written 2026-11-10. `FTN.lean` is unchanged. No RH proof is claimed.

The product's wobble counts every lift: first lifts (births), second lifts,
third lifts. Numerically the births grow like the time, second lifts like its
root, third lifts like its cube root.

`Births.lean` (standard axioms only):

- `abs_wobble_sub_birthWobble_le`: later lifts move the wobble by at most 2u.
- `wobbleAt_iff_birthAt`: for every decay, the product's wobble has finite
  energy exactly when the births' own wobble does. Later lifts are harmless.
- `RH_of_spinLaw`: the product's law gives RH. This is the energy leg of
  `n/experiments/math/GRH/src/iterations/127-boom-bust` and `093-ftm`, compiled unchanged
  against the current `FTN.lean`.
- `RH_of_birthLaw`: the births' law alone gives RH.

`RHBirths.lean` is the RH target through it. It is expected to fail with
exactly one goal, for every ε > 0:

    IntegrableOn (fun u => N.birthWobble u ^ 2 * Real.exp (-2 * ε * u)) (Set.Ioi 0)

`N.birthWobble u` is (weighted count of births up to e^u − e^u) / e^(u/2).
Still equivalent in strength to RH.

Build order: `BoomReflect`, `NoZero`, `Mellin`, `Final`, `Energy` from
`127-boom-bust`, then `Births.lean`, then `RHBirths.lean`.

## In powers of ε

`BirthsEps.lean` states the same law with ε (the base, defined from the births
in `n/experiments/math/direct/epsilon/Epsilon.lean`) and the growth rate written δ:
`birthAt_iff_eps`. Its RH target fails with exactly one goal, for every δ > 0:

    IntegrableOn (fun u => ((θ (ε ^ u) − ε ^ u) / ε ^ (u / 2)) ^ 2 * ε ^ (−2 * δ * u)) (Set.Ioi 0)

No `e` appears in the statement. Build needs `Epsilon` (and so `MuPNT`) as well.

## Named in FTN's terms: the births' product and its power

`BirthProduct.lean` (standard axioms only):

- `N.birthProduct t`: every ball born by tick t (`N.births t`), multiplied.
- `N.birthPower t`: the power of ε that equals the births' product.
- `birthProduct_eq`: `birthProduct t = ε ^ birthPower t`.
- `birthPower_eq_theta`: the power is the sum over the balls born of the
  power of each period (what the earlier files call θ).
- `birthAt_iff_power`: the births' law stated with these and ε only.

Its RH target fails with exactly one goal, for every δ > 0:

    IntegrableOn (fun u => ((birthPower ⌊ε ^ u⌋₊ − ε ^ u) / ε ^ (u / 2)) ^ 2 * ε ^ (−2 * δ * u)) (Set.Ioi 0)

## The failing theorem, in FTN's notation only

`BirthProductLaw.lean` states the law the way `FTN.lean` states `ProductLaw`,
for the births alone and with ε:

    def BirthProductLaw : Prop := ∀ θ, 1/2 < θ → ∃ C, ∀ t : ℕ, 1 ≤ t →
        ε ^ (t − C * t ^ θ) ≤ birthProduct t ∧ birthProduct t ≤ ε ^ (t + C * t ^ θ)

`RH_of_birthProductLaw` proves this gives RH (standard axioms only). The RH
target in this file fails with exactly that goal for a given θ > 1/2. Nothing
in the failing statement is outside FTN: ticks, the births' product (from
`N.births`), and ε (defined from the births). `BirthProduct.lean` now holds
only the definitions; its earlier log-clock target was superseded by this one.
