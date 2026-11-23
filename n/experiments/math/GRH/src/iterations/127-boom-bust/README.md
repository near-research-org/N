# 127: the boom-and-bust law

**Pedro's law (src/economics/physics).** Energy is conserved, and intelligence/entropy rises through booms and
busts on ever higher levels. In the mathematics: the total value of the births up to x, ψ(x) = Σ_{n≤x} Λ(n)
(Chebyshev), follows the trend x, and its booms and busts around the trend stay within the square root
of the level: for every θ > 1/2, ψ(x) − x = O(x^θ).

**Goal of this folder.** Law ⇒ every zero is its own mirror (Mathlib's `RiemannHypothesis`) ⇒ positivity
at every reach (122 `RH_iff_reflection_positive`). This is the classical direction of a known
equivalence; the law itself is the open input.

Plan and progress (Lean, standard axioms only):

1. `Mellin.lean`: `LSeries_split`: for Re s > 1, Σ Λ(n)n^{−s} = s/(s−1) + s·M(s), M(s) = ∫_1^∞ (ψ(t) − t) t^{−s−1} dt.  **done**
2. `Mellin.lean`: `M_differentiableAt`: under the law, M is analytic on Re s > 1/2.  **done**
3. `NoZero.lean`: Z(s) = (s − 1)ζ(s) is entire (`differentiable_Zf`, `Zf_eq`).  **done**
4. `NoZero.lean`: `zeroFree_of_identity`: if Z·Φ + (s−1)Z' − Z = 0 on Re s > 1/2 with Φ analytic there,
   ζ has no zero there. At a zero of order n ≥ 1, dividing by (s − ρ)^{n−1} and letting s → ρ leaves
   (ρ − 1)·n·u(ρ) = 0.  **done**
5. `BoomReflect.lean`: `RH_of_zeroFree`: no zero with Re s > 1/2 ⇒ every non-trivial zero has Re s = 1/2 (the
   functional equation reflects the left half onto the right).  **done**

6. `Final.lean`: `identity_right` (Re s > 1, from Σ Λ(n)n^{−s} = −ζ'/ζ), extended to Re s > 1/2 by the identity
   theorem; `zeroFree_of_law`, `RH_of_law : Law → RiemannHypothesis`, and
   `reflection_positive_of_law : Law → ReflectionPositive` (positivity across home at every reach).  **done**

7. `Dial.lean`: `zeroFree_of_lawAbove`: for any σ in [0, 1), if the busts are O(x^θ) for every θ > σ, then ζ has no
   zero with real part above σ. The bust exponent and the zeros' real parts move together. Known
   unconditionally: busts are o(x) (the prime number theorem), which corresponds to σ = 1. No σ < 1 is
   known, so even a law with exponent 0.999 is open.  **done**

8. `Energy.lean`: **the equal split** (Pedro's notes: each zero's wave carries energy x^{2β}, and the line
   is 2β = 1, the same growth as the steady count x). `EnergyLaw`: ∫_1^∞ E(t)² t^{−2σ−1} dt < ∞ for every
   σ > 1/2, i.e. the busts' energy grows no faster than the level (rare large busts allowed). The births'
   ledger is now unconditional (`LSeries_split₀`, via Chebyshev's bound ψ(x) ≤ (log 4 + 4)x), and
   `M_differentiableAt_energy` gets analyticity from energy alone (2ab ≤ a² + b²). `RH_of_energy`,
   `reflection_positive_of_energy`.  **done**

**Status.** Lean-checked, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):
`Law → RiemannHypothesis` and `Law → ReflectionPositive`. The law itself, ψ(x) − x = O(x^θ) for every
θ > 1/2, is the single remaining hypothesis, and it is not proved. Classically it is equivalent to
every zero being its own mirror (the converse direction is not formalized here). The whole tower now
rests on Pedro's boom-and-bust law, or on its weaker energy form, the equal split (`EnergyLaw`), which is
also not proved.
