import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! **115: how far merging alone goes.**

1. **Merging keeps the clock from reversing at σ ≥ 1** (Mathlib: `riemannZeta_ne_zero_of_one_le_re`,
   proved from the Euler product and the square 3 + 4cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0).
2. **Mirror + merging is not enough.** The twin Λ(s + a)·Λ(s − a) has ζ's mirror symmetry
   (`twin_mirror`), is a product of Euler products for Re s > 1 + |a| (`twin_merging`), and for a ≠ 0
   has a zero off its line as soon as ζ has any nontrivial zero (`twin_offline`).
3. **What the twin breaks is the equal split per birth.** Its birth p carries the two weights
   p^(−a) and p^a around p^(−1/2); they are equal iff a = 0 (`equal_split_iff`). ζ's births split
   equally: each birth's energy equals its spin rate (E = ħω, the RH flag in the physics notes). -/

namespace N.Merging

open Complex

/-- **Merging, proved region:** no zero of ζ on σ ≥ 1. -/
theorem merging_region {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-- The twin: two copies of ξ, shifted by ±a. -/
noncomputable def twin (a : ℝ) (s : ℂ) : ℂ := completedRiemannZeta (s + a) * completedRiemannZeta (s - a)

/-- **Mirror:** the twin is symmetric under s ↦ 1 − s, like ζ. -/
theorem twin_mirror (a : ℝ) (s : ℂ) : twin a (1 - s) = twin a s := by
  unfold twin
  have h1 : (1 - s + a) = 1 - (s - a) := by ring
  have h2 : (1 - s - a) = 1 - (s + a) := by ring
  rw [h1, h2, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub, mul_comm]

/-- **Merging:** for Re s > 1 + |a| the twin's ζ-part is a product of two Euler products. -/
theorem twin_merging (a : ℝ) {s : ℂ} (hs : 1 + |a| < s.re) :
    riemannZeta (s + a) * riemannZeta (s - a) =
      (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-(s + a)))⁻¹) *
        ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-(s - a)))⁻¹ := by
  have ha1 : 1 < (s + a).re := by
    simp only [add_re, ofReal_re]; have := neg_abs_le a; linarith
  have ha2 : 1 < (s - a).re := by
    simp only [sub_re, ofReal_re]; have := le_abs_self a; linarith
  rw [riemannZeta_eulerProduct_tprod ha1, riemannZeta_eulerProduct_tprod ha2]

lemma completed_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re) :
    completedRiemannZeta ρ = 0 := by
  have hne : ρ ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hd := riemannZeta_def_of_ne_zero hne
  rw [hρ, eq_comm, div_eq_zero_iff] at hd
  rcases hd with h | h
  · exact h
  · exact absurd h (Gammaℝ_ne_zero_of_re_pos hre)

/-- **Off the line:** for a ≠ 0, any nontrivial zero of ζ gives the twin a zero off Re s = 1/2. -/
theorem twin_offline {a : ℝ} (ha : a ≠ 0) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re) :
    ∃ z : ℂ, twin a z = 0 ∧ z.re ≠ 1 / 2 := by
  have h0 := completed_zero hρ hre
  by_cases hp : (ρ + a).re = 1 / 2
  · refine ⟨ρ - a, ?_, ?_⟩
    · unfold twin; rw [sub_add_cancel, h0, zero_mul]
    · simp only [sub_re, ofReal_re] at hp ⊢
      simp only [add_re, ofReal_re] at hp
      intro h; apply ha; linarith
  · refine ⟨ρ + a, ?_, hp⟩
    unfold twin; rw [add_sub_cancel_right, h0, mul_zero]

/-- **The equal split per birth:** the twin's two weights at p agree iff a = 0. -/
theorem equal_split_iff {p : ℝ} (hp : 1 < p) (a : ℝ) : p ^ (-a) = p ^ a ↔ a = 0 := by
  constructor
  · intro h
    have h' := congrArg Real.log h
    rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith)] at h'
    have hl : 0 < Real.log p := Real.log_pos hp
    nlinarith
  · rintro rfl; simp

#print axioms merging_region
#print axioms twin_mirror
#print axioms twin_merging
#print axioms twin_offline
#print axioms equal_split_iff

end N.Merging
