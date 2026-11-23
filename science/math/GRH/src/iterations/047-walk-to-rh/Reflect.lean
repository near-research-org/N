import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The functional equation reflects s ↔ 1 − s, whose fixed line is Re s = 1/2.
So it is enough to clear the zeros to the right of the line: the left side is
their mirror image, apart from the trivial zeros. -/

open Complex Real

/-- **A zero left of the line reflects to a zero right of it**, unless it is trivial. -/
theorem zero_reflects (s : ℂ) (hz : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1))
    (hlt : s.re < 1 / 2) : riemannZeta (1 - s) = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hz; norm_num at hz
  set t := 1 - s with ht
  have htre : 1 / 2 < t.re := by simp [ht]; linarith
  have ht1 : t ≠ 1 := by intro h1; apply hs0; linear_combination -h1 + ht
  have htn : ∀ n : ℕ, t ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hfe := riemannZeta_one_sub htn ht1
  rw [show 1 - t = s by ring, hz] at hfe
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcos : cos (π * t / 2) ≠ 0 := by
    intro hc
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have htk : t = 2 * k + 1 := by
      field_simp at hk
      exact hk
    have hsk : s = -2 * k := by linear_combination -htk + ht
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have := congrArg Complex.re hsk
      simp at this
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      linarith
    · subst hk0; simp at hsk; exact hs0 hsk
    · apply htriv
      refine ⟨(k - 1).toNat, ?_⟩
      have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      rw [hsk]
      have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [show (((k - 1).toNat : ℕ) : ℂ) = (((k - 1).toNat : ℤ) : ℂ) by simp, this]
        push_cast; ring
      rw [hc]; ring
  have hA : 2 * (2 * (π : ℂ)) ^ (-t) * Gamma t * cos (π * t / 2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) hcos
    · exact (cpow_ne_zero_iff_of_exponent_ne_zero (by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith)).mpr h2pi
    · exact Gamma_ne_zero htn
  exact (mul_eq_zero.mp hfe.symm).resolve_left hA

/-- If nothing right of θ is a zero (θ ≥ 1/2), every nontrivial zero lies in the
strip 1 − θ ≤ Re s ≤ θ. -/
theorem zeros_in_strip {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (h : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (s : ℂ) (hz : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (hs1 : s ≠ 1) :
    1 - θ ≤ s.re ∧ s.re ≤ θ := by
  refine ⟨?_, not_lt.mp fun hgt => h s hgt hs1 hz⟩
  by_contra hlt
  push_neg at hlt
  have hz' := zero_reflects s hz htriv (by linarith)
  have hre : θ < (1 - s).re := by simp; linarith
  have hne : (1 - s) ≠ 1 := by
    intro h1
    have hs0 : s = 0 := by linear_combination -h1
    rw [hs0, riemannZeta_zero] at hz; norm_num at hz
  exact h (1 - s) hre hne hz'

theorem rh_of_no_zeros_right (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hz htriv hs1
  have := zeros_in_strip le_rfl h s hz htriv hs1
  linarith [this.1, this.2]

#print axioms zero_reflects
#print axioms zeros_in_strip
#print axioms rh_of_no_zeros_right
