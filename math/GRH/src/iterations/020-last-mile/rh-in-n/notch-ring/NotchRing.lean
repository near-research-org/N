import Mathlib.Analysis.Complex.Basic

/-! Zeros as notches on one ring: `z = 1 - 1/s` sends the line `Re s = 1/2` onto the unit circle,
the right of the line inside it and the left outside; notches on the ring have non-negative pulls. -/

namespace NotchRing

open Complex

theorem normSq_notch (s : ℂ) (hs : s ≠ 0) :
    normSq (1 - s⁻¹) * normSq s = normSq s - 2 * s.re + 1 := by
  have h : 1 - s⁻¹ = (s - 1) / s := by field_simp
  rw [h, normSq_div, div_mul_cancel₀ _ (normSq_eq_zero.not.mpr hs)]
  simp only [normSq_apply, sub_re, sub_im, one_re, one_im]
  ring

/-- On the 1/2 line exactly when the notch is on the ring. -/
theorem notch_on_ring_iff (s : ℂ) (hs : s ≠ 0) : ‖1 - s⁻¹‖ = 1 ↔ s.re = 1 / 2 := by
  have hpos : 0 < normSq s := normSq_pos.mpr hs
  have key := normSq_notch s hs
  have hsq : ‖1 - s⁻¹‖ = 1 ↔ normSq (1 - s⁻¹) = 1 := by
    rw [normSq_eq_norm_sq]
    constructor
    · intro h
      rw [h]
      norm_num
    · intro h
      have hn := norm_nonneg (1 - s⁻¹)
      have hf : (‖1 - s⁻¹‖ - 1) * (‖1 - s⁻¹‖ + 1) = 0 := by
        ring_nf
        linarith [h]
      rcases mul_eq_zero.mp hf with h1 | h1
      · linarith
      · linarith
  rw [hsq]
  constructor
  · intro h
    rw [h, one_mul] at key
    linarith
  · intro h
    rw [h] at key
    have : normSq (1 - s⁻¹) * normSq s = 1 * normSq s := by rw [key]; ring
    exact mul_right_cancel₀ hpos.ne' this

/-- Right of the 1/2 line exactly when the notch is inside the ring. -/
theorem notch_inside_iff (s : ℂ) (hs : s ≠ 0) : ‖1 - s⁻¹‖ < 1 ↔ 1 / 2 < s.re := by
  have hpos : 0 < normSq s := normSq_pos.mpr hs
  have key := normSq_notch s hs
  have hsq : ‖1 - s⁻¹‖ < 1 ↔ normSq (1 - s⁻¹) < 1 := by
    rw [normSq_eq_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg (1 - s⁻¹)]
    · intro h; by_contra h'; push_neg at h'; nlinarith [norm_nonneg (1 - s⁻¹)]
  rw [hsq]
  constructor
  · intro h
    have : normSq (1 - s⁻¹) * normSq s < 1 * normSq s := mul_lt_mul_of_pos_right h hpos
    linarith
  · intro h
    have : normSq (1 - s⁻¹) * normSq s < 1 * normSq s := by rw [key]; linarith
    exact lt_of_mul_lt_mul_right this hpos.le

/-- A notch on the ring, spun `n` clicks, never pulls past the origin notch. -/
theorem pull_nonneg (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) : 0 ≤ (1 - z ^ n).re := by
  have h1 : (z ^ n).re ≤ ‖z ^ n‖ := re_le_norm _
  rw [norm_pow, hz, one_pow] at h1
  simp only [sub_re, one_re]
  linarith

/-- If every zero in a finite list sits on the 1/2 line, the `n`-click pull of their notches
is non-negative: the finite form of Li's positivity. -/
theorem notches_pull_nonneg (zeros : Finset ℂ) (h0 : ∀ ρ ∈ zeros, ρ ≠ 0)
    (hline : ∀ ρ ∈ zeros, ρ.re = 1 / 2) (n : ℕ) :
    0 ≤ (∑ ρ ∈ zeros, (1 - (1 - ρ⁻¹) ^ n)).re := by
  rw [re_sum]
  exact Finset.sum_nonneg fun ρ hρ =>
    pull_nonneg _ ((notch_on_ring_iff ρ (h0 ρ hρ)).mpr (hline ρ hρ)) n

/-- The fold `s ↦ 1 - conj s` (zeta's zero symmetry) is the reflection through the ring:
the notch of `1 - conj s` is `1 / conj` of the notch of `s`. -/
theorem fold_is_reflection (s : ℂ) (hs : s ≠ 0) (hs1 : s ≠ 1) :
    1 - (1 - (starRingEnd ℂ) s)⁻¹ = ((starRingEnd ℂ) (1 - s⁻¹))⁻¹ := by
  have h1 : (starRingEnd ℂ) s ≠ 0 := by simpa using hs
  have h2 : (1 - (starRingEnd ℂ) s) ≠ 0 := by
    intro h
    apply hs1
    have : (starRingEnd ℂ) s = 1 := by linear_combination -h
    simpa using congrArg (starRingEnd ℂ) this
  have h3 : (starRingEnd ℂ) s - 1 ≠ 0 := by
    intro h; apply h2; linear_combination -h
  simp only [map_sub, map_one, map_inv₀]
  field_simp
  ring

end NotchRing

#print axioms NotchRing.notch_on_ring_iff
#print axioms NotchRing.notch_inside_iff
#print axioms NotchRing.pull_nonneg
#print axioms NotchRing.notches_pull_nonneg
#print axioms NotchRing.fold_is_reflection
