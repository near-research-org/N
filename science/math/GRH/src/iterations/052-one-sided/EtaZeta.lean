import Eta

/-! The ◆-paired series is (1 − 2^(1−s))·ζ(s), and so ζ has no zeros on (0, 1). -/

open Complex Filter Topology Set

theorem eta_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    diamondEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  set f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s with hfdef
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_cpow hs
  have hf : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have he : Summable (fun k => f (2 * k)) := hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hf.comp_injective (fun a b h => by simpa using h)
  have hsplit := tsum_even_add_odd he ho
  have hevenpt : ∀ k : ℕ, f (2 * k) = (2 : ℂ) ^ (-s) * f k := by
    intro k
    simp only [hfdef]
    rw [show ((2 * k : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * (k : ℂ) by push_cast; ring,
      Complex.natCast_mul_natCast_cpow, cpow_neg]
    push_cast
    rw [one_div, mul_inv, one_div]
  have heven : ∑' k, f (2 * k) = (2 : ℂ) ^ (-s) * ∑' k, f k := by
    simp_rw [hevenpt]; exact tsum_mul_left
  have hf0 : f 0 = 0 := by simp [hfdef, zero_cpow hs0]
  have hshift : ∑' m, f (2 * (m + 1)) = ∑' k, f (2 * k) := by
    rw [he.tsum_eq_zero_add]; simp [hf0]
  have hterm : ∀ m, etaTerm m s = f (2 * m + 1) - f (2 * (m + 1)) := by
    intro m
    simp only [etaTerm, hfdef, ofReal_natCast, cpow_neg, one_div]
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
  have he1 : Summable (fun m => f (2 * (m + 1))) := (summable_nat_add_iff 1).mpr he
  rw [diamondEta]
  simp_rw [hterm]
  rw [ho.tsum_sub he1, hshift]
  have hodd : ∑' k, f (2 * k + 1) = ∑' k, f k - ∑' k, f (2 * k) := by rw [← hsplit]; ring
  rw [hodd, heven, ← hz]
  rw [show (1 : ℂ) - s = 1 + -s by ring, cpow_add _ _ two_ne_zero, cpow_one]
  ring

/-- **No real zeros.** ζ(σ) ≠ 0 for 0 < σ < 1: the ◆-alternation of the chain. -/
theorem riemannZeta_real_ne_zero (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hz
  set H : Set ℂ := {s | 0 < s.re}
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_re
  set E : ℂ → ℂ := fun s => (1 - (2 : ℂ) ^ (1 - s)) * zetaReg s - (s - 1) * diamondEta s
  have hE : AnalyticOnNhd ℂ E H := by
    refine DifferentiableOn.analyticOnNhd ?_ hHo
    have hpow : Differentiable ℂ (fun s : ℂ => (2 : ℂ) ^ (1 - s)) := fun s =>
      ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl two_ne_zero)
    exact (((differentiableOn_const _).sub hpow.differentiableOn).mul
      (zetaReg_differentiable.mono (subset_univ _))).sub
      ((differentiableOn_id.sub_const 1).mul eta_differentiableOn)
  have hz₀ : (2 : ℂ) ∈ H := by simp [H]
  have hEz : E =ᶠ[𝓝 (2 : ℂ)] 0 := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by simp)] with w hw
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    simp only [E, zetaReg, Function.update_of_ne hw1, eta_eq_zeta hw, Pi.zero_apply]
    ring
  have hσH : (σ : ℂ) ∈ H := by simpa [H] using h0
  have hEσ := hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt 0).isPreconnected hz₀ hEz hσH
  have hσ1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  simp only [E, zetaReg, Function.update_of_ne hσ1, hz, mul_zero, zero_sub, Pi.zero_apply,
    neg_eq_zero, mul_eq_zero, sub_eq_zero] at hEσ
  rcases hEσ with h | h
  · exact hσ1 h
  · have := eta_real_pos σ h0; rw [h] at this; simp at this

#print axioms eta_eq_zeta
#print axioms riemannZeta_real_ne_zero
