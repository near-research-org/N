import Mathlib

/-! **127, piece 4: the mirror of the half-plane.** If ζ has no zero with real part above 1/2, then
by the functional equation every non-trivial zero has real part exactly 1/2: a zero s with
Re s < 1/2 would give a zero 1 − s with real part above 1/2 (the factor 2(2π)^{−w}Γ(w)cos(πw/2) at
w = 1 − s does not vanish, except at the trivial zeros). -/

namespace N.BoomBust

open Complex
open scoped Real

/-- **Zero-free right half ⇒ every non-trivial zero on the line.** -/
theorem RH_of_zeroFree (h : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- reflect
    set w := 1 - s with hw
    have hwre : 1 / 2 < w.re := by simp [hw]; linarith
    have hs0 : s ≠ 0 := by intro h0; rw [h0, riemannZeta_zero] at hs; norm_num at hs
    have hw1 : w ≠ 1 := by intro h1; apply hs0; linear_combination -h1 + hw
    have hwn : ∀ n : ℕ, w ≠ -n := by
      intro n hn
      have := congrArg Complex.re hn
      simp at this
      have : (n : ℝ) ≥ 0 := Nat.cast_nonneg n
      linarith
    have hfe := riemannZeta_one_sub hwn hw1
    rw [show 1 - w = s by simp [hw]] at hfe
    rw [hs] at hfe
    have hG : Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hpi : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exfalso
      have : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * π) ≠ 0)
      exact this h
    have hcos : cos (π * w / 2) ≠ 0 := by
      intro hc
      rw [Complex.cos_eq_zero_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hwk : w = 2 * k + 1 := by
        have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have h2 : (π : ℂ) * (w - (2 * k + 1)) = 0 := by linear_combination 2 * hk
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 hpi0
        · linear_combination h3
      -- w odd with Re w > 1/2: w = 1 (excluded) or w ≥ 3 (s a trivial zero)
      have hkre : (1 : ℝ) / 2 < 2 * k + 1 := by
        have := congrArg Complex.re hwk; simp at this; rw [← this]; exact hwre
      have hk0 : 0 ≤ k := by
        by_contra hk0; push Not at hk0
        have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
        linarith
      rcases eq_or_lt_of_le hk0 with hk0 | hk0
      · apply hw1; rw [hwk, ← hk0]; simp
      · apply htriv
        refine ⟨(k - 1).toNat, ?_⟩
        have hkk : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        have : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast hkk
        rw [this]
        have : s = 1 - w := by simp [hw]
        rw [this, hwk]; ring
    have hzero : riemannZeta w = 0 := by
      have : 2 * (2 * (π : ℂ)) ^ (-w) * Gamma w * cos (π * w / 2) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hG) hcos
      rcases mul_eq_zero.mp hfe.symm with h0 | h0
      · exact absurd h0 this
      · exact h0
    exact h w hwre hzero
  · exact h s (by linarith) hs

#print axioms RH_of_zeroFree

end N.BoomBust
