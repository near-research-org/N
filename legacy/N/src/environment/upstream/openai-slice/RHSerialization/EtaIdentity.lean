import Mathlib

namespace RHSerialization

noncomputable section

/-- Consecutive odd and even terms of the alternating Dirichlet series. -/
def pairTerm (z : ℂ) (n : ℕ) : ℂ :=
  (2 * n + 1 : ℂ) ^ (-z) - (2 * n + 2 : ℂ) ^ (-z)

/-- The paired eta series. Summability is proved separately on its domain. -/
def pairedEta (z : ℂ) : ℂ := ∑' n : ℕ, pairTerm z n

theorem pairedEta_eq_factor_mul_zeta_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    pairedEta z = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
  let f : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) ^ (-z)
  have hf : Summable f := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hz).comp_injective
      (fun a b (h : a + 1 = b + 1) ↦ Nat.add_right_cancel h)
    simpa [f, Function.comp_def, Complex.cpow_neg, one_div] using h
  have he : Summable (fun n : ℕ ↦ f (2 * n)) :=
    hf.comp_injective (by intro a b h; omega)
  have ho : Summable (fun n : ℕ ↦ f (2 * n + 1)) :=
    hf.comp_injective (by intro a b h; change 2 * a + 1 = 2 * b + 1 at h; omega)
  have hsplit := tsum_even_add_odd he ho
  have hzeta : (∑' n : ℕ, f n) = riemannZeta z := by
    simpa [f, Complex.cpow_neg, one_div] using
      (zeta_eq_tsum_one_div_nat_add_one_cpow hz).symm
  have hscale (n : ℕ) : f (2 * n + 1) = (2 : ℂ) ^ (-z) * f n := by
    calc
      f (2 * n + 1) = ((2 : ℂ) * (n + 1 : ℂ)) ^ (-z) := by
        dsimp [f]
        congr 1
        push_cast
        ring
      _ = (2 : ℂ) ^ (-z) * f n := by
        simpa [f] using Complex.natCast_mul_natCast_cpow 2 (n + 1) (-z)
  have heven : (∑' n : ℕ, f (2 * n + 1)) = (2 : ℂ) ^ (-z) * riemannZeta z := by
    simp_rw [hscale]
    rw [tsum_mul_left, hzeta]
  have hpair : pairedEta z = (∑' n : ℕ, f (2 * n)) - ∑' n : ℕ, f (2 * n + 1) := by
    rw [← he.tsum_sub ho]
    apply tsum_congr
    intro n
    simp [pairTerm, f, Nat.cast_add, Nat.cast_mul]
    ring_nf
  have htwo : (2 : ℂ) ^ (1 - z) = 2 * (2 : ℂ) ^ (-z) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
    simp
  rw [hzeta, heven] at hsplit
  rw [hpair, htwo, heven]
  linear_combination hsplit

end

end RHSerialization
