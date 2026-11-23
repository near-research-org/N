import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Riemann's ξ, written over the prime branches plus the prime at infinity

Pedro's choice (2026-10-21): write the "crazy complex" form of RH, the one with Γ and π.

* `xi s = ½·s(s−1)·π^(−s/2)·Γ(s/2)·ζ(s)` (Riemann 1859, in Landau's s-normalization), defined for every complex `s`
  through Mathlib's entire `completedRiemannZeta₀`.
* `xi_one_sub` : the mirror law `ξ(1 − s) = ξ(s)`.
* `xi_eq_riemann` : Riemann's formula, with `Gammaℝ s = π^(−s/2)·Γ(s/2)` (the factor of the
  real "prime at infinity", Deligne's archimedean Gamma factor).
* `xi_eq_prime_product` : for `Re s > 1`, `ξ(s) = ½·s(s−1) · Gammaℝ s · ∏_p (1 − p^(−s))⁻¹`;
  each prime contributes its branch's number line `1 + p^(−s) + p^(−2s) + …`
  (`F001FwdEuler.lean`), the infinite prime contributes `Gammaℝ s`.
* `xi_zero_iff` : the zeros of ξ are exactly the nontrivial zeros of ζ.
* `xiRH_iff_riemannHypothesis` : "every zero of ξ has real part ½" is Mathlib's `RiemannHypothesis`.
-/

open Complex

namespace RHXi

/-- Riemann's ξ, made entire: `s(s−1)/2 · Λ₀(s) + 1/2`, which equals `s(s−1)/2 · Λ(s)`
away from `s = 0, 1`. -/
noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2

theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  have h1' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [xi, completedRiemannZeta_eq]
  field_simp
  ring

/-- The mirror law `ξ(1 − s) = ξ(s)`. -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]
  ring

theorem xi_zero_pt : xi 0 = 1 / 2 := by simp [xi]

theorem xi_one_pt : xi 1 = 1 / 2 := by simp [xi]

/-- Riemann's formula `ξ(s) = ½·s(s−1)·Gammaℝ(s)·ζ(s)`, `Gammaℝ s = π^(−s/2)·Γ(s/2)`. -/
theorem xi_eq_riemann {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hg : Gammaℝ s ≠ 0) :
    xi s = s * (s - 1) / 2 * Gammaℝ s * riemannZeta s := by
  rw [xi_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp

/-- For `Re s > 1`: ξ is `½·s(s−1)` times the infinite prime's factor times the product of
every finite prime's branch factor. -/
theorem xi_eq_prime_product {s : ℂ} (hs : 1 < s.re) :
    xi s = s * (s - 1) / 2 * Gammaℝ s * ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have h1 : s ≠ 1 := fun h => by simp [h] at hs
  have hg : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [xi_eq_riemann h0 h1 hg, riemannZeta_eulerProduct_tprod hs]

/-- Where `Gammaℝ` does not vanish, `Λ = ζ · Gammaℝ`. -/
theorem completed_eq_zeta_mul {s : ℂ} (h0 : s ≠ 0) (hg : Gammaℝ s ≠ 0) :
    completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
  rw [riemannZeta_def_of_ne_zero h0]
  field_simp

/-- `Λ` does not vanish at the trivial zeros (mirror them to `Re > 1`). -/
theorem completed_ne_zero_at_trivial (n : ℕ) :
    completedRiemannZeta (-2 * (n + 1)) ≠ 0 := by
  set s : ℂ := -2 * (n + 1)
  have hre : 1 < (1 - s).re := by
    simp only [s, sub_re, one_re, mul_re, neg_re, re_ofNat, add_re, natCast_re, neg_im, im_ofNat,
      add_im, natCast_im, one_im]
    norm_num
    positivity
  have h0 : (1 - s) ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  have hg : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [← completedRiemannZeta_one_sub, completed_eq_zeta_mul h0 hg]
  exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hre) hg

/-- The zeros of ξ are exactly the nontrivial zeros of ζ. -/
theorem xi_zero_iff (s : ℂ) :
    xi s = 0 ↔ riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 := by
  constructor
  · intro hx
    have h0 : s ≠ 0 := by rintro rfl; rw [xi_zero_pt] at hx; norm_num at hx
    have h1 : s ≠ 1 := by rintro rfl; rw [xi_one_pt] at hx; norm_num at hx
    have hΛ : completedRiemannZeta s = 0 := by
      rw [xi_eq_completed h0 h1] at hx
      have hc : s * (s - 1) / 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero
      exact (mul_eq_zero.mp hx).resolve_left hc
    refine ⟨?_, ?_, h1⟩
    · rw [riemannZeta_def_of_ne_zero h0, hΛ, zero_div]
    · rintro ⟨n, rfl⟩
      exact completed_ne_zero_at_trivial n hΛ
  · rintro ⟨hz, htriv, h1⟩
    have h0 : s ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hz; norm_num at hz
    have hg : Gammaℝ s ≠ 0 := by
      intro h
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
      cases n with
      | zero => exact h0 (by simpa using hn)
      | succ m =>
        exact htriv ⟨m, by rw [hn]; push_cast; ring⟩
    rw [xi_eq_completed h0 h1, completed_eq_zeta_mul h0 hg, hz]
    ring

/-- RH, ξ form: every zero of ξ has real part ½. -/
def XiRH : Prop := ∀ s : ℂ, xi s = 0 → s.re = 1 / 2

theorem xiRH_iff_riemannHypothesis : XiRH ↔ RiemannHypothesis := by
  constructor
  · intro h s hz htriv h1
    exact h s ((xi_zero_iff s).mpr ⟨hz, htriv, h1⟩)
  · intro h s hx
    obtain ⟨hz, htriv, h1⟩ := (xi_zero_iff s).mp hx
    exact h s hz htriv h1

/-- Zeros come in mirror pairs: `ξ(s) = 0 ↔ ξ(1 − s) = 0`. -/
theorem xi_zero_mirror (s : ℂ) : xi s = 0 ↔ xi (1 - s) = 0 := by
  rw [xi_one_sub]

end RHXi

#print axioms RHXi.xi_one_sub
#print axioms RHXi.xi_eq_riemann
#print axioms RHXi.xi_eq_prime_product
#print axioms RHXi.xi_zero_iff
#print axioms RHXi.xiRH_iff_riemannHypothesis
