import SharedGlyphs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! **The coupling rung: the height kernel.**

For σ > 0, H_σ(m, n) = gcd(m,n)^(2σ) (m² + n²)^(−σ). If m/n = a/b in lowest terms, this is
(a² + b²)^(−σ): the Euclidean height of the point a/b of the projective line, and the kernel
of the Eisenstein series E(iy, σ) restricted to the glyph ratios.

The glyph factor gcd^(2σ) is a product over rings. The real-place factor couples them, and it
is made of see-through words:

  (m² + n²)^(−σ) = Γ(σ)⁻¹ ∫_0^∞ t^(σ−1) e^(−t m²) e^(−t n²) dt,

the same Gaussians e^(−t·square) as the see-through theta Θ. So

  Σ a_m a_n H_σ(m,n) = Γ(σ)⁻¹ ∫_0^∞ t^(σ−1) Σ a_m a_n e^(−tm²) e^(−tn²) gcd(m,n)^(2σ) dt ≥ 0. -/

open Finset MeasureTheory Set Real

namespace N.Hodge

/-- Shared glyphs alone: Σ c_m c_n gcd(m,n)^α ≥ 0. -/
theorem gcd_kernel_nonneg {α : ℝ} (hα : 0 ≤ α) (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0)
    (c : ℕ → ℝ) : 0 ≤ ∑ m ∈ S, ∑ n ∈ S, c m * c n * ((Nat.gcd m n : ℕ) : ℝ) ^ α := by
  have h := shared_glyph_nonneg (σ := α / 2) (by positivity) S hS (fun m => c m * (m : ℝ) ^ (α / 2))
  refine h.trans_eq (Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_)
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (hS m hm)
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hS n hn)
  have e1 : (m : ℝ) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos hm' _).ne'
  have e2 : (n : ℝ) ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  rw [show 2 * (α / 2) = α by ring, Real.rpow_neg hm'.le, Real.rpow_neg hn'.le]
  field_simp

theorem rpow_neg_eq_integral {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    r ^ (-σ) = (Gamma σ)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * exp (-(r * t)) := by
  rw [integral_rpow_mul_exp_neg_mul_Ioi hσ hr, one_div, Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  field_simp [(Real.Gamma_pos_of_pos hσ).ne']

theorem integrableOn_gamma_kernel {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * exp (-(r * t))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (b := r) (by linarith) one_pos hr
  simpa [Real.rpow_one, neg_mul] using this

/-- **The height kernel is positive:** Σ a_m a_n gcd(m,n)^(2σ) (m² + n²)^(−σ) ≥ 0. -/
theorem height_kernel_nonneg {σ : ℝ} (hσ : 0 < σ) (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0)
    (b : ℕ → ℝ) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, b m * b n *
      (((Nat.gcd m n : ℕ) : ℝ) ^ (2 * σ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ (-σ)) := by
  set g : ℕ → ℕ → ℝ := fun m n => ((Nat.gcd m n : ℕ) : ℝ) ^ (2 * σ)
  set f : ℕ → ℕ → ℝ → ℝ := fun m n t =>
    b m * b n * g m n * (t ^ (σ - 1) * exp (-(((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * t)))
  have hR : ∀ m ∈ S, ∀ n ∈ S, (0 : ℝ) < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := fun m hm n _ => by
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (hS m hm)
    positivity
  have hfi : ∀ m ∈ S, ∀ n ∈ S, Integrable (f m n) (volume.restrict (Ioi 0)) := fun m hm n hn =>
    (integrableOn_gamma_kernel hσ (hR m hm n hn)).const_mul _
  have step : ∑ m ∈ S, ∑ n ∈ S, b m * b n * (g m n * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ (-σ)) =
      (Gamma σ)⁻¹ * ∫ t in Ioi (0 : ℝ), ∑ m ∈ S, ∑ n ∈ S, f m n t := by
    rw [integral_finset_sum _ fun m hm => integrable_finset_sum _ fun n hn => hfi m hm n hn,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finset_sum _ fun n hn => hfi m hm n hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [rpow_neg_eq_integral hσ (hR m hm n hn)]
    simp only [f]
    rw [integral_const_mul]; ring
  rw [step]
  refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hσ).le)
    (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have hsplit : ∑ m ∈ S, ∑ n ∈ S, f m n t = t ^ (σ - 1) * ∑ m ∈ S, ∑ n ∈ S,
      (b m * exp (-((m : ℝ) ^ 2 * t))) * (b n * exp (-((n : ℝ) ^ 2 * t))) * g m n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f]
    rw [show -(((m : ℝ) ^ 2 + (n : ℝ) ^ 2) * t) = -((m : ℝ) ^ 2 * t) + -((n : ℝ) ^ 2 * t) by ring,
      Real.exp_add]
    ring
  rw [hsplit]
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
    (gcd_kernel_nonneg (by linarith) S hS _)

#print axioms height_kernel_nonneg

end N.Hodge
