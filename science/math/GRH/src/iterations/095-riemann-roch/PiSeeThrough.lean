import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-! **π in N: the self-duality of the see-through words.**

The see-through words are the squares n² (041: exactly what survives the fold). Their
generating function, counted over both signs of n,

  Θ(t) = Σ_{n ∈ ℤ} e^(−π n² t) = 1 + 2 Σ_{m ≥ 1} e^(−π·(mm)·t),

is self-dual: Θ(1/t) = √t · Θ(t). The constant π is what makes this exact (Poisson
summation on the chain). Riemann's functional equation for ζ, the archimedean side of
Weil's form, is built from this one identity. -/

open Complex Real

namespace N.Constants

/-- The see-through generating function. -/
noncomputable def seeTheta (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2 * t)

theorem seeTheta_eq_jacobi₂ {t : ℝ} (ht : 0 < t) :
    (seeTheta t : ℂ) = jacobiTheta₂ 0 (Complex.I * t) := by
  have hs : Summable (fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2 * t)) := by
    have h := (summable_jacobiTheta₂_term_iff 0 (Complex.I * t)).mpr (by simpa using ht)
    refine (h.norm).congr fun n => ?_
    rw [jacobiTheta₂_term, Complex.norm_exp]
    congr 1
    simp only [mul_zero, zero_add, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    push_cast
    simp [sq]
  rw [seeTheta, Complex.ofReal_tsum, jacobiTheta₂]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_exp, jacobiTheta₂_term]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The see-through words are self-dual: Θ(1/t) = √t · Θ(t).** -/
theorem seeTheta_self_dual {t : ℝ} (ht : 0 < t) :
    seeTheta (1 / t) = Real.sqrt t * seeTheta t := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hfe := jacobiTheta₂_functional_equation 0 (Complex.I * t)
  have h1 : -Complex.I * (Complex.I * t) = (t : ℂ) := by
    rw [← mul_assoc, neg_mul, Complex.I_mul_I]; ring
  have h2 : (-1 : ℂ) / (Complex.I * t) = Complex.I * ((1 / t : ℝ) : ℂ) := by
    field_simp
    rw [Complex.I_sq]; push_cast; field_simp
  rw [h1, h2, zero_div] at hfe
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.exp_zero, mul_one] at hfe
  rw [← seeTheta_eq_jacobi₂ ht, ← seeTheta_eq_jacobi₂ (one_div_pos.mpr ht)] at hfe
  have hsq : (t : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]; push_cast; ring_nf
  rw [hsq] at hfe
  have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have := hfe
  field_simp at this
  have h3 : seeTheta (1 / t) / Real.sqrt t = seeTheta t := by exact_mod_cast this.symm
  rw [← h3]; field_simp

#print axioms seeTheta_self_dual

end N.Constants
