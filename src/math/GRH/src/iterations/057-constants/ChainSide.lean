import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.MellinTransform

/-! **The chain side of Weil's form is see-through self-duality.**

1. Each see-through word m·m contributes the Gaussian e^(−π·mm·t) to Θ (`PiSeeThrough`).
   Its Mellin transform at s/2 is Γ_ℝ(s)·m^(−s); for m = 1 it is Γ_ℝ(s) = π^(−s/2)Γ(s/2),
   the archimedean factor itself.
2. Summed over all see-through words this is the completed zeta Λ(s) = Γ_ℝ(s)ζ(s).
3. The chain density in Weil's form, Re ψ(1/4 + it/2) − log π, is twice the real part of
   the log-derivative of Γ_ℝ on the critical line.
So the chain energy is read off the Mellin transform of the see-through generating
function, whose self-duality (Θ(1/t) = √t·Θ(t)) gives the functional equation. -/

open Complex Real

namespace N.Constants

/-- The first see-through word's Gaussian has Mellin transform Γ_ℝ. -/
theorem gammaR_eq_mellin_see {s : ℂ} (hs : 0 < s.re) :
    Gammaℝ s = mellin (fun t : ℝ => ((Real.exp (-(π * t)) : ℝ) : ℂ)) (s / 2) := by
  have h := mellin_comp_mul_left (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) (s / 2) Real.pi_pos
  rw [h, ← GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral (by simpa using hs), Gammaℝ_def,
    smul_eq_mul, neg_div]

/-- **Each see-through word m·m (m ≥ 1) has Mellin transform Γ_ℝ(s)·m^(−s).** -/
theorem mellin_seeThrough_word {s : ℂ} (hs : 0 < s.re) (m : ℕ) (hm : 1 ≤ m) :
    mellin (fun t : ℝ => ((Real.exp (-(π * ((m : ℝ) ^ 2 * t))) : ℝ) : ℂ)) (s / 2) =
      Gammaℝ s * (m : ℂ) ^ (-s) := by
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h := mellin_comp_mul_left (fun t : ℝ => ((Real.exp (-(π * t)) : ℝ) : ℂ)) (s / 2) hm2
  rw [h, ← gammaR_eq_mellin_see hs, smul_eq_mul, mul_comm]
  congr 1
  have hc := natCast_cpow_natCast_mul m 2 (-(s / 2))
  push_cast at hc ⊢
  rw [← hc]; congr 1; ring

/-- **The completed zeta is the sum over see-through words of their Mellin transforms.** -/
theorem completedZeta_eq_sum_seeThrough {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s =
      ∑' m : ℕ, mellin (fun t : ℝ =>
        ((Real.exp (-(π * (((m + 1 : ℕ) : ℝ) ^ 2 * t))) : ℝ) : ℂ)) (s / 2) := by
  have hs0 : 0 < s.re := by linarith
  have hs0' : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [completedZeta_eq_tsum_of_one_lt_re hs, ← Gammaℝ_def,
    (Complex.summable_one_div_nat_cpow.mpr hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_cpow hs0', div_zero, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [mellin_seeThrough_word hs0 (m + 1) (by omega), cpow_neg, one_div]

/-- The archimedean factor's log-derivative: −(log π)/2 + ψ(s/2)/2. -/
theorem logDeriv_gammaR {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(Real.log π : ℂ) / 2 + digamma (s / 2) / 2 := by
  have hs2 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Gamma (s / 2) ≠ 0 := Gamma_ne_zero hs2
  have hP : (π : ℂ) ^ (-s / 2) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)).mpr hpi
  have hdP : HasDerivAt (fun z : ℂ => (π : ℂ) ^ (-z / 2)) ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s := by
    have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg.div_const (2 : ℂ))
    exact h1.const_cpow (Or.inl hpi)
  have hdG : DifferentiableAt ℂ Complex.Gamma (s / 2) := differentiableAt_Gamma _ hs2
  have hdG' : HasDerivAt (fun z : ℂ => Complex.Gamma (z / 2))
      (deriv Complex.Gamma (s / 2) * (1 / 2)) s := by
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℂ)
    exact hdG.hasDerivAt.comp s h2
  have hR : HasDerivAt Gammaℝ ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2) * Complex.Gamma (s / 2)
      + (π : ℂ) ^ (-s / 2) * (deriv Complex.Gamma (s / 2) * (1 / 2))) s := by
    have := hdP.mul hdG'
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp [Gammaℝ_def])
  rw [logDeriv_apply, hR.deriv, Gammaℝ_def, digamma_def, logDeriv_apply,
    ← Complex.ofReal_log Real.pi_pos.le]
  field_simp

/-- **The chain density of Weil's form is the critical-line log-derivative of Γ_ℝ:**
Re ψ(1/4 + it/2) − log π = 2·Re (Γ_ℝ′/Γ_ℝ)(1/2 + it). -/
theorem chain_density_eq (t : ℝ) :
    (digamma (1 / 4 + t * I / 2)).re - Real.log π =
      2 * (logDeriv Gammaℝ (1 / 2 + t * I)).re := by
  rw [logDeriv_gammaR (by norm_num)]
  have : (1 / 2 + (t : ℂ) * I) / 2 = 1 / 4 + t * I / 2 := by ring
  rw [this]
  simp [Complex.add_re]
  ring

#print axioms gammaR_eq_mellin_see
#print axioms mellin_seeThrough_word
#print axioms completedZeta_eq_sum_seeThrough
#print axioms logDeriv_gammaR
#print axioms chain_density_eq

end N.Constants
