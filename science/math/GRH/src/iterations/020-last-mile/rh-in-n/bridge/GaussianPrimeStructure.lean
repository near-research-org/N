import GaussianPrimeFormula

/-! The conjugate symmetry and signed real structure of the Gaussian prime expression. -/
namespace GaussianPrimeStructure
open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

def K (a u : ℝ) : ℝ :=
  (1 / 2 - u ^ 2 / (4 * a ^ 2)) / (2 * a * Real.sqrt Real.pi) *
    Real.exp (-u ^ 2 / (4 * a ^ 2))

lemma K_neg (a u : ℝ) : K a (-u) = K a u := by simp [K]

lemma kernel_eq_K {a : ℝ} (ha : 0 < a) (c u : ℝ) :
    GaussianFourier.kernel a c u = (K a u : ℂ) * exp (-I * c * u) :=
  GaussianFourier.kernel_eq ha c u

lemma kernel_neg {a : ℝ} (ha : 0 < a) (c u : ℝ) :
    GaussianFourier.kernel a c (-u) = conj (GaussianFourier.kernel a c u) := by
  rw [kernel_eq_K ha, kernel_eq_K ha, K_neg]
  simp only [map_mul, conj_ofReal, ← exp_conj, map_neg, conj_I, neg_neg, ofReal_neg]
  congr 2
  ring

lemma tiltedKernel_neg {a : ℝ} (ha : 0 < a) (c u : ℝ) :
    GaussianFourier.tiltedKernel a c (-u) * exp (-(u : ℂ)) =
      conj (GaussianFourier.tiltedKernel a c u) := by
  simp only [GaussianFourier.tiltedKernel, kernel_neg ha, map_mul, ← exp_conj,
    map_div₀, map_neg, conj_ofReal, map_ofNat, ofReal_neg]
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

lemma reflected_prime_term {a : ℝ} (ha : 0 < a) (c : ℝ) (n : ℕ) :
    ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)) *
        GaussianFourier.tiltedKernel a c (-Real.log n) =
      conj ((ArithmeticFunction.vonMangoldt n : ℂ) *
        GaussianFourier.tiltedKernel a c (Real.log n)) := by
  by_cases hn : n = 0
  · simp [hn]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : exp (-(Real.log n : ℂ)) = (n : ℂ)⁻¹ := by
    rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log hnpos]
    push_cast
    rfl
  have h := tiltedKernel_neg ha c (Real.log n)
  rw [he] at h
  rw [map_mul, conj_ofReal, ← h]
  ring

lemma reflected_prime_sum {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)) *
      GaussianFourier.tiltedKernel a c (-Real.log n)) =
      conj (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        GaussianFourier.tiltedKernel a c (Real.log n)) := by
  rw [Complex.conj_tsum]
  apply tsum_congr
  exact reflected_prime_term ha c

lemma probe_conj (z : ℂ) : WeilZetaProved.probe (conj z) = conj (WeilZetaProved.probe z) := by
  simp only [WeilZetaProved.probe, map_mul, map_pow, ← exp_conj, map_neg]

lemma pole_pair_conj (a c : ℝ) :
    WeilZetaProved.probe (a * (-I / 2 - c)) =
      conj (WeilZetaProved.probe (a * (I / 2 - c))) := by
  rw [← probe_conj]
  congr 1
  simp only [map_mul, map_div₀, map_sub, conj_ofReal, conj_I, map_ofNat]

lemma probe_real (a c t : ℝ) :
    WeilZetaProved.probe (a * ((t : ℂ) - c)) =
      ((a ^ 2 * (t - c) ^ 2 * Real.exp (-a ^ 2 * (t - c) ^ 2) : ℝ) : ℂ) := by
  unfold WeilZetaProved.probe
  push_cast
  congr 1
  · ring
  · congr 1
    ring

lemma gamma_integral_real (a c : ℝ) :
    (∫ t : ℝ, ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
      WeilZetaProved.probe (a * ((t : ℂ) - c))) =
      ((∫ t : ℝ, (digamma ((1 / 2 + (t : ℂ) * I) / 2)).re *
        (a ^ 2 * (t - c) ^ 2 * Real.exp (-a ^ 2 * (t - c) ^ 2)) : ℝ) : ℂ) := by
  simp_rw [probe_real, ← ofReal_mul]
  exact integral_complex_ofReal

lemma primeSide_im_zero {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (GaussianPrimeFormula.primeSide a c).im = 0 := by
  unfold GaussianPrimeFormula.primeSide
  rw [reflected_prime_sum ha, pole_pair_conj, gamma_integral_real]
  simp [GaussianFourier.tiltedKernel, kernel_eq_K ha, mul_im]

lemma prime_terms_summable {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ) *
      GaussianFourier.tiltedKernel a c (Real.log n)) := by
  have hd : (fun x : ℝ ↦ GaussianFourier.tiltedKernel a c x * exp ((x : ℂ) / 2))
      =O[Filter.cocompact ℝ] (fun x : ℝ ↦ Real.exp (-(1 / 2 + (1 / 2 : ℝ)) * |x|)) := by
    simpa only [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, neg_one_mul] using
      GaussianPrimeFormula.tiltedKernel_decay ha c
  obtain ⟨B, hB, hbound⟩ := Kadiri.kadiri_laplace_neg_line_weight_bounded_of_continuous
    (GaussianPrimeFormula.contDiff_tiltedKernel ha c).continuous
    (b := 1 / 2) (sigma := -5 / 4) (by norm_num) (by norm_num) hd
  have hs := Kadiri.summable_norm_vonMangoldt_cpow (s := (5 / 4 : ℂ)) (by norm_num)
  apply (hs.mul_right B).of_norm_bounded
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have he : exp (-(((-5 / 4 : ℝ) : ℂ) * (Real.log n : ℂ))) =
      (n : ℂ) ^ (5 / 4 : ℂ) := by
    rw [cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
    push_cast
    congr 1
    ring
  have heq : (ArithmeticFunction.vonMangoldt n : ℂ) *
      GaussianFourier.tiltedKernel a c (Real.log n) =
      ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (5 / 4 : ℂ)) *
        (exp (-(((-5 / 4 : ℝ) : ℂ) * (Real.log n : ℂ))) *
          GaussianFourier.tiltedKernel a c (Real.log n)) := by
    rw [he]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)]
  rw [heq, norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound (Real.log n)) (norm_nonneg _)

lemma tiltedKernel_re {a : ℝ} (ha : 0 < a) (c u : ℝ) :
    (GaussianFourier.tiltedKernel a c u).re =
      K a u * Real.exp (-u / 2) * Real.cos (c * u) := by
  rw [GaussianFourier.tiltedKernel, kernel_eq_K ha]
  simp [mul_re, mul_im, Complex.exp_re, Complex.exp_im, div_ofNat_re, div_ofNat_im]
  ring

lemma prime_term_re {a : ℝ} (ha : 0 < a) (c : ℝ) (n : ℕ) :
    ((ArithmeticFunction.vonMangoldt n : ℂ) *
      GaussianFourier.tiltedKernel a c (Real.log n)).re =
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * K a (Real.log n) *
        Real.cos (c * Real.log n) := by
  by_cases hn : n = 0
  · simp [hn]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : Real.exp (-Real.log n / 2) = (Real.sqrt n)⁻¹ := by
    rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log hnpos]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, tiltedKernel_re ha, he]
  ring

/-- The fully real expression, displaying the negative prime-power cosine contribution. -/
def realPrimeSide (a c : ℝ) : ℝ :=
  2 * (WeilZetaProved.probe (a * (I / 2 - c))).re -
    K a 0 * Real.log Real.pi -
    2 * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * K a (Real.log n) *
      Real.cos (c * Real.log n) +
    (1 / (2 * Real.pi)) * ∫ t : ℝ,
      (digamma ((1 / 2 + (t : ℂ) * I) / 2)).re *
        (a ^ 2 * (t - c) ^ 2 * Real.exp (-a ^ 2 * (t - c) ^ 2))

lemma primeSide_re {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (GaussianPrimeFormula.primeSide a c).re = realPrimeSide a c := by
  unfold GaussianPrimeFormula.primeSide realPrimeSide
  rw [reflected_prime_sum ha, pole_pair_conj, gamma_integral_real]
  simp only [add_re, sub_re, conj_re]
  rw [Complex.re_tsum (prime_terms_summable ha c)]
  simp_rw [prime_term_re ha]
  simp [GaussianFourier.tiltedKernel, kernel_eq_K ha, mul_re]
  ring

lemma primeSide_eq_realPrimeSide {a : ℝ} (ha : 0 < a) (c : ℝ) :
    GaussianPrimeFormula.primeSide a c = (realPrimeSide a c : ℂ) := by
  apply Complex.ext
  · simpa using primeSide_re ha c
  · simpa using primeSide_im_zero ha c

lemma RH_iff_realPrimeSide_nonneg :
    RiemannHypothesis ↔ ∀ a c : ℝ, 0 < a → 0 ≤ realPrimeSide a c := by
  rw [GaussianPrimeFormula.RH_iff_primeSide_nonneg]
  constructor <;> intro h a c ha
  · rw [← primeSide_re ha c]
    exact h a c ha
  · rw [primeSide_re ha c]
    exact h a c ha

end
end GaussianPrimeStructure
