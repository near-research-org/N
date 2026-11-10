import PrimeNumberTheoremAnd.IEANTN.KadiriZeroCounting

/-! The all-zero Gaussian sum is convergent; RH makes it nonnegative.
This module deliberately does not import the unfinished WeilZeroSide module. -/
namespace WeilZetaProved
open Complex Kadiri

noncomputable def probe (z : ℂ) : ℂ := z ^ 2 * exp (-z ^ 2)
noncomputable def freq (ρ : ℂ) : ℂ := -I * (ρ - 1 / 2)
noncomputable def zeroSide (a c : ℝ) : ℂ :=
  riemannZeta.zeroes_sum (.Ioo 0 1) (.univ : Set ℝ) (fun ρ ↦ probe (a * (freq ρ - c)))

lemma probe_norm (z : ℂ) :
    ‖probe z‖ = (z.re ^ 2 + z.im ^ 2) * Real.exp (z.im ^ 2 - z.re ^ 2) := by
  rw [probe, norm_mul, norm_pow, Complex.norm_exp, Complex.sq_norm]
  congr 1
  · simp [Complex.normSq_apply, pow_two]
  · congr 1
    simp [pow_two, Complex.mul_re]

/-- A Gaussian has a polynomial inverse-square majorant throughout a horizontal strip. -/
lemma probe_norm_mul_sq_le (z : ℂ) :
    ‖probe z‖ * z.re ^ 2 ≤ (2 + z.im ^ 2) * Real.exp (z.im ^ 2) := by
  have hq := Real.quadratic_le_exp_of_nonneg (sq_nonneg z.re)
  have hl := Real.add_one_le_exp (z.re ^ 2)
  have he := Real.exp_pos (z.re ^ 2)
  have hpoly : (z.re ^ 2 + z.im ^ 2) * z.re ^ 2 ≤
      (2 + z.im ^ 2) * Real.exp (z.re ^ 2) := by
    have hx : (z.re ^ 2) ^ 2 ≤ 2 * Real.exp (z.re ^ 2) := by nlinarith [sq_nonneg z.re]
    have hx' : z.re ^ 2 ≤ Real.exp (z.re ^ 2) := by linarith
    have hy := mul_le_mul_of_nonneg_left hx' (sq_nonneg z.im)
    nlinarith
  rw [probe_norm, Real.exp_sub]
  have hm := mul_le_mul_of_nonneg_right hpoly
    (div_nonneg (Real.exp_pos (z.im ^ 2)).le he.le)
  convert hm using 1 <;> field_simp

lemma freq_re (ρ : ℂ) : (freq ρ).re = ρ.im := by simp [freq]
lemma freq_im (ρ : ℂ) : (freq ρ).im = 1 / 2 - ρ.re := by simp [freq]

lemma probe_bound (a c : ℝ) (ha : a ≠ 0) (ρ : NontrivialZeros)
    (hd : 1 ≤ |c - (ρ : ℂ).im|) :
    ‖probe (a * (freq ρ.val - c))‖ ≤
      ((2 + a ^ 2) * Real.exp (a ^ 2) / a ^ 2) * |c - (ρ : ℂ).im|⁻¹ ^ 2 := by
  let z : ℂ := a * (freq ρ.val - c)
  have hx : z.re = a * ((ρ : ℂ).im - c) := by simp [z, freq_re]
  have hy : z.im = a * (1 / 2 - (ρ : ℂ).re) := by simp [z, freq_im]
  have hre := ρ.property.1
  have hb : (1 / 2 - (ρ : ℂ).re) ^ 2 ≤ 1 := by
    nlinarith [hre.1, hre.2]
  have hy2 : z.im ^ 2 ≤ a ^ 2 := by
    rw [hy, mul_pow]
    simpa using mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  have h1 := probe_norm_mul_sq_le z
  have h2 : (2 + z.im ^ 2) * Real.exp (z.im ^ 2) ≤
      (2 + a ^ 2) * Real.exp (a ^ 2) := by gcongr
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hd2 : 0 < (c - (ρ : ℂ).im) ^ 2 := by
    have : c - (ρ : ℂ).im ≠ 0 := by intro h; norm_num [h] at hd
    exact sq_pos_of_ne_zero this
  have h3 : ‖probe z‖ * (c - (ρ : ℂ).im) ^ 2 ≤
      (2 + a ^ 2) * Real.exp (a ^ 2) / a ^ 2 := by
    apply (le_div_iff₀ ha2).2
    convert h1.trans h2 using 1
    rw [hx]
    ring
  change ‖probe z‖ ≤ _
  have h4 := (le_div_iff₀ hd2).2 h3
  convert h4 using 1
  simp only [inv_pow, sq_abs, div_eq_mul_inv]

/-- Absolute convergence of the complete multiplicity-weighted zero sum, without RH. -/
theorem summable_zeroSide (a c : ℝ) :
    Summable (fun ρ : riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ) ↦
      probe (a * (freq ρ.val - c)) * (riemannZeta.order ρ.val : ℂ)) := by
  by_cases ha : a = 0
  · subst a
    simp [probe]
  let C : ℝ := (2 + a ^ 2) * Real.exp (a ^ 2) / a ^ 2
  have htail := (weighted_zeroImagSquareTail_shifted_summable ((c : ℂ) * I)).mul_left C
  refine Summable.of_norm_bounded_eventually htail ?_
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (nontrivialZeros_shifted_abs_im_lt_one_finite ((c : ℂ) * I))
  intro ρ hbad
  rw [Set.mem_ofPred_eq] at hbad ⊢
  by_contra hsmall
  have hd : 1 ≤ |c - (ρ : ℂ).im| := by simpa using le_of_not_gt hsmall
  apply hbad
  have hord : (0 : ℝ) ≤ (riemannZeta.order ρ.val : ℝ) := by
    exact_mod_cast riemannZeta_order_nonneg (nontrivialZero_ne_one ρ)
  have hb := mul_le_mul_of_nonneg_right (probe_bound a c ha ρ hd) hord
  simpa [norm_mul, Complex.norm_intCast, abs_of_nonneg hord, C, mul_assoc, mul_left_comm,
    mul_comm] using hb

/-- Under RH each summand is a nonnegative real number, hence so is the infinite sum. -/
theorem zeroSide_nonneg_of_RH (hRH : RiemannHypothesis) (a c : ℝ) :
    0 ≤ (zeroSide a c).re := by
  unfold zeroSide riemannZeta.zeroes_sum
  rw [Complex.re_tsum (summable_zeroSide a c)]
  apply tsum_nonneg
  intro ρ
  have hre : (ρ : ℂ).re = 1 / 2 := by
    apply hRH ρ ρ.property.2.2
    · rintro ⟨n, hn⟩
      have hp := ρ.property.1.1
      rw [hn] at hp
      simp at hp
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · exact nontrivialZero_ne_one ρ
  have hf : freq (ρ : ℂ) = ((ρ : ℂ).im : ℂ) := by
    apply Complex.ext <;> simp [freq_re, freq_im, hre]
  have hord : (0 : ℝ) ≤ (riemannZeta.order ρ.val : ℝ) := by
    exact_mod_cast riemannZeta_order_nonneg (nontrivialZero_ne_one ρ)
  have he : (a : ℂ) * (freq ρ.val - c) = ((a * ((ρ : ℂ).im - c) : ℝ) : ℂ) := by
    rw [hf]
    push_cast
    rfl
  rw [he]
  have hp (x : ℝ) : probe (x : ℂ) = ((x ^ 2 * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
    unfold probe
    push_cast
    rfl
  rw [hp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, mul_zero, sub_zero]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hord

/-- info: 'WeilZetaProved.summable_zeroSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_zeroSide
/-- info: 'WeilZetaProved.zeroSide_nonneg_of_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroSide_nonneg_of_RH
end WeilZetaProved
