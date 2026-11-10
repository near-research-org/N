import Mathlib

/-! **118: spins pointing every way — the mean-value law.**

D(t) = Σ_{n∈S} a_n e^{−it log n}: each n is a spin turning at speed log n.
`mean_value`: (1/T) ∫₀^T |D(t)|² dt → Σ_{n∈S} |a_n|²  as T → ∞.
The cross terms (alignments) average away: on average over turning time the energy of spins
pointing every way is the sum of their energies. -/

namespace N.MeanValue

open Complex Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- The spins. -/
def D (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ := ∑ n ∈ S, a n * cexp (-(t * Real.log n : ℝ) * I)

/-- One cross term's integral is bounded independently of T. -/
lemma cross_bound {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    ‖∫ t in (0 : ℝ)..T, cexp ((c * t : ℝ) * I)‖ ≤ 2 / |c| := by
  have hcI : (c : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hc) I_ne_zero
  have hc2 : ∫ t in (0 : ℝ)..T, cexp ((c * t : ℝ) * I) = ∫ t in (0 : ℝ)..T, cexp ((c : ℂ) * I * t) :=
    intervalIntegral.integral_congr fun t _ => by push_cast; ring_nf
  rw [hc2, integral_exp_mul_complex hcI, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg c)
  refine (norm_sub_le _ _).trans ?_
  have e1 : ‖cexp ((c : ℂ) * I * T)‖ = 1 := by
    rw [show (c : ℂ) * I * T = ((c * T : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have e2 : ‖cexp ((c : ℂ) * I * ((0 : ℝ) : ℂ))‖ = 1 := by simp
  rw [e1, e2]; norm_num

/-- |D(t)|² as a double sum of turning terms. -/
lemma normSq_D (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ((‖D S a t‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ S, ∑ m ∈ S, a n * conj (a m) *
      cexp (((Real.log m - Real.log n) * t : ℝ) * I) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', D, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have : conj (-((t * Real.log m : ℝ) : ℂ) * I) = ((t * Real.log m : ℝ) : ℂ) * I := by
    rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [this]
  have hexp : cexp (-((t * Real.log n : ℝ) : ℂ) * I) * cexp (((t * Real.log m : ℝ) : ℂ) * I) =
      cexp (((Real.log m - Real.log n) * t : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc a n * cexp (-((t * Real.log n : ℝ) : ℂ) * I) * (conj (a m) * cexp (((t * Real.log m : ℝ) : ℂ) * I))
      = a n * conj (a m) * (cexp (-((t * Real.log n : ℝ) : ℂ) * I) * cexp (((t * Real.log m : ℝ) : ℂ) * I)) := by ring
    _ = _ := by rw [hexp]

lemma cont_term (c : ℝ) : Continuous (fun t : ℝ => cexp ((c * t : ℝ) * I)) := by fun_prop

/-- **The mean-value law:** the average energy of the spins over turning time is the sum of
their energies. S must consist of positive integers (distinct speeds log n). -/
theorem mean_value (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℂ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖D S a t‖ ^ 2) atTop
      (𝓝 (∑ n ∈ S, ‖a n‖ ^ 2)) := by
  -- distinct births turn at distinct speeds
  have hlog : ∀ n ∈ S, ∀ m ∈ S, m ≠ n → Real.log m - Real.log n ≠ 0 := by
    intro n hn m hm hmn h
    apply hmn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hS n hn
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hS m hm
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hm0) (Set.mem_Ioi.mpr hn0) (by linarith)
    exact_mod_cast this
  -- the off-diagonal part
  set O : ℝ → ℂ := fun T => ∑ n ∈ S, ∑ m ∈ S.erase n, a n * conj (a m) *
    ∫ t in (0 : ℝ)..T, cexp (((Real.log m - Real.log n) * t : ℝ) * I)
  set B : ℝ := ∑ n ∈ S, ∑ m ∈ S.erase n, ‖a n‖ * ‖a m‖ * (2 / |Real.log m - Real.log n|)
  have hO : ∀ T, ‖O T‖ ≤ B := by
    intro T
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun m hm => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (cross_bound (hlog n hn m (Finset.mem_of_mem_erase hm)
      (Finset.ne_of_mem_erase hm)) T) (by positivity)
  -- the exact identity: ∫|D|² = T Σ|a|² + O(T)
  have hid : ∀ T : ℝ, ((∫ t in (0 : ℝ)..T, ‖D S a t‖ ^ 2 : ℝ) : ℂ) = T * ∑ n ∈ S, ((‖a n‖ ^ 2 : ℝ) : ℂ) + O T := by
    intro T
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [normSq_D]
    rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum fun m _ =>
        (show Continuous (fun x : ℝ => a n * conj (a m) * cexp (((Real.log m - Real.log n) * x : ℝ) * I)) by
          fun_prop).intervalIntegrable _ _]
      rw [← Finset.add_sum_erase S _ hn]
      congr 1
      · simp only [sub_self, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
          intervalIntegral.integral_const, sub_zero]
        rw [Complex.mul_conj', Complex.real_smul]; push_cast; ring
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul]
    · exact (continuous_finsetSum _ fun m _ => continuous_const.mul (cont_term _)).intervalIntegrable _ _
  -- divide by T
  have hval : Tendsto (fun T : ℝ => ((∑ n ∈ S, ‖a n‖ ^ 2 : ℝ) : ℂ) + O T / T) atTop
      (𝓝 ((∑ n ∈ S, ‖a n‖ ^ 2 : ℝ) : ℂ)) := by
    have h0 : Tendsto (fun T : ℝ => O T / T) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hB : Tendsto (fun T : ℝ => B / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hB
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
      exact div_le_div_of_nonneg_right (hO T) hT.le
    simpa using tendsto_const_nhds.add h0
  have hre := (Complex.continuous_re.tendsto _).comp hval
  simp only [Function.comp_def, Complex.add_re, Complex.ofReal_re] at hre
  refine (hre.congr' ?_).congr' (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop 0] with T hT
  have h := congrArg Complex.re (hid T)
  rw [Complex.ofReal_re] at h
  rw [h, Complex.add_re, Complex.re_ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  have : (O T / T).re = (O T).re / T := by
    rw [show (O T / (T : ℂ)) = O T * ((1 / T : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]; ring
  rw [this]
  field_simp

#print axioms mean_value

/-- **The births' arrows on average:** with a_n = μ(n)/√n over n ≤ N, the average energy over
turning time is Σ_{n≤N} μ(n)²/n, at most 1 + log N. Aligned, the same arrows would have energy
(Σ_{n≤N} |μ(n)|/√n)², of size N: spins pointing every way cancel. -/
theorem births_mean (N : ℕ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T,
        ‖D (Finset.Icc 1 N) (fun n => ((ArithmeticFunction.moebius n : ℝ) / Real.sqrt n : ℝ)) t‖ ^ 2) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ)) ^ 2 / n)) ∧
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ)) ^ 2 / n ≤ 1 + Real.log N := by
  constructor
  · have h := mean_value (Finset.Icc 1 N) (fun n hn => (Finset.mem_Icc.mp hn).1)
      (fun n => ((((ArithmeticFunction.moebius n : ℝ) / Real.sqrt n) : ℝ) : ℂ))
    convert h using 2
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hn0.le]
  · have hle : ∀ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℝ)) ^ 2 / n ≤ 1 / n := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      apply div_le_div_of_nonneg_right _ hn0.le
      have h1 : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ), sq_abs (ArithmeticFunction.moebius n : ℝ)]
    refine (Finset.sum_le_sum hle).trans ?_
    have hH : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n = harmonic N := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    rw [hH]
    exact harmonic_le_one_add_log N

#print axioms births_mean

end
end N.MeanValue
