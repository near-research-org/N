import Prelude

/-! **126: the high-degree part is coercive.** If a curve t on [−h, h] is orthogonal to the
polynomials of degree ≤ N, its transform is tiny at low frequency:
|T(r)|² ≤ ∫|t|² · 2 |r|^{2N+2} h^{2N+3} / ((2N+3) ((N+1)!)²).
Proof: subtract the degree-N Taylor polynomial of e^{iru}, which t does not see, and use
‖e^{ix} − Σ_{m≤N} (ix)^m/m!‖ ≤ |x|^{N+1}/(N+1)! (proved here by induction on N, for every real x).
This is the tool for a lower bound on Weil's form beyond log 2: the part of a curve orthogonal to
low-degree polynomials has its energy at high frequency, where space's slowing is large. -/

namespace N.Climb

open Complex MeasureTheory Set Finset

noncomputable section

/-- Taylor remainder of e^{it}. -/
def tay (n : ℕ) (t : ℝ) : ℂ := cexp (I * t) - ∑ m ∈ range n, (I * t) ^ m / (m.factorial : ℂ)

lemma hasDerivAt_tay (n : ℕ) (t : ℝ) : HasDerivAt (tay (n + 1)) (I * tay n t) t := by
  have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul I
  have hsum : HasDerivAt (fun t : ℝ => ∑ m ∈ range (n + 1), (I * (t : ℂ)) ^ m / (m.factorial : ℂ))
      (I * ∑ m ∈ range n, (I * (t : ℂ)) ^ m / (m.factorial : ℂ)) t := by
    induction n with
    | zero => simp; exact hasDerivAt_const _ _
    | succ k ih =>
      have e : (fun t : ℝ => ∑ m ∈ range (k + 1 + 1), (I * (t : ℂ)) ^ m / (m.factorial : ℂ)) =
          fun t : ℝ => (∑ m ∈ range (k + 1), (I * (t : ℂ)) ^ m / (m.factorial : ℂ)) +
            (I * (t : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ) := by
        funext s; rw [sum_range_succ]
      rw [e]
      have hp := (h1.fun_pow (k + 1)).div_const ((k + 1).factorial : ℂ)
      convert ih.add hp using 1
      rw [sum_range_succ, mul_add]
      congr 1
      push_cast
      rw [Nat.factorial_succ]; push_cast
      field_simp
  unfold tay
  convert (h1.cexp).sub hsum using 1
  rw [mul_sub]; ring

lemma norm_tay_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : ‖tay n x‖ ≤ x ^ n / n.factorial := by
  induction n generalizing x with
  | zero =>
    unfold tay; simp
  | succ k ih =>
    have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k + 1).factorial : ℝ))
        (t ^ k / (k.factorial : ℝ)) t := by
      intro t
      have := (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast
      field_simp
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := tay (k + 1)) (a := 0) (b := x)
      (f' := fun t => I * tay k t)
      (fun t _ => (hasDerivAt_tay k t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_tay k t).hasDerivWithinAt)
      (B := fun t => t ^ (k + 1) / ((k + 1).factorial : ℝ)) (B' := fun t => t ^ k / (k.factorial : ℝ))
      (by
        have : tay (k + 1) 0 = 0 := by
          unfold tay; simp [sum_range_succ']

        rw [this]; simp)
      hB
      (fun t ht => by rw [norm_mul, Complex.norm_I, one_mul]; exact ih ht.1)
    exact key ⟨hx, le_rfl⟩

/-- **Taylor remainder of e^{ix}, every real x.** -/
theorem norm_tay (n : ℕ) (x : ℝ) : ‖tay n x‖ ≤ |x| ^ n / n.factorial := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact norm_tay_nonneg n hx
  · have h := norm_tay_nonneg n (x := -x) (by linarith)
    have e : tay n (-x) = (starRingEnd ℂ) (tay n x) := by
      unfold tay
      rw [map_sub, map_sum, ← Complex.exp_conj]
      push_cast
      congr 1
      · congr 1; simp [Complex.conj_ofReal]
      · refine sum_congr rfl fun m _ => ?_
        rw [map_div₀, map_pow]; simp [Complex.conj_ofReal]
    rw [e, Complex.norm_conj] at h
    rwa [abs_of_nonpos hx]

#print axioms norm_tay

/-- Cauchy–Schwarz on the support, for any continuous kernel. -/
theorem norm_integral_sq_le {f k : ℝ → ℂ} (hc : Continuous f) (hk : Continuous k) {h : ℝ}
    (hfs : tsupport f ⊆ Icc (-h) h) :
    ‖∫ u, f u * k u‖ ^ 2 ≤ (∫ u, ‖f u‖ ^ 2) * ∫ u in Icc (-h) h, ‖k u‖ ^ 2 := by
  set S := Icc (-h) h
  have hoff : ∀ u, u ∉ S → f u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport (fun h' => hu (hfs h'))
  set g : ℝ → ℝ := S.indicator (fun u => ‖k u‖)
  have hfg : ∀ u, ‖f u‖ * ‖k u‖ = ‖f u‖ * g u := by
    intro u
    by_cases hu : u ∈ S
    · simp [g, indicator_of_mem hu]
    · simp [g, indicator_of_notMem hu, hoff u hu]
  have hfi2 : Integrable (fun u => ‖f u‖ ^ 2) := by
    have : (fun u => ‖f u‖ ^ 2) = S.indicator (fun u => ‖f u‖ ^ 2) := by
      funext u; by_cases hu : u ∈ S
      · simp [hu]
      · simp [hu, hoff u hu]
    rw [this]; exact ((hc.norm.pow 2).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg2 : (fun u => g u ^ 2) = S.indicator (fun u => ‖k u‖ ^ 2) := by
    funext u; by_cases hu : u ∈ S <;> simp [g, hu]
  have hg2i : Integrable (fun u => g u ^ 2) := by
    rw [hg2]; exact ((hk.norm.pow 2).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hfgi : Integrable (fun u => ‖f u‖ * g u) := by
    have hb : ∀ u, ‖f u‖ * g u = S.indicator (fun u => ‖f u‖ * ‖k u‖) u := by
      intro u; by_cases hu : u ∈ S <;> simp [g, hu]
    simp_rw [hb]
    exact ((hc.norm.mul hk.norm).integrableOn_Icc).integrable_indicator measurableSet_Icc
  set b := ∫ u, ‖f u‖ ^ 2
  set J := ∫ u, ‖f u‖ * g u
  set K := ∫ u, g u ^ 2
  have hK : K = ∫ u in S, ‖k u‖ ^ 2 := by
    simp only [K]; rw [hg2, integral_indicator measurableSet_Icc]
  have hF : ‖∫ u, f u * k u‖ ≤ J := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [J]; congr 1; funext u; rw [norm_mul, hfg]
  have hJ0 : 0 ≤ J := integral_nonneg fun u => mul_nonneg (norm_nonneg _)
    (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  have hq : ∀ s : ℝ, 0 ≤ b * (s * s) + (-2 * J) * s + K := by
    intro s
    have h0 : 0 ≤ ∫ u, (s * ‖f u‖ - g u) ^ 2 := integral_nonneg fun u => sq_nonneg _
    have hexp : (fun u => (s * ‖f u‖ - g u) ^ 2) =
        fun u => s ^ 2 * ‖f u‖ ^ 2 - 2 * s * (‖f u‖ * g u) + g u ^ 2 := by funext u; ring
    have i1 : Integrable (fun u => s ^ 2 * ‖f u‖ ^ 2) := hfi2.const_mul _
    have i2 : Integrable (fun u => 2 * s * (‖f u‖ * g u)) := hfgi.const_mul _
    have i12 : Integrable (fun u => s ^ 2 * ‖f u‖ ^ 2 - 2 * s * (‖f u‖ * g u)) := i1.sub i2
    rw [hexp, integral_add i12 hg2i, integral_sub i1 i2, integral_const_mul, integral_const_mul] at h0
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hJ2 : J ^ 2 ≤ b * K := by nlinarith
  rw [← hK]
  calc ‖∫ u, f u * k u‖ ^ 2 ≤ J ^ 2 := by gcongr
    _ ≤ b * K := hJ2

/-- **The high-degree part is coercive.** A curve orthogonal to the polynomials of degree ≤ N has
|T(r)|² ≤ ∫|t|² · 2 |r|^{2N+2} h^{2N+3} / ((2N+3)((N+1)!)²). -/
theorem tail_low_freq {t : ℝ → ℂ} (hc : Continuous t) {h : ℝ} (hh : 0 ≤ h)
    (hts : tsupport t ⊆ Icc (-h) h) (hcs : HasCompactSupport t) (N : ℕ)
    (horth : ∀ m ≤ N, ∫ u : ℝ, t u * (u : ℂ) ^ m = 0) (r : ℝ) :
    ‖Zeta23.paperFT t r‖ ^ 2 ≤ (∫ u, ‖t u‖ ^ 2) *
      (2 * |r| ^ (2 * N + 2) * h ^ (2 * N + 3) / ((2 * N + 3) * ((N + 1).factorial : ℝ) ^ 2)) := by
  have hint : ∀ m : ℕ, Integrable (fun u : ℝ => t u * (u : ℂ) ^ m) := fun m =>
    (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  have hT : Zeta23.paperFT t r = ∫ u, t u * tay (N + 1) (r * u) := by
    have hsplit : (fun u : ℝ => t u * tay (N + 1) (r * u)) = fun u =>
        t u * cexp (I * r * u) - ∑ m ∈ range (N + 1), ((I * r) ^ m / (m.factorial : ℂ)) * (t u * (u : ℂ) ^ m) := by
      funext u; unfold tay; rw [mul_sub, mul_sum]; congr 1
      · push_cast; ring_nf
      · refine sum_congr rfl fun m _ => ?_; push_cast; ring
    rw [hsplit, integral_sub, integral_finset_sum, Zeta23.paperFT_def]
    · rw [sum_eq_zero, sub_zero]
      intro m hm
      rw [integral_const_mul, horth m (Nat.lt_succ_iff.mp (mem_range.mp hm)), mul_zero]
    · intro m _; exact (hint m).const_mul _
    · exact (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
    · exact integrable_finset_sum _ fun m _ => (hint m).const_mul _
  have hk : Continuous (fun u : ℝ => tay (N + 1) (r * u)) := by unfold tay; fun_prop
  rw [hT]
  refine (norm_integral_sq_le hc hk hts).trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun u => by positivity))
  have hpt : ∀ u ∈ Icc (-h) h, ‖tay (N + 1) (r * u)‖ ^ 2 ≤
      (|r| ^ (N + 1) / ((N + 1).factorial : ℝ)) ^ 2 * u ^ (2 * N + 2) := by
    intro u _
    have := norm_tay (N + 1) (r * u)
    calc ‖tay (N + 1) (r * u)‖ ^ 2 ≤ (|r * u| ^ (N + 1) / ((N + 1).factorial : ℝ)) ^ 2 := by gcongr
      _ = _ := by
          have hu : (|u| ^ (N + 1)) ^ 2 = u ^ (2 * N + 2) := by
            rw [← pow_mul, mul_comm, pow_mul, sq_abs, ← pow_mul]; ring_nf
          rw [abs_mul, mul_pow, div_pow, div_pow, mul_pow, hu]; ring
  have hi1 : IntegrableOn (fun u => ‖tay (N + 1) (r * u)‖ ^ 2) (Icc (-h) h) := (hk.norm.pow 2).integrableOn_Icc
  have hi2 : IntegrableOn (fun u : ℝ => (|r| ^ (N + 1) / ((N + 1).factorial : ℝ)) ^ 2 * u ^ (2 * N + 2)) (Icc (-h) h) :=
    Continuous.integrableOn_Icc (by fun_prop)
  refine (setIntegral_mono_on hi1 hi2 measurableSet_Icc hpt).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_pow]
  have hf : ((N + 1).factorial : ℝ) ≠ 0 := by positivity
  have e1 : (-h) ^ (2 * N + 2 + 1) = -(h ^ (2 * N + 2 + 1)) := by
    exact Odd.neg_pow ⟨N + 1, by ring⟩ h
  rw [e1]
  rw [show |r| ^ (2 * N + 2) = (|r| ^ (N + 1)) ^ 2 by rw [← pow_mul]; ring_nf]
  field_simp
  push_cast
  ring

#print axioms tail_low_freq

end
end N.Climb
