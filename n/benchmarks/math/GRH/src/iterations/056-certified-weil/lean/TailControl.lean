import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set Finset

namespace WeilCert

theorem block_lower_bound {a b head tail cross value lowerHead lowerTail error : ℝ}
    (herror : 0 ≤ error)
    (hhead : lowerHead * a ^ 2 ≤ head)
    (htail : lowerTail * b ^ 2 ≤ tail)
    (hcross : |cross| ≤ error * a * b)
    (hvalue : value = head + tail + 2 * cross) :
    (min lowerHead lowerTail - error) * (a ^ 2 + b ^ 2) ≤ value := by
  have hh := mul_le_mul_of_nonneg_right (min_le_left lowerHead lowerTail) (sq_nonneg a)
  have ht := mul_le_mul_of_nonneg_right (min_le_right lowerHead lowerTail) (sq_nonneg b)
  have hc := neg_le_abs cross
  have hy := mul_nonneg herror (sq_nonneg (a - b))
  nlinarith

theorem orthogonal_block_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E → ℝ) (f u v : E) (cross lowerHead beta tailError couplingError : ℝ)
    (hf : f = u + v) (huv : inner ℝ u v = 0)
    (herror : 0 ≤ couplingError)
    (hhead : lowerHead * ‖u‖ ^ 2 ≤ Q u)
    (htail : (beta - tailError) * ‖v‖ ^ 2 ≤ Q v)
    (hcross : |cross| ≤ couplingError * ‖u‖ * ‖v‖)
    (hdecomp : Q f = Q u + Q v + 2 * cross) :
    (min lowerHead (beta - tailError) - couplingError) * ‖f‖ ^ 2 ≤ Q f := by
  have hn : ‖f‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hf, norm_add_sq_real, huv]
    ring
  rw [hn]
  exact block_lower_bound herror hhead htail hcross hdecomp

noncomputable def cosineTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (iteratedDeriv k Real.cos 0 / (k.factorial : ℝ)) * x ^ k

theorem cosineTaylor_eq_taylorWithin (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    cosineTaylor n x = taylorWithinEval Real.cos n (uIcc 0 x) 0 x := by
  rw [cosineTaylor, taylor_within_apply]
  apply sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
    Real.contDiff_cos.contDiffAt (left_mem_uIcc)]
  simp only [sub_zero, smul_eq_mul]
  ring

theorem cosineTaylor_zero (n : ℕ) : cosineTaylor n 0 = 1 := by
  unfold cosineTaylor
  rw [sum_eq_single 0]
  · simp
  · intro k hk hk0
    simp [hk0]
  · simp

theorem cosine_taylor_remainder (n : ℕ) (x : ℝ) :
    |Real.cos x - cosineTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, cosineTaylor_zero]
  rw [cosineTaylor_eq_taylorWithin n hx]
  obtain ⟨y, hy, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (Ne.symm hx) (Real.contDiff_cos.contDiffOn (n := (n + 1 : ℕ)))
  rw [heq, abs_div, abs_mul, abs_pow, sub_zero, Nat.abs_cast]
  calc
    |iteratedDeriv (n + 1) Real.cos y| * |x| ^ (n + 1) / ↑(n + 1).factorial
      ≤ 1 * |x| ^ (n + 1) / ↑(n + 1).factorial := by
        gcongr
        exact Real.abs_iteratedDeriv_cos_le_one _ _
    _ = _ := by ring

theorem cosine_taylor_window (n : ℕ) {L T t u : ℝ}
    (_hL : 0 ≤ L) (hT : 0 ≤ T) (ht : |t| ≤ T) (hu : |u| ≤ L) :
    |Real.cos (t * u) - cosineTaylor n (t * u)| ≤
      (T * L) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  apply (cosine_taylor_remainder n (t * u)).trans
  rw [abs_mul]
  gcongr

theorem integral_kernel_bound_of_cancellation
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f K P : α → ℝ) (r : ℝ)
    (hf : Integrable f μ)
    (hK : Integrable (fun x => f x * K x) μ)
    (hP : Integrable (fun x => f x * P x) μ)
    (hzero : ∫ x, f x * P x ∂μ = 0)
    (happrox : ∀ᵐ x ∂μ, |K x - P x| ≤ r) :
    |∫ x, f x * K x ∂μ| ≤ r * ∫ x, |f x| ∂μ := by
  have heq : (∫ x, f x * K x ∂μ) = ∫ x, f x * (K x - P x) ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub hK hP, hzero, sub_zero]
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∫ x, f x * (K x - P x) ∂μ‖ ≤ ∫ x, |f x| * r ∂μ := by
      apply norm_integral_le_of_norm_le (hf.norm.mul_const r)
      filter_upwards [happrox] with x hx
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = r * ∫ x, |f x| ∂μ := by rw [integral_mul_const]; ring

theorem cosine_integral_bound_of_taylor_cancellation
    (μ : Measure ℝ) (f : ℝ → ℝ) (n : ℕ) (L T t : ℝ)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (ht : |t| ≤ T)
    (hsupport : ∀ᵐ u ∂μ, |u| ≤ L)
    (hf : Integrable f μ)
    (hK : Integrable (fun u => f u * Real.cos (t * u)) μ)
    (hP : Integrable (fun u => f u * cosineTaylor n (t * u)) μ)
    (hzero : ∫ u, f u * cosineTaylor n (t * u) ∂μ = 0) :
    |∫ u, f u * Real.cos (t * u) ∂μ| ≤
      ((T * L) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ∫ u, |f u| ∂μ := by
  apply integral_kernel_bound_of_cancellation μ f _ _ _ hf hK hP hzero
  filter_upwards [hsupport] with u hu
  exact cosine_taylor_window n hL hT ht hu

theorem cosineTaylor_integral_of_moments
    (μ : Measure ℝ) (f : ℝ → ℝ) (n : ℕ) (t : ℝ)
    (hmom : ∀ k ≤ n, Integrable (fun u => f u * u ^ k) μ ∧
      (∫ u, f u * u ^ k ∂μ) = 0) :
    Integrable (fun u => f u * cosineTaylor n (t * u)) μ ∧
      (∫ u, f u * cosineTaylor n (t * u) ∂μ) = 0 := by
  have heq : (fun u => f u * cosineTaylor n (t * u)) =
      fun u => ∑ k ∈ range (n + 1),
        ((iteratedDeriv k Real.cos 0 / (k.factorial : ℝ)) * t ^ k) * (f u * u ^ k) := by
    funext u
    simp only [cosineTaylor, mul_sum, mul_pow]
    apply sum_congr rfl
    intro k hk
    ring
  rw [heq]
  have hi : ∀ k ∈ range (n + 1), Integrable
      (fun u => ((iteratedDeriv k Real.cos 0 / (k.factorial : ℝ)) * t ^ k) *
        (f u * u ^ k)) μ := by
    intro k hk
    exact (hmom k (by simpa using mem_range.mp hk)).1.const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  apply sum_eq_zero
  intro k hk
  rw [integral_const_mul, (hmom k (by simpa using mem_range.mp hk)).2, mul_zero]

theorem integral_abs_le_sqrt_mass_mul_L2
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : MemLp f 2 μ) :
    (∫ x, |f x| ∂μ) ≤ Real.sqrt (μ.real univ) * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (f := f) (g := fun _ => (1 : ℝ)) (by simpa using hf) (memLp_const 1)
  simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two, sq_abs,
    one_pow, integral_const, smul_eq_mul, ← Real.sqrt_eq_rpow, mul_comm, one_mul] using h

theorem cosine_integral_L2_bound_of_moments
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) (n : ℕ) (L T t : ℝ)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (ht : |t| ≤ T)
    (hsupport : ∀ᵐ u ∂μ, |u| ≤ L)
    (hf : MemLp f 2 μ)
    (hK : Integrable (fun u => f u * Real.cos (t * u)) μ)
    (hmom : ∀ k ≤ n, Integrable (fun u => f u * u ^ k) μ ∧
      (∫ u, f u * u ^ k ∂μ) = 0) :
    |∫ u, f u * Real.cos (t * u) ∂μ| ≤
      ((T * L) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        Real.sqrt (μ.real univ) * Real.sqrt (∫ u, f u ^ 2 ∂μ) := by
  obtain ⟨hP, hzero⟩ := cosineTaylor_integral_of_moments μ f n t hmom
  have hi : Integrable f μ := by simpa using (hmom 0 (by omega)).1
  calc
    |∫ u, f u * Real.cos (t * u) ∂μ| ≤
        ((T * L) ^ (n + 1) / ((n + 1).factorial : ℝ)) * ∫ u, |f u| ∂μ :=
      cosine_integral_bound_of_taylor_cancellation μ f n L T t hL hT ht
        hsupport hi hK hP hzero
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_mass_mul_L2 μ f hf) (by positivity)

theorem pilot_cosine_remainder :
    ((20 : ℝ) * (1 / 2)) ^ 60 / ((60 : ℕ).factorial : ℝ) ≤ 1 / (10 : ℝ) ^ 21 := by
  norm_num

noncomputable def exponentialTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), x ^ k / (k.factorial : ℝ)

theorem exponentialTaylor_eq_taylorWithin (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    exponentialTaylor n x = taylorWithinEval Real.exp n (uIcc 0 x) 0 x := by
  rw [exponentialTaylor, taylor_within_apply]
  apply sum_congr rfl
  intro k hk
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
    Real.contDiff_exp.contDiffAt (left_mem_uIcc), iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  simp [div_eq_mul_inv, mul_comm]

theorem exponentialTaylor_zero (n : ℕ) : exponentialTaylor n 0 = 1 := by
  unfold exponentialTaylor
  rw [sum_eq_single 0]
  · simp
  · intro k hk hk0
    simp [hk0]
  · simp

theorem exponential_taylor_remainder (n : ℕ) (x : ℝ) :
    |Real.exp x - exponentialTaylor n x| ≤
      Real.exp |x| * |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · simp [hx, exponentialTaylor_zero]
  rw [exponentialTaylor_eq_taylorWithin n hx]
  obtain ⟨y, hy, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (Ne.symm hx) (Real.contDiff_exp.contDiffOn (n := (n + 1 : ℕ)))
  rw [heq, abs_div, abs_mul, abs_pow, sub_zero, Nat.abs_cast,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp, abs_of_pos (Real.exp_pos y)]
  gcongr
  exact hy.2.le.trans (max_le (abs_nonneg x) (le_abs_self x))

theorem pole_taylor_window (n : ℕ) {L u : ℝ}
    (hL : 0 ≤ L) (hu : |u| ≤ L) :
    |Real.exp (-u / 2) - exponentialTaylor n (-u / 2)| ≤
      Real.exp (L / 2) * (L / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  apply (exponential_taylor_remainder n (-u / 2)).trans
  rw [abs_div, abs_neg]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr

theorem exponentialTaylor_integral_of_moments
    (μ : Measure ℝ) (f : ℝ → ℝ) (n : ℕ) (t : ℝ)
    (hmom : ∀ k ≤ n, Integrable (fun u => f u * u ^ k) μ ∧
      (∫ u, f u * u ^ k ∂μ) = 0) :
    Integrable (fun u => f u * exponentialTaylor n (t * u)) μ ∧
      (∫ u, f u * exponentialTaylor n (t * u) ∂μ) = 0 := by
  have heq : (fun u => f u * exponentialTaylor n (t * u)) =
      fun u => ∑ k ∈ range (n + 1),
        (t ^ k / (k.factorial : ℝ)) * (f u * u ^ k) := by
    funext u
    simp only [exponentialTaylor, mul_sum, mul_pow]
    apply sum_congr rfl
    intro k hk
    ring
  rw [heq]
  have hi : ∀ k ∈ range (n + 1), Integrable
      (fun u => (t ^ k / (k.factorial : ℝ)) * (f u * u ^ k)) μ := by
    intro k hk
    exact (hmom k (by simpa using mem_range.mp hk)).1.const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  apply sum_eq_zero
  intro k hk
  rw [integral_const_mul, (hmom k (by simpa using mem_range.mp hk)).2, mul_zero]

theorem pole_integral_L2_bound_of_moments
    (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) (n : ℕ) (L : ℝ)
    (hL : 0 ≤ L) (hsupport : ∀ᵐ u ∂μ, |u| ≤ L)
    (hf : MemLp f 2 μ)
    (hK : Integrable (fun u => f u * Real.exp (-u / 2)) μ)
    (hmom : ∀ k ≤ n, Integrable (fun u => f u * u ^ k) μ ∧
      (∫ u, f u * u ^ k ∂μ) = 0) :
    |∫ u, f u * Real.exp (-u / 2) ∂μ| ≤
      (Real.exp (L / 2) * (L / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        Real.sqrt (μ.real univ) * Real.sqrt (∫ u, f u ^ 2 ∂μ) := by
  obtain ⟨hP, hzero⟩ := exponentialTaylor_integral_of_moments μ f n (-1 / 2) hmom
  have heq : (fun u : ℝ => (-1 / 2) * u) = fun u => -u / 2 := by funext u; ring
  simp only [heq] at hP hzero
  have hi : Integrable f μ := by simpa using (hmom 0 (by omega)).1
  have hr := integral_kernel_bound_of_cancellation μ f (fun u => Real.exp (-u / 2))
    (fun u => exponentialTaylor n (-u / 2))
    (Real.exp (L / 2) * (L / 2) ^ (n + 1) / ((n + 1).factorial : ℝ))
    hi hK hP hzero (by
      filter_upwards [hsupport] with u hu
      exact pole_taylor_window n hL hu)
  apply hr.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_mass_mul_L2 μ f hf) (by positivity)

theorem weighted_product_integral_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (w F G : α → ℝ) (A B : ℝ)
    (hw : Integrable w μ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ᵐ t ∂μ, |F t| ≤ A) (hG : ∀ᵐ t ∂μ, |G t| ≤ B) :
    |∫ t, w t * F t * G t ∂μ| ≤ (∫ t, |w t| ∂μ) * A * B := by
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ t, w t * F t * G t ∂μ‖ ≤ ∫ t, |w t| * A * B ∂μ := by
      apply norm_integral_le_of_norm_le ((hw.norm.mul_const A).mul_const B)
      filter_upwards [hF, hG] with t htF htG
      simp only [Real.norm_eq_abs, abs_mul]
      gcongr
    _ = _ := by rw [integral_mul_const, integral_mul_const]

theorem reduced_tail_lower_of_uniform_fourier_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (w F : α → ℝ)
    (beta W r size pole value : ℝ)
    (hw : Integrable w μ) (hr : 0 ≤ r) (hs : 0 ≤ size)
    (hW : (∫ t, |w t| ∂μ) ≤ W)
    (hF : ∀ᵐ t ∂μ, |F t| ≤ r * size)
    (hvalue : value = beta * size ^ 2 + 2 * pole ^ 2 + ∫ t, w t * F t * F t ∂μ) :
    (beta - W * r ^ 2) * size ^ 2 ≤ value := by
  have hb := weighted_product_integral_bound μ w F F (r * size) (r * size)
    hw (mul_nonneg hr hs) (mul_nonneg hr hs) hF hF
  have hh := mul_le_mul_of_nonneg_right hW (sq_nonneg (r * size))
  have hn := neg_le_abs (∫ t, w t * F t * F t ∂μ)
  nlinarith [sq_nonneg pole]

theorem coupling_bound_of_uniform_kernel_bounds
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (w F G : α → ℝ)
    (W a b p q u v poleHead poleTail cross : ℝ)
    (hw : Integrable w μ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hW : (∫ t, |w t| ∂μ) ≤ W)
    (hF : ∀ᵐ t ∂μ, |F t| ≤ a * u) (hG : ∀ᵐ t ∂μ, |G t| ≤ b * v)
    (hPH : |poleHead| ≤ p * u) (hPT : |poleTail| ≤ q * v)
    (hcross : cross = 2 * poleHead * poleTail + ∫ t, w t * F t * G t ∂μ) :
    |cross| ≤ (2 * p * q + W * a * b) * u * v := by
  have hfreq := weighted_product_integral_bound μ w F G (a * u) (b * v)
    hw (mul_nonneg ha hu) (mul_nonneg hb hv) hF hG
  have hwgt := mul_le_mul_of_nonneg_right hW (mul_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))
  have hpoles : |poleHead| * |poleTail| ≤ (p * u) * (q * v) :=
    mul_le_mul hPH hPT (abs_nonneg _) (mul_nonneg hp hu)
  rw [hcross]
  calc
    |2 * poleHead * poleTail + ∫ t, w t * F t * G t ∂μ| ≤
        |2 * poleHead * poleTail| + |∫ t, w t * F t * G t ∂μ| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith

#print axioms orthogonal_block_lower_bound
#print axioms cosine_taylor_remainder
#print axioms cosine_taylor_window
#print axioms cosine_integral_bound_of_taylor_cancellation
#print axioms cosine_integral_L2_bound_of_moments
#print axioms pilot_cosine_remainder
#print axioms pole_integral_L2_bound_of_moments
#print axioms reduced_tail_lower_of_uniform_fourier_bound
#print axioms coupling_bound_of_uniform_kernel_bounds

end WeilCert
