import Mathlib

/-! **121: prime clocks return near home with positive frequency (Kronecker density).**

Each prime p is a clock turning at speed log p: its hand at time τ is e^{-iτ log p}.
`prime_clocks_return`: for finitely many primes, the set of times τ ∈ [0,T] at which every
clock is within η of home has measure ≥ c·T for all large T.
`prime_clocks_reach`: the same for any target phase vector θ (every clock within η of e^{iθ_p}).

Route (no Weyl equidistribution):
1. independence of the speeds: Σ m_p log p = Σ m'_p log p (m, m' ∈ ℕ^P) forces m = m'
   (unique factorization);
2. the kernel D(τ) = Π_p ((1 + e^{-iθ_p} e^{-iτ log p})/2)^N, so |D|² ≤ 1, and |D|² ≤ (1-η²/4)^N
   whenever some clock is η-far from its target (parallelogram law |1+z|² + |1-z|² = 4);
3. expanding, D is an exponential sum over m ∈ {0..N}^P with frequencies Σ m_p log p, distinct
   by 1, so the mean-value law (118, generalized to any distinct speeds) gives
   (1/T)∫₀^T |D|² → (Σ_k (C(N,k)/2^N)²)^|P| ≥ (N+1)^{-|P|};
4. choose N with (1-η²/4)^N < (N+1)^{-|P|}/2 and compare integrals. -/

namespace N.Kronecker

open Complex Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-! ### 1. The mean-value law for arbitrary distinct speeds (generalizing 118) -/

/-- One cross term's integral is bounded independently of T (as in 118). -/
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

/-- An exponential sum with speeds `lam`. -/
def ES {α : Type*} (S : Finset α) (lam : α → ℝ) (a : α → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ S, a j * cexp (-(t * lam j : ℝ) * I)

lemma normSq_ES {α : Type*} (S : Finset α) (lam : α → ℝ) (a : α → ℂ) (t : ℝ) :
    ((‖ES S lam a t‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ S, ∑ m ∈ S, a n * conj (a m) *
      cexp (((lam m - lam n) * t : ℝ) * I) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ES, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have : conj (-((t * lam m : ℝ) : ℂ) * I) = ((t * lam m : ℝ) : ℂ) * I := by
    rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [this]
  have hexp : cexp (-((t * lam n : ℝ) : ℂ) * I) * cexp (((t * lam m : ℝ) : ℂ) * I) =
      cexp (((lam m - lam n) * t : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc a n * cexp (-((t * lam n : ℝ) : ℂ) * I) * (conj (a m) * cexp (((t * lam m : ℝ) : ℂ) * I))
      = a n * conj (a m) * (cexp (-((t * lam n : ℝ) : ℂ) * I) * cexp (((t * lam m : ℝ) : ℂ) * I)) := by ring
    _ = _ := by rw [hexp]

lemma cont_term (c : ℝ) : Continuous (fun t : ℝ => cexp ((c * t : ℝ) * I)) := by fun_prop

/-- **Mean-value law, distinct speeds:** (1/T) ∫₀^T |Σ a_j e^{-it λ_j}|² → Σ |a_j|². -/
theorem mean_value_gen {α : Type*} (S : Finset α) (lam : α → ℝ) (hlam : Set.InjOn lam S)
    (a : α → ℂ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, ‖ES S lam a t‖ ^ 2) atTop
      (𝓝 (∑ n ∈ S, ‖a n‖ ^ 2)) := by
  classical
  have hlog : ∀ n ∈ S, ∀ m ∈ S, m ≠ n → lam m - lam n ≠ 0 := by
    intro n hn m hm hmn h
    exact hmn (hlam hm hn (by linarith))
  set O : ℝ → ℂ := fun T => ∑ n ∈ S, ∑ m ∈ S.erase n, a n * conj (a m) *
    ∫ t in (0 : ℝ)..T, cexp (((lam m - lam n) * t : ℝ) * I)
  set B : ℝ := ∑ n ∈ S, ∑ m ∈ S.erase n, ‖a n‖ * ‖a m‖ * (2 / |lam m - lam n|)
  have hO : ∀ T, ‖O T‖ ≤ B := by
    intro T
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun m hm => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (cross_bound (hlog n hn m (Finset.mem_of_mem_erase hm)
      (Finset.ne_of_mem_erase hm)) T) (by positivity)
  have hid : ∀ T : ℝ, ((∫ t in (0 : ℝ)..T, ‖ES S lam a t‖ ^ 2 : ℝ) : ℂ) =
      T * ∑ n ∈ S, ((‖a n‖ ^ 2 : ℝ) : ℂ) + O T := by
    intro T
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [normSq_ES]
    rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum fun m _ =>
        (show Continuous (fun x : ℝ => a n * conj (a m) * cexp (((lam m - lam n) * x : ℝ) * I)) by
          fun_prop).intervalIntegrable _ _]
      rw [← Finset.add_sum_erase S _ hn]
      congr 1
      · simp only [sub_self, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
          intervalIntegral.integral_const, sub_zero]
        rw [Complex.mul_conj', Complex.real_smul]; push_cast; ring
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul]
    · exact (continuous_finsetSum _ fun m _ => continuous_const.mul (cont_term _)).intervalIntegrable _ _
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

/-! ### 2. The kernel: a product of clocks, expanded as an exponential sum -/

section Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The kernel D(τ) = Π_i ((1 + e^{-iθ_i} e^{-iτω_i})/2)^N. -/
def kern (ω θ : ι → ℝ) (N : ℕ) (τ : ℝ) : ℂ :=
  ∏ i, ((1 + cexp (-(θ i : ℂ) * I) * cexp (-(τ * ω i : ℝ) * I)) / 2) ^ N

/-- Its coefficients over the box {0..N}^ι. -/
def coef (θ : ι → ℝ) (N : ℕ) (m : ι → ℕ) : ℂ :=
  ∏ i, ((N.choose (m i) : ℂ) / 2 ^ N * cexp (-(θ i : ℂ) * I) ^ (m i))

/-- The speed of the multi-index m: Σ m_i ω_i. -/
def speed (ω : ι → ℝ) (m : ι → ℕ) : ℝ := ∑ i, (m i : ℝ) * ω i

/-- The box {0..N}^ι. -/
def box (N : ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (N + 1)

lemma one_clock (u : ℂ) (x : ℝ) (N : ℕ) :
    ((1 + u * cexp (-(x : ℂ) * I)) / 2) ^ N =
      ∑ k ∈ Finset.range (N + 1), ((N.choose k : ℂ) / 2 ^ N * u ^ k) * cexp (-((k : ℝ) * x : ℝ) * I) := by
  rw [div_pow, add_comm, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma kern_eq (ω θ : ι → ℝ) (N : ℕ) (τ : ℝ) :
    kern ω θ N τ = ES (box N) (speed ω) (coef θ N) τ := by
  classical
  unfold kern ES box coef speed
  simp_rw [one_clock]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma norm_phase (θ : ℝ) : ‖cexp (-(θ : ℂ) * I)‖ = 1 := by
  rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma coef_sq (θ : ι → ℝ) (N : ℕ) :
    ∑ m ∈ box N, ‖coef θ N m‖ ^ 2 =
      (∑ k ∈ Finset.range (N + 1), ((N.choose k : ℝ) / 2 ^ N) ^ 2) ^ Fintype.card ι := by
  classical
  have h1 : ∀ m : ι → ℕ, ‖coef θ N m‖ ^ 2 = ∏ i, ((N.choose (m i) : ℝ) / 2 ^ N) ^ 2 := by
    intro m
    rw [coef, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_mul, norm_pow, norm_phase, one_pow, mul_one, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_ofNat]
  simp_rw [h1]
  rw [box, ← Finset.prod_univ_sum (fun _ => Finset.range (N + 1))
    (fun _ k => ((N.choose k : ℝ) / 2 ^ N) ^ 2), Finset.prod_const, Finset.card_univ]

lemma sum_sq_ge (N : ℕ) :
    1 / ((N : ℝ) + 1) ≤ ∑ k ∈ Finset.range (N + 1), ((N.choose k : ℝ) / 2 ^ N) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1))
    (fun k => (N.choose k : ℝ) / 2 ^ N) (fun _ => (1 : ℝ))
  have hsum : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) / 2 ^ N = 1 := by
    rw [← Finset.sum_div]
    have : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) = 2 ^ N := by exact_mod_cast Nat.sum_range_choose N
    rw [this, div_self (by positivity)]
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  push_cast at hcs
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Parallelogram law on the unit circle: |(1+z)/2|² = 1 - |z-1|²/4. -/
lemma half_sq (z : ℂ) (hz : ‖z‖ = 1) : ‖(1 + z) / 2‖ ^ 2 = 1 - ‖z - 1‖ ^ 2 / 4 := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hz
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
    nlinarith
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  norm_num
  nlinarith

lemma dist_phase (θ x : ℝ) :
    ‖cexp (-(θ : ℂ) * I) * cexp (-(x : ℂ) * I) - 1‖ = ‖cexp (-(x : ℂ) * I) - cexp ((θ : ℂ) * I)‖ := by
  have : cexp (-(θ : ℂ) * I) * cexp (-(x : ℂ) * I) - 1 =
      cexp (-(θ : ℂ) * I) * (cexp (-(x : ℂ) * I) - cexp ((θ : ℂ) * I)) := by
    rw [mul_sub, ← Complex.exp_add (-(θ : ℂ) * I) ((θ : ℂ) * I), show -(θ : ℂ) * I + θ * I = 0 by ring,
      Complex.exp_zero]
  rw [this, norm_mul, norm_phase, one_mul]

omit [DecidableEq ι] in
lemma norm_kern_sq (ω θ : ι → ℝ) (N : ℕ) (τ : ℝ) :
    ‖kern ω θ N τ‖ ^ 2 = ∏ i, (1 - ‖cexp (-(τ * ω i : ℝ) * I) - cexp ((θ i : ℂ) * I)‖ ^ 2 / 4) ^ N := by
  rw [kern, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm N 2, pow_mul, half_sq _ (by rw [norm_mul, norm_phase, norm_phase, one_mul]),
    dist_phase]

end Kernel

/-! ### 3. Kronecker density for independent speeds -/

/-- **Kronecker density.** If the speeds ω are independent over ℕ (distinct multi-indices give
distinct speeds Σ m_i ω_i), then for every target phase vector θ the clocks e^{-iτω_i} are all
within η of e^{iθ_i} on a set of times of measure ≥ c·T in [0,T], for all large T. -/
theorem kronecker {ι : Type*} [Fintype ι] (ω : ι → ℝ)
    (hω : ∀ m m' : ι → ℕ, ∑ i, (m i : ℝ) * ω i = ∑ i, (m' i : ℝ) * ω i → m = m')
    (θ : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤ volume
      {τ : ℝ | τ ∈ Set.Icc 0 T ∧ ∀ i, ‖cexp (-(τ * ω i : ℝ) * I) - cexp ((θ i : ℂ) * I)‖ < η} := by
  classical
  set η₁ := min η 1 with hη₁
  have hη₁0 : 0 < η₁ := lt_min hη one_pos
  have hη₁1 : η₁ ≤ 1 := min_le_right _ _
  set q : ℝ := 1 - η₁ ^ 2 / 4 with hq
  have hq0 : 0 < q := by nlinarith
  have hq1 : q < 1 := by nlinarith
  set n := Fintype.card ι
  -- choose the kernel's degree N so that (1-η²/4)^N (N+1)^n < 1/2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, q ^ N * ((N : ℝ) + 1) ^ n < 1 / 2 := by
    have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one n
      (by rw [abs_of_pos hq0]; exact hq1)).comp (tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < q / 2))).exists
    refine ⟨N, ?_⟩
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ] at hN
    nlinarith
  set M : ℝ := (∑ k ∈ Finset.range (N + 1), ((N.choose k : ℝ) / 2 ^ N) ^ 2) ^ n with hMdef
  have hM : 1 / ((N : ℝ) + 1) ^ n ≤ M := by
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by simpa [one_div] using sum_sq_ge N) n
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hqM : q ^ N < M / 2 := by
    have h1 : q ^ N < (1 / 2) / ((N : ℝ) + 1) ^ n := (lt_div_iff₀ (by positivity)).mpr hN
    calc q ^ N < (1 / 2) / ((N : ℝ) + 1) ^ n := h1
      _ = (1 / ((N : ℝ) + 1) ^ n) / 2 := by ring
      _ ≤ M / 2 := by linarith
  -- the good set (with η₁ ≤ η)
  set G : Set ℝ := {τ | ∀ i, ‖cexp (-(τ * ω i : ℝ) * I) - cexp ((θ i : ℂ) * I)‖ < η₁} with hGdef
  have hGo : IsOpen G := by
    have : G = ⋂ i, {τ : ℝ | ‖cexp (-(τ * ω i : ℝ) * I) - cexp ((θ i : ℂ) * I)‖ < η₁} := by
      ext; simp [G]
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hGm : MeasurableSet G := hGo.measurableSet
  -- the kernel's energy
  set g : ℝ → ℝ := fun τ => ‖kern ω θ N τ‖ ^ 2 with hgdef
  have hgc : Continuous g := by
    have : g = fun τ => ‖ES (box N) (speed ω) (coef θ N) τ‖ ^ 2 := by
      funext τ; simp only [hgdef, kern_eq]
    rw [this]; unfold ES; fun_prop
  have hg1 : ∀ τ, g τ ≤ G.indicator 1 τ + q ^ N := by
    intro τ
    simp only [hgdef]
    rw [norm_kern_sq]
    set a : ι → ℝ := fun i => 1 - ‖cexp (-(τ * ω i : ℝ) * I) - cexp ((θ i : ℂ) * I)‖ ^ 2 / 4 with hadef
    show ∏ i, a i ^ N ≤ _
    have ha : ∀ i, a i = ‖(1 + cexp (-(θ i : ℂ) * I) * cexp (-(τ * ω i : ℝ) * I)) / 2‖ ^ 2 := by
      intro i
      rw [hadef, half_sq _ (by rw [norm_mul, norm_phase, norm_phase, one_mul]), dist_phase]
    have ha0 : ∀ i, 0 ≤ a i := fun i => by rw [ha i]; positivity
    have ha1 : ∀ i, a i ≤ 1 := fun i => by
      rw [hadef]; linarith [sq_nonneg ‖cexp (-(τ * ω i : ℝ) * I) - cexp ((θ i : ℂ) * I)‖]
    by_cases hτ : τ ∈ G
    · rw [Set.indicator_of_mem hτ, Pi.one_apply]
      have : ∏ i, a i ^ N ≤ 1 := Finset.prod_le_one₀ (fun i _ => pow_nonneg (ha0 i) N)
        (fun i _ => pow_le_one₀ (ha0 i) (ha1 i))
      have : 0 ≤ q ^ N := by positivity
      linarith
    · rw [Set.indicator_of_notMem hτ, zero_add]
      simp only [hGdef, Set.mem_ofPred_eq, not_forall, not_lt] at hτ
      obtain ⟨j, hj⟩ := hτ
      have haj : a j ≤ q := by
        rw [hadef, hq]; have := pow_le_pow_left₀ hη₁0.le hj 2; linarith
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j, a i ^ N ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => pow_nonneg (ha0 i) N) (fun i _ => pow_le_one₀ (ha0 i) (ha1 i))
      calc a j ^ N * ∏ i ∈ Finset.univ.erase j, a i ^ N ≤ a j ^ N * 1 :=
            mul_le_mul_of_nonneg_left hrest (pow_nonneg (ha0 j) N)
        _ ≤ q ^ N := by rw [mul_one]; exact pow_le_pow_left₀ (ha0 j) haj N
  -- its mean value
  have hlim : Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, g t) atTop (𝓝 M) := by
    have h := mean_value_gen (box N) (speed ω) (fun m _ m' _ h => hω m m' h) (coef θ N)
    rw [coef_sq] at h
    simpa only [hgdef, kern_eq] using h
  have hev := hlim.eventually (lt_mem_nhds (by linarith : 3 * M / 4 < M))
  refine ⟨M / 4, by positivity, ?_⟩
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with T hT hT0
  have hint : ∫ t in (0 : ℝ)..T, g t ≤ volume.real (G ∩ Set.Icc 0 T) + q ^ N * T := by
    rw [intervalIntegral.integral_of_le hT0.le, ← integral_Icc_eq_integral_Ioc]
    have hI1 : Integrable (G.indicator (1 : ℝ → ℝ)) (volume.restrict (Set.Icc 0 T)) :=
      (integrable_const (1 : ℝ)).indicator hGm
    calc ∫ t in Set.Icc 0 T, g t ≤ ∫ t in Set.Icc 0 T, (G.indicator 1 t + q ^ N) :=
          integral_mono hgc.integrableOn_Icc (hI1.add (integrable_const _)) hg1
      _ = volume.real (G ∩ Set.Icc 0 T) + q ^ N * T := by
          rw [integral_add hI1 (integrable_const _), integral_indicator_one hGm,
            measureReal_restrict_apply hGm, integral_const, measureReal_restrict_apply_univ,
            Real.volume_real_Icc_of_le hT0.le, smul_eq_mul]
          ring
  have hfin : volume (G ∩ Set.Icc 0 T) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  have hreal : M / 4 * T ≤ volume.real (G ∩ Set.Icc 0 T) := by
    have h1 : 3 * M / 4 * T < ∫ t in (0 : ℝ)..T, g t := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hT0] at hT; exact hT
    have h2 : q ^ N * T ≤ M / 2 * T := mul_le_mul_of_nonneg_right hqM.le hT0.le
    linarith
  refine le_trans ?_ (measure_mono (s := G ∩ Set.Icc 0 T) ?_)
  · rw [ENNReal.ofReal_le_iff_le_toReal hfin]; exact hreal
  · rintro τ ⟨hG, hI⟩
    exact ⟨hI, fun i => lt_of_lt_of_le (hG i) (min_le_left _ _)⟩

/-! ### 4. Prime clocks -/

/-- **Independence of the prime speeds** (unique factorization): Σ m_p log p = Σ m'_p log p
forces m = m'. -/
theorem log_primes_indep (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m m' : P → ℕ)
    (h : ∑ i, (m i : ℝ) * Real.log (i : ℕ) = ∑ i, (m' i : ℝ) * Real.log (i : ℕ)) : m = m' := by
  classical
  have hne : ∀ (m : P → ℕ) (i : P), (i : ℕ) ^ m i ≠ 0 := fun m i => pow_ne_zero _ (hP i i.2).ne_zero
  have key : ∀ m : P → ℕ, ∑ i, (m i : ℝ) * Real.log (i : ℕ) = Real.log ((∏ i : P, (i : ℕ) ^ m i : ℕ) : ℝ) := by
    intro m
    push_cast
    rw [Real.log_prod (fun i _ => by exact_mod_cast hne m i)]
    simp [Real.log_pow]
  have hpos : ∀ m : P → ℕ, (0 : ℝ) < ((∏ i : P, (i : ℕ) ^ m i : ℕ) : ℝ) := fun m => by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hne m i)
  rw [key, key] at h
  have hX : (∏ i : P, (i : ℕ) ^ m i) = ∏ i : P, (i : ℕ) ^ m' i := by
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (hpos m)) (Set.mem_Ioi.mpr (hpos m')) h
  have fact : ∀ (m : P → ℕ) (j : P), (∏ i : P, (i : ℕ) ^ m i).factorization j = m j := by
    intro m j
    rw [Nat.factorization_prod (fun i _ => hne m i), Finsupp.finsetSum_apply]
    have hi : ∀ i : P, ((i : ℕ) ^ m i).factorization (j : ℕ) = if i = j then m j else 0 := by
      intro i
      rw [(hP i i.2).factorization_pow, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have h2 : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
        simp [hij, h2]
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_ite_eq' Finset.univ j (fun _ => m j)]
    simp
  funext j
  rw [← fact m j, ← fact m' j, hX]

/-- **Stretch goal: prime clocks reach any target phases with positive frequency.** -/
theorem prime_clocks_reach (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (θ : ℕ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ T in Filter.atTop,
      ENNReal.ofReal (c * T) ≤ MeasureTheory.volume
        {τ : ℝ | τ ∈ Set.Icc 0 T ∧ ∀ p ∈ P,
          ‖Complex.exp (-(τ * Real.log p : ℝ) * Complex.I) - Complex.exp (θ p * Complex.I)‖ < η} := by
  obtain ⟨c, hc, h⟩ := kronecker (ι := P) (fun i => Real.log (i : ℕ)) (log_primes_indep P hP)
    (fun i => θ i) hη
  refine ⟨c, hc, h.mono fun T hT => hT.trans (measure_mono ?_)⟩
  rintro τ ⟨h1, h2⟩
  exact ⟨h1, fun p hp => h2 ⟨p, hp⟩⟩

/-- **Prime clocks return near home with positive frequency.** -/
theorem prime_clocks_return (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ T in Filter.atTop,
      ENNReal.ofReal (c * T) ≤ MeasureTheory.volume
        {τ : ℝ | τ ∈ Set.Icc 0 T ∧ ∀ p ∈ P, ‖Complex.exp (-(τ * Real.log p : ℝ) * Complex.I) - 1‖ < η} := by
  obtain ⟨c, hc, h⟩ := prime_clocks_reach P hP (fun _ => 0) hη
  refine ⟨c, hc, h.mono fun T hT => hT.trans (measure_mono ?_)⟩
  rintro τ ⟨h1, h2⟩
  exact ⟨h1, fun p hp => by simpa using h2 p hp⟩

#print axioms prime_clocks_return
#print axioms prime_clocks_reach
#print axioms kronecker
#print axioms log_primes_indep
#print axioms mean_value_gen

end
end N.Kronecker
