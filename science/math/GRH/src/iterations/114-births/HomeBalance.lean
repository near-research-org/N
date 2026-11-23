import PrimeNumberTheoremAnd.Wiener

/-! **114: the Big Bang is balanced by home and mirror.**

At home (turning time t = 0) every birth is aligned, cos(t log n) = 1, and the births' swing at reach N
is Σ_{n<N} Λ(n)/√n. The fibres' pole term at the same reach is 2√N. The prime number theorem
(`WeakPNT`, PrimeNumberTheoremAnd) gives exactly the balance:

  (Σ_{n<N} Λ(n)/√n) / √N → 2.

Proof: summation by parts with A(N) = Σ_{n<N} Λ(n) ~ N, and 2√N − 2 ≤ Σ_{n<N} 1/√n ≤ 2√N. -/

open Filter Topology ArithmeticFunction Finset Asymptotics

noncomputable section

namespace N.HomeBalance

/-- f n = 1/√n (with f 0 = 0). -/
def f (n : ℕ) : ℝ := (Real.sqrt n)⁻¹

/-- A N = Σ_{n<N} Λ(n). -/
def A (N : ℕ) : ℝ := ∑ n ∈ range N, Λ n

lemma f_zero : f 0 = 0 := by simp [f]
lemma f_one : f 1 = 1 := by simp [f]

lemma by_parts (N : ℕ) :
    ∑ n ∈ range N, Λ n * f n = A N * f N + ∑ n ∈ range N, A (n + 1) * (f n - f (n + 1)) := by
  induction N with
  | zero => simp [A]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [A, Finset.sum_range_succ]
    ring

lemma telescope (N : ℕ) :
    ∑ n ∈ range N, ((n : ℝ) + 1) * (f n - f (n + 1)) = ∑ n ∈ range N, f n - N * f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast; ring

lemma f_upper (m : ℕ) : f (m + 1) ≤ 2 * (Real.sqrt (m + 1) - Real.sqrt m) := by
  have ha : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have ha2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = m + 1 := Real.sq_sqrt (by positivity)
  have hb2 : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt (by positivity)
  unfold f; push_cast
  rw [← one_div, div_le_iff₀ ha]
  nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1) - Real.sqrt m)]

lemma f_lower (m : ℕ) : 2 * (Real.sqrt (m + 2) - Real.sqrt (m + 1)) ≤ f (m + 1) := by
  have ha : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have ha2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = m + 1 := Real.sq_sqrt (by positivity)
  have hc2 : Real.sqrt ((m : ℝ) + 2) ^ 2 = m + 2 := Real.sq_sqrt (by positivity)
  unfold f; push_cast
  rw [← one_div, le_div_iff₀ ha]
  nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 2) - Real.sqrt ((m : ℝ) + 1))]

/-- Σ_{n<N} 1/√n lies between 2√N − 2 and 2√N. -/
lemma sumf_bounds (M : ℕ) :
    2 * Real.sqrt ((M : ℝ) + 1) - 2 ≤ ∑ n ∈ range (M + 1), f n ∧
      ∑ n ∈ range (M + 1), f n ≤ 2 * Real.sqrt M := by
  induction M with
  | zero => simp [f_zero]
  | succ M ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ]
    have hu := f_upper M
    have hl := f_lower M
    push_cast
    constructor
    · have : ((M : ℝ) + 1 + 1) = (M : ℝ) + 2 := by ring
      rw [this]; linarith
    · linarith

lemma f_anti (n : ℕ) : f (n + 2) ≤ f (n + 1) := by
  unfold f
  apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
  exact Real.sqrt_le_sqrt (by push_cast; linarith)

/-- Weight g: the size of A's increments against f. -/
def g (n : ℕ) : ℝ := if n = 0 then 1 else ((n : ℝ) + 1) * (f n - f (n + 1))

lemma g_nonneg (n : ℕ) : 0 ≤ g n := by
  unfold g
  split_ifs with h
  · norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have := f_anti k
    have : (0 : ℝ) ≤ ((k.succ : ℕ) : ℝ) + 1 := by positivity
    apply mul_nonneg this; simp only [Nat.succ_eq_add_one] at *; linarith

lemma sum_g (M : ℕ) : ∑ n ∈ range (M + 1), g n = ∑ n ∈ range (M + 1), ((n : ℝ) + 1) * (f n - f (n + 1)) + 2 := by
  induction M with
  | zero => simp [g, f_zero, f_one]; norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ g, ih,
      Finset.sum_range_succ (fun n : ℕ => ((n : ℝ) + 1) * (f n - f (n + 1))) (M + 1)]
    have hg : g (M + 1) = (((M + 1 : ℕ) : ℝ) + 1) * (f (M + 1) - f (M + 1 + 1)) := by simp [g]
    rw [hg]; ring

theorem home_balance :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, Λ n / Real.sqrt n) / Real.sqrt N) atTop (𝓝 2) := by
  -- the prime number theorem: A N / N → 1
  have hA : Tendsto (fun N : ℕ => A N / N) atTop (𝓝 1) := by
    have := WeakPNT
    simpa [A, cumsum] using this
  have hA1 : Tendsto (fun n : ℕ => A (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have := hA.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  set e : ℕ → ℝ := fun m => A m - m
  -- Σ f / √N → 2
  have hS : Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / Real.sqrt N) atTop (𝓝 2) := by
    have hsq : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => 2 / Real.sqrt N) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsq
    have hlow : Tendsto (fun N : ℕ => 2 - 2 / Real.sqrt N) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
      have hpos : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have := (sumf_bounds M).1
      rw [le_div_iff₀ hpos]
      push_cast at this hpos ⊢
      field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
      have hpos : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h2 := (sumf_bounds M).2
      have hmono : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      rw [div_le_iff₀ hpos]
      push_cast at h2 hmono ⊢
      linarith
  -- the error E N = Σ e(n+1)(f n − f(n+1)) is o(√N)
  set E : ℕ → ℝ := fun N => ∑ n ∈ range N, e (n + 1) * (f n - f (n + 1))
  have hE : Tendsto (fun N : ℕ => E N / Real.sqrt N) atTop (𝓝 0) := by
    have hto : (fun n => e (n + 1) * (f n - f (n + 1))) =o[atTop] g := by
      rw [isLittleO_iff]
      intro c hc
      have hz : Tendsto (fun n : ℕ => e (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have : (fun n : ℕ => e (n + 1) / ((n : ℝ) + 1)) = fun n => A (n + 1) / ((n : ℝ) + 1) - 1 := by
          funext n; simp only [e]; push_cast; field_simp
        rw [this]; simpa using hA1.sub_const 1
      filter_upwards [(Metric.tendsto_nhds.mp hz) c hc, eventually_ge_atTop 1] with n hn hn1
      rw [Real.dist_eq, sub_zero] at hn
      have hg : g n = ((n : ℝ) + 1) * (f n - f (n + 1)) := by
        simp [g, Nat.one_le_iff_ne_zero.mp hn1]
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (g_nonneg n)]
      have : e (n + 1) * (f n - f (n + 1)) = (e (n + 1) / ((n : ℝ) + 1)) * g n := by
        rw [hg]; field_simp
      rw [this, abs_mul, abs_of_nonneg (g_nonneg n)]
      exact mul_le_mul_of_nonneg_right hn.le (g_nonneg n)
    have hgsum_eq : ∀ M : ℕ, ∑ n ∈ range (M + 1), g n =
        ∑ n ∈ range (M + 1), f n - ((M + 1 : ℕ) : ℝ) * f (M + 1) + 2 := by
      intro M; rw [sum_g, telescope]
    have hNf : ∀ M : ℕ, ((M + 1 : ℕ) : ℝ) * f (M + 1) = Real.sqrt ((M + 1 : ℕ) : ℝ) := by
      intro M
      have hp : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      unfold f
      rw [mul_inv_eq_iff_eq_mul₀ hp.ne']
      exact (Real.mul_self_sqrt (by positivity)).symm
    have hgtop : Tendsto (fun N => ∑ n ∈ range N, g n) atTop atTop := by
      have hsq : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      refine tendsto_atTop_mono' atTop ?_ hsq
      filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [hgsum_eq, hNf]
      have := (sumf_bounds M).1
      push_cast at this ⊢
      linarith
    have hO : (fun N => ∑ n ∈ range N, g n) =O[atTop] fun N : ℕ => Real.sqrt N := by
      refine IsBigO.of_bound 3 ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun n _ => g_nonneg n),
        abs_of_nonneg (Real.sqrt_nonneg _), hgsum_eq, hNf]
      have h2 := (sumf_bounds M).2
      have hmono : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have h1 : 1 ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by push_cast; linarith)
      push_cast at h2 hmono h1 ⊢
      linarith
    have := (hto.sum_range g_nonneg hgtop).trans_isBigO hO
    exact this.tendsto_div_nhds_zero
  -- assemble
  have hmain : Tendsto (fun N : ℕ => A N / N + ((∑ n ∈ range N, f n) / Real.sqrt N - 1) +
      E N / Real.sqrt N) atTop (𝓝 (1 + (2 - 1) + 0)) :=
    (hA.add (hS.sub_const 1)).add hE
  norm_num at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hp : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit : ∑ n ∈ range N, Λ n / Real.sqrt n =
      A N * f N + (∑ n ∈ range N, ((n : ℝ) + 1) * (f n - f (n + 1))) + E N := by
    have : ∀ n, Λ n / Real.sqrt n = Λ n * f n := fun n => by simp [f, div_eq_mul_inv]
    simp_rw [this]
    rw [by_parts]
    simp only [E, e]
    rw [add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    push_cast; ring
  rw [hsplit, telescope]
  have hfN : f N = (Real.sqrt N)⁻¹ := rfl
  rw [hfN]
  field_simp
  linear_combination (A N - N) * hsq

#print axioms home_balance

end N.HomeBalance
