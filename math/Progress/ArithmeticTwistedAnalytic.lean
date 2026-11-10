import FTN
import RHBridge

/-! The proved Mellin–Abel argument from RHBridge, generalized to each Dirichlet
character. This is a conditional analytic bridge, not an assumed cancellation
law. The final premise is the character reading of the actual FTN tick spins.
-/
open Complex ArithmeticFunction Filter Topology Asymptotics MeasureTheory Set

namespace Benchmarks.Twisted
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

noncomputable def coefficient (n : ℕ) : ℂ :=
  χ (n : ZMod q) * ((moebius n : ℤ) : ℂ)
noncomputable def summatory (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, coefficient χ k
noncomputable def continuation (s : ℂ) : ℂ := s * mellin (summatory χ) (-s)

lemma coefficient_norm_le_one (n : ℕ) : ‖coefficient χ n‖ ≤ 1 := by
  unfold coefficient
  rw [norm_mul]
  have hm : ‖((moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one (n := n)
  exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) hm

lemma coefficient_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (coefficient χ) s :=
  DirichletCharacter.LSeriesSummable_mul χ (LSeriesSummable_moebius_iff.mpr hs)

lemma summatory_locallyIntegrable : LocallyIntegrableOn (summatory χ) (Ioi 0) := by
  have := locallyIntegrableOn_mul_sum_Icc (c := fun k => coefficient χ k) (m := 1)
    (le_refl (0:ℝ)) (g := fun _ => (1:ℂ)) (locallyIntegrableOn_const _)
  have h2 := this.mono_set Ioi_subset_Ici_self
  simp only [one_mul] at h2
  exact h2

lemma summatory_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : (summatory χ) t = 0 := by
  have : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  simp [summatory, this]

lemma continuation_differentiableAt {σ : ℝ} (hσ : 0 ≤ σ)
    (hM : ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, coefficient χ k‖ ≤ C * (n : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) : DifferentiableAt ℂ (continuation χ) s := by
  obtain ⟨C, hC⟩ := hM
  have htop : (summatory χ) =O[atTop] (fun t : ℝ => t ^ (-(-σ))) := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
    calc ‖(summatory χ) t‖ ≤ C * (⌊t⌋₊ : ℝ) ^ σ := hC _
      _ ≤ |C| * (⌊t⌋₊ : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ |C| * t ^ σ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht) hσ) (abs_nonneg C)
  have hbot : (summatory χ) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    have hev : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝[>] 0] (summatory χ) := by
      have : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))
      filter_upwards [this] with t ht
      exact (summatory_eq_zero_of_lt_one χ ht).symm
    exact (isBigO_zero _ _).congr' hev EventuallyEq.rfl
  have hmel : DifferentiableAt ℂ (mellin (summatory χ)) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (summatory_locallyIntegrable χ) htop
      (by simp; linarith) hbot (by simp)
  have : DifferentiableAt ℂ (fun z => mellin (summatory χ) (-z)) s := hmel.comp s differentiableAt_id.neg
  exact differentiableAt_id.mul this

/-! ### Step 2: on `Re s > 1`, the continuation equals the Möbius L-series. -/

lemma LSeries_eq_continuation {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => coefficient χ n) s = (continuation χ) s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, coefficient χ k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_one, Real.norm_natCast, one_mul]
    calc ‖∑ k ∈ Finset.Icc 1 n, coefficient χ k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖coefficient χ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (1:ℝ) := by
          exact Finset.sum_le_sum fun k _ => coefficient_norm_le_one χ k
      _ = n := by simp
  rw [LSeries_eq_mul_integral _ zero_le_one hs (coefficient_summable χ hs) hO, continuation,
    mellin]
  congr 1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ici (1:ℝ)) measurableSet_Ioi
    (fun t (ht : 1 ≤ t) => (show (0:ℝ) < t by linarith)), integral_Ici_eq_integral_Ioi]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    ring
  · intro t ht
    have : t < 1 := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ici, not_le] at ht
      exact ht.2
    simp [summatory_eq_zero_of_lt_one χ this]


lemma LFunction_mul_continuation_eq_one [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s * continuation χ s = 1 := by
  rw [← LSeries_eq_continuation χ hs, DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs

theorem LFunction_ne_zero_of_bound [NeZero q] {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hM : ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, coefficient χ k‖ ≤ C * (n : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) (hs1 : s ≠ 1) : χ.LFunction s ≠ 0 := by
  set U := {s : ℂ | σ < s.re} \ {1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hdiff : DifferentiableOn ℂ (fun z => χ.LFunction z * continuation χ z) U := by
    intro z hz
    exact ((χ.differentiableAt_LFunction z (.inl hz.2)).mul
      (continuation_differentiableAt χ hσ0 hM hz.1)).differentiableWithinAt
  have hana : AnalyticOnNhd ℂ (fun z => χ.LFunction z * continuation χ z) U := hdiff.analyticOnNhd hUo
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hev : (fun z => χ.LFunction z * continuation χ z) =ᶠ[𝓝 (2 : ℂ)] fun _ => (1 : ℂ) := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with z hz
    exact LFunction_mul_continuation_eq_one χ hz
  have heq := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (LowerLeg.isPreconnected_halfPlane_diff_one hσ1) h2U hev (show s ∈ U from ⟨hs, hs1⟩)
  intro hz
  simp [hz] at heq

/-- The literal FTN character reading equals the coefficients used by the analytic bridge. -/
theorem coefficient_sum_eq_tickSpin (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, coefficient χ k) =
      ∑ k ∈ Finset.Icc 1 n, ((N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q) := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [N.tickSpin_eq_spin, N.spin_eq_moebius k (Finset.mem_Icc.mp hk).1]
  exact mul_comm _ _

/-- Character-by-character FTN cancellation excludes right-half-strip zeros.
The constant may depend on χ and ε; no uniformity in the modulus is assumed. -/
theorem no_zero_right_of_tickSpin_bound [NeZero q]
    (hM : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, ((N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)‖
        ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε))
    {s : ℂ} (hs : 1 / 2 < s.re) (hs_upper : s.re < 1) : χ.LFunction s ≠ 0 := by
  let ε : ℝ := (s.re - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, hC⟩ := hM ε hε
  have hc : ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, coefficient χ k‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε) := by
    refine ⟨C, fun n => ?_⟩
    rw [coefficient_sum_eq_tickSpin]
    exact hC n
  exact LFunction_ne_zero_of_bound χ (σ := 1 / 2 + ε) (by linarith)
    (by dsimp [ε]; linarith) hc (by dsimp [ε]; linarith)
    (by intro h; simp [h] at hs_upper)

end Benchmarks.Twisted

#print axioms Benchmarks.Twisted.LFunction_ne_zero_of_bound
#print axioms Benchmarks.Twisted.no_zero_right_of_tickSpin_bound
