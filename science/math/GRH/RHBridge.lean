import FTN
import GRHTranspiled

/-! Checked analytic bridge, extracted unchanged from 093/RH before its open target. -/

open Complex ArithmeticFunction Filter Topology Asymptotics MeasureTheory Set

namespace LowerLeg

/-- The Mertens function as a step function of a real variable. -/
noncomputable def Mf (t : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((moebius k : ℤ) : ℂ)

/-- The candidate continuation of `∑ μ(n) n^{-s}`. -/
noncomputable def Fm (s : ℂ) : ℂ := s * mellin Mf (-s)

/-! ### Step 0: the premise at `q = 1` is the plain Mertens bound. -/

lemma dirichletChar_one_apply (χ : DirichletCharacter ℂ 1) (a : ZMod 1) : χ a = 1 := by
  rw [Subsingleton.elim a 1]
  exact map_one χ

lemma mertens_of_premise
    (hP : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
        ‖∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q)‖
          ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε'))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ ((1:ℝ)/2 + ε) := by
  obtain ⟨C, hC⟩ := hP 1 1 ε hε
  refine ⟨C, fun n => ?_⟩
  have := hC ε le_rfl n
  simpa [dirichletChar_one_apply] using this

/-! ### Step 1: holomorphy of the Mellin–Abel continuation. -/

lemma Mf_locallyIntegrable : LocallyIntegrableOn Mf (Ioi 0) := by
  have := locallyIntegrableOn_mul_sum_Icc (c := fun k => ((moebius k : ℤ) : ℂ)) (m := 1)
    (le_refl (0:ℝ)) (g := fun _ => (1:ℂ)) (locallyIntegrableOn_const _)
  have h2 := this.mono_set Ioi_subset_Ici_self
  simp only [one_mul] at h2
  exact h2

lemma Mf_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : Mf t = 0 := by
  have : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  simp [Mf, this]

lemma Fm_differentiableAt {σ : ℝ} (hσ : 0 ≤ σ)
    (hM : ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) : DifferentiableAt ℂ Fm s := by
  obtain ⟨C, hC⟩ := hM
  have htop : Mf =O[atTop] (fun t : ℝ => t ^ (-(-σ))) := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
    calc ‖Mf t‖ ≤ C * (⌊t⌋₊ : ℝ) ^ σ := hC _
      _ ≤ |C| * (⌊t⌋₊ : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ |C| * t ^ σ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht) hσ) (abs_nonneg C)
  have hbot : Mf =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    have hev : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝[>] 0] Mf := by
      have : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))
      filter_upwards [this] with t ht
      exact (Mf_eq_zero_of_lt_one ht).symm
    exact (isBigO_zero _ _).congr' hev EventuallyEq.rfl
  have hmel : DifferentiableAt ℂ (mellin Mf) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow Mf_locallyIntegrable htop
      (by simp; linarith) hbot (by simp)
  have : DifferentiableAt ℂ (fun z => mellin Mf (-z)) s := hmel.comp s differentiableAt_id.neg
  exact differentiableAt_id.mul this

/-! ### Step 2: on `Re s > 1`, the continuation equals the Möbius L-series. -/

lemma LSeries_moebius_eq_Fm {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((moebius n : ℤ) : ℂ)) s = Fm s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_one, Real.norm_natCast, one_mul]
    calc ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖((moebius k : ℤ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (1:ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Complex.norm_intCast]
          exact_mod_cast abs_moebius_le_one
      _ = n := by simp
  rw [LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_moebius_iff.mpr hs) hO, Fm,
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
    simp [Mf_eq_zero_of_lt_one this]


lemma zeta_mul_Fm_eq_one {s : ℂ} (hs : 1 < s.re) : riemannZeta s * Fm s = 1 := by
  rw [← LSeries_moebius_eq_Fm hs, ← LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_zeta_mul_Lseries_moebius hs

/-! ### Step 3: connectedness of `{Re s > σ} \ {1}` and the identity theorem. -/

lemma isPreconnected_halfPlane_diff_one {σ : ℝ} (hσ : σ < 1) :
    IsPreconnected ({s : ℂ | σ < s.re} \ {1}) := by
  set P1 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | 0 < s.im}
  set Q1 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | s.re < 1}
  set Q2 : Set ℂ := {s : ℂ | 1 < s.re}
  set P2 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | s.im < 0}
  have cP1 : IsPreconnected P1 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have cQ1 : IsPreconnected Q1 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have cQ2 : IsPreconnected Q2 := (convex_halfSpace_re_gt 1).isPreconnected
  have cP2 : IsPreconnected P2 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h1 : IsPreconnected (P1 ∪ Q1) := by
    refine IsPreconnected.union (⟨(σ + 1) / 2, 1⟩ : ℂ) ⟨?_, ?_⟩ ⟨?_, ?_⟩ cP1 cQ1
    · show σ < (σ + 1) / 2; linarith
    · show (0:ℝ) < 1; norm_num
    · show σ < (σ + 1) / 2; linarith
    · show (σ + 1) / 2 < 1; linarith
  have h2 : IsPreconnected (P1 ∪ Q1 ∪ Q2) := by
    refine IsPreconnected.union (⟨2, 1⟩ : ℂ) (Or.inl ⟨?_, ?_⟩) ?_ h1 cQ2
    · show σ < 2; linarith
    · show (0:ℝ) < 1; norm_num
    · show (1:ℝ) < 2; norm_num
  have h3 : IsPreconnected (P1 ∪ Q1 ∪ Q2 ∪ P2) := by
    refine IsPreconnected.union (⟨2, -1⟩ : ℂ) (Or.inr ?_) ⟨?_, ?_⟩ h2 cP2
    · show (1:ℝ) < 2; norm_num
    · show σ < 2; linarith
    · show (-1:ℝ) < 0; norm_num
  convert h3 using 1
  ext z
  show (σ < z.re ∧ z ≠ 1) ↔ ((((σ < z.re ∧ 0 < z.im) ∨ (σ < z.re ∧ z.re < 1)) ∨ 1 < z.re) ∨
    (σ < z.re ∧ z.im < 0))
  constructor
  · rintro ⟨hre, hne⟩
    rcases lt_trichotomy z.im 0 with him | him | him
    · right; exact ⟨hre, him⟩
    · rcases lt_trichotomy z.re 1 with hr | hr | hr
      · left; left; right; exact ⟨hre, hr⟩
      · exact absurd (Complex.ext (by simpa using hr) (by simpa using him)) hne
      · left; right; exact hr
    · left; left; left; exact ⟨hre, him⟩
  · rintro (((⟨hre, him⟩ | ⟨hre, hr⟩) | hr) | ⟨hre, him⟩)
    · exact ⟨hre, fun h => by simp [h] at him⟩
    · exact ⟨hre, fun h => by simp [h] at hr⟩
    · exact ⟨by linarith, fun h => by simp [h] at hr⟩
    · exact ⟨hre, fun h => by simp [h] at him⟩

/-- Steps 1–3: a Mertens bound `O(x^σ)` with `0 ≤ σ < 1` forbids zeros of `ζ` in `Re s > σ`. -/
theorem zeta_ne_zero_of_mertens {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hM : ∃ C : ℝ, ∀ n : ℕ, ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  set U := {s : ℂ | σ < s.re} \ {1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hdiff : DifferentiableOn ℂ (fun z => riemannZeta z * Fm z) U := by
    intro z hz
    exact ((differentiableAt_riemannZeta hz.2).mul
      (Fm_differentiableAt hσ0 hM hz.1)).differentiableWithinAt
  have hana : AnalyticOnNhd ℂ (fun z => riemannZeta z * Fm z) U := hdiff.analyticOnNhd hUo
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hev : (fun z => riemannZeta z * Fm z) =ᶠ[𝓝 (2 : ℂ)] fun _ => (1 : ℂ) := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with z hz
    exact zeta_mul_Fm_eq_one hz
  have heq := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (isPreconnected_halfPlane_diff_one hσ1) h2U hev (show s ∈ U from ⟨hs, hs1⟩)
  intro hz
  simp [hz] at heq

/-! ### Step 4: all `ε > 0` ⇒ no zeros in `Re s > 1/2`. -/

theorem zeta_ne_zero_of_half_lt
    (hM : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ ((1:ℝ)/2 + ε))
    {s : ℂ} (hs : 1/2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  push_neg at h1
  set ε := (s.re - 1/2) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  exact zeta_ne_zero_of_mertens (σ := 1/2 + ε) (by linarith) (by rw [hε]; linarith)
    (hM ε hεpos) (by rw [hε]; linarith) hs1

/-! ### Step 5: reflection through the functional equation. -/

theorem riemannHypothesis_of_no_zeros_right
    (h : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hz htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hn : ∃ n : ℕ, s = -n
    · obtain ⟨n, rfl⟩ := hn
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp [riemannZeta_zero] at hz
      set s' : ℂ := (n : ℂ) + 1 with hs'
      have hs'nat : ∀ m : ℕ, s' ≠ -m := by
        intro m hm
        have := congrArg Complex.re hm
        simp [hs'] at this
        linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have hs'1 : s' ≠ 1 := by
        intro h1
        have := congrArg Complex.re h1
        simp [hs'] at this
        omega
      have hfe := riemannZeta_one_sub hs'nat hs'1
      have h1s : 1 - s' = -(n : ℂ) := by rw [hs']; ring
      rw [h1s, hz] at hfe
      have hzeta : riemannZeta s' ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp [hs'])
      have hgam : Gamma s' ≠ 0 := Gamma_ne_zero hs'nat
      have hpow : (2 * (Real.pi : ℂ)) ^ (-s') ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]
        exact fun h => by
          have := h.1
          simp [Real.pi_ne_zero] at this
      have hcos : Complex.cos (Real.pi * s' / 2) = 0 := by
        have := hfe.symm
        simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at this
        rcases this with ((h | h) | h) | h
        · exact absurd h hpow
        · exact absurd h hgam
        · exact h
        · exact absurd h hzeta
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
      have hk' : ((n : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rw [hs'] at hk
        have : (Real.pi : ℂ) * ((n : ℂ) + 1) = Real.pi * (2 * k + 1) := by
          linear_combination 2 * hk
        have := mul_left_cancel₀ hpi this
        push_cast
        linear_combination this
      have hnk : (n : ℤ) = 2 * k := Int.cast_injective hk'
      apply htriv
      obtain ⟨j, hj⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      refine ⟨j, ?_⟩
      have : (n : ℂ) = 2 * ((j : ℂ) + 1) := by
        have : (n : ℤ) = 2 * ((j : ℤ) + 1) := by rw [hnk, hj]
        exact_mod_cast this
      rw [this]; ring
    · push_neg at hn
      have hfe := riemannZeta_one_sub hn hs1
      rw [hz, mul_zero] at hfe
      refine h (1 - s) (by simp; linarith) ?_ hfe
      intro h0
      apply hn 0
      have : s = 0 := by linear_combination -h0
      simp [this]
  · exact h s hgt hs1 hz

/-! ### Step 6: assembly. -/

theorem lower_leg :
    (∀ (q : ℕ) (χ : DirichletCharacter ℂ q), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
        ‖∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q)‖
          ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε')) →
    RiemannHypothesis := by
  intro hP
  exact riemannHypothesis_of_no_zeros_right fun s hs hs1 =>
    zeta_ne_zero_of_half_lt (mertens_of_premise hP) hs hs1

/-- **The lower leg for RH alone:** only the plain clock (q = 1, the trivial character). -/
theorem lower_leg_plain :
    (∀ (χ : DirichletCharacter ℂ 1), ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
        ‖∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod 1)‖
          ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε')) →
    RiemannHypothesis := by
  intro hP
  refine riemannHypothesis_of_no_zeros_right fun s hs hs1 =>
    zeta_ne_zero_of_half_lt (fun ε hε => ?_) hs hs1
  obtain ⟨C, hC⟩ := hP 1 ε hε
  exact ⟨C, fun n => by simpa [dirichletChar_one_apply] using hC ε le_rfl n⟩

/-! ### Step 7: Transpiled Priorless Binary N3D Math Reduction Connections -/

/-- Connection to transpiled binary N3D spin-walk elementary step identity (`GRH.ftn_run_1`). -/
theorem grh_transpiled_step_identity :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1] :=
  GRH.ftn_run_1

/-- Connection to transpiled binary N3D spin-walk null-displacement cancellation (`GRH.ftn_run_2`). -/
theorem grh_transpiled_step_cancellation :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1, FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax1 1 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 1 1, FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax2 1 1] :=
  GRH.ftn_run_2

/-- Connection to transpiled binary N3D spin-walk window conservation under balanced sub-steps (`GRH.ftn_run_8`). -/
theorem grh_transpiled_window_conservation (s_2 s_3 s_1 : FTN.ForwardAmount)
    (h : FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 s_2.val 1] =
         FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 s_3.val 1]) :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 s_1.val 1,
                     FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 s_2.val 1,
                     FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax2 s_3.val 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 s_1.val] :=
  GRH.ftn_run_8 s_2 s_3 s_1 h

#print axioms lower_leg
#print axioms lower_leg_plain
#print axioms grh_transpiled_step_identity
#print axioms grh_transpiled_step_cancellation
#print axioms grh_transpiled_window_conservation

end LowerLeg
