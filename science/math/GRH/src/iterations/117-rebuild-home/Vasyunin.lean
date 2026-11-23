import PartE

/-! **117, Vasyunin milestone 2 complete: the energy of a pair of ticks, in gear fractions.**

For coprime a, b ≥ 1:
  ∫₀^∞ {1/(ax)}{1/(bx)} dx = (1/2a)log(2πa) + (1/2b)log(2πb) − γ/(ab)
     + (1/ab)·[Σ_{r<b} {(r+1)a/b} ψ((r+1)/b) + Σ_{r<a} {(r+1)b/a} ψ((r+1)/a)]
with ψ given by Euler's series (`psi`). -/

namespace N.Vasyunin

open MeasureTheory Filter Topology Real Finset

noncomputable section

lemma F_nonneg (a b : ℕ) (t : ℝ) : 0 ≤ F a b t := by unfold F; positivity

lemma F_meas (a b : ℕ) : Measurable (F a b) := by
  unfold F
  exact ((measurable_fract.comp (measurable_id.div_const _)).mul
    (measurable_fract.comp (measurable_id.div_const _))).div (measurable_id.pow_const 2)

lemma integrableOn_F {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : IntegrableOn (F a b) (Set.Ioi 0) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' (F_meas a b).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (F_nonneg a b t)]
    unfold F
    have h1 : Int.fract (t / a) ≤ t / a := by
      rw [Int.fract, sub_le_self_iff]; exact_mod_cast Int.floor_nonneg.mpr (div_nonneg ht.1.le ha0.le)
    have h2 : Int.fract (t / b) ≤ t / b := by
      rw [Int.fract, sub_le_self_iff]; exact_mod_cast Int.floor_nonneg.mpr (div_nonneg ht.1.le hb0.le)
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    rw [div_le_one (by have := ht.1; positivity)]
    calc Int.fract (t / a) * Int.fract (t / b) ≤ (t / a) * (t / b) :=
          mul_le_mul h1 h2 (Int.fract_nonneg _) (by have := ht.1; positivity)
      _ ≤ t * t := by
          apply mul_le_mul (div_le_self ht.1.le ha1) (div_le_self ht.1.le hb1) (by have := ht.1; positivity) ht.1.le
      _ = t ^ 2 := by ring
  · refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).mono'
      (F_meas a b).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (F_nonneg a b t), Real.rpow_neg ht0.le, Real.rpow_two]
    unfold F
    rw [← one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := Int.fract_lt_one (t / a); have := Int.fract_lt_one (t / b)
    have := Int.fract_nonneg (t / a); have := Int.fract_nonneg (t / b)
    nlinarith

/-- The pair of ticks, after x = 1/t. -/
lemma pair_subst {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ x in Set.Ioi (0 : ℝ), Int.fract (1 / ((a : ℝ) * x)) * Int.fract (1 / ((b : ℝ) * x)) =
      ∫ t in Set.Ioi (0 : ℝ), F a b t := by
  rw [← integral_comp_rpow_Ioi (fun y : ℝ => Int.fract (1 / ((a : ℝ) * y)) * Int.fract (1 / ((b : ℝ) * y)))
    (show (-1 : ℝ) ≠ 0 by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul,
    show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx0.le, Real.rpow_two]
  have e1 : 1 / ((a : ℝ) * x⁻¹) = x / a := by field_simp
  have e2 : 1 / ((b : ℝ) * x⁻¹) = x / b := by field_simp
  rw [e1, e2]; unfold F; field_simp

lemma tendsto_mul_nat {a : ℕ} (ha : 1 ≤ a) : Tendsto (fun N : ℕ => N * a) atTop atTop :=
  tendsto_atTop_atTop.mpr fun c => ⟨c, fun N hN => le_trans hN (Nat.le_mul_of_pos_right N ha)⟩

lemma log_factorial_eq {M : ℕ} (hM : 1 ≤ M) :
    Real.log (M.factorial) = Real.log (Stirling.stirlingSeq M) + Real.log 2 / 2 + Real.log M / 2 +
      M * (Real.log M - 1) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hdef : (M.factorial : ℝ) = Stirling.stirlingSeq M * (√(2 * M) * (M / Real.exp 1) ^ M) := by
    unfold Stirling.stirlingSeq; rw [div_mul_cancel₀]; positivity
  rw [hdef, Real.log_mul (by unfold Stirling.stirlingSeq; positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by norm_num) hM0.ne', Real.log_pow, Real.log_div hM0.ne' (by positivity), Real.log_exp]
  ring

/-- **Vasyunin's formula, digamma form.** -/
theorem pair_ticks {a b : ℕ} (hab : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ x in Set.Ioi (0 : ℝ), Int.fract (1 / ((a : ℝ) * x)) * Int.fract (1 / ((b : ℝ) * x)) =
      Real.log (2 * π * a) / (2 * a) + Real.log (2 * π * b) / (2 * b) - eulerMascheroniConstant / (a * b) +
        (1 / (a * b)) * (∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b) * psi (((r : ℝ) + 1) / b) +
          ∑ r ∈ range a, Int.fract (((r : ℝ) + 1) * b / a) * psi (((r : ℝ) + 1) / a)) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  rw [pair_subst ha hb]
  set I := ∫ t in Set.Ioi (0 : ℝ), F a b t
  set cb := ∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b)
  set ca := ∑ r ∈ range a, Int.fract (((r : ℝ) + 1) * b / a)
  set Pb := fun N : ℕ => ∑ j ∈ Icc 1 (N * b), Int.fract ((j : ℝ) * a / b) / j
  set Qa := fun N : ℕ => ∑ k ∈ Icc 1 (N * a), Int.fract ((k : ℝ) * b / a) / k
  set κ := 1 / (2 * a) + 1 / (2 * b) - cb / (a * b) - ca / (a * b) - 1 / (a * b)
  set A := fun N : ℕ => Real.log (Stirling.stirlingSeq (N * a)) / a + Real.log (Stirling.stirlingSeq (N * b)) / b +
    Real.log (2 * a) / (2 * a) + Real.log (2 * b) / (2 * b) - (1 / a) * (Pb N - cb / b * Real.log N) -
    (1 / b) * (Qa N - ca / a * Real.log N) - ((harmonic N : ℝ) - Real.log N) / (a * b)
  set L := Real.log (√π) / a + Real.log (√π) / b + Real.log (2 * a) / (2 * a) + Real.log (2 * b) / (2 * b) -
    (1 / a) * (-(1 / b) * ∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b) * psi (((r : ℝ) + 1) / b)) -
    (1 / b) * (-(1 / a) * ∑ r ∈ range a, Int.fract (((r : ℝ) + 1) * b / a) * psi (((r : ℝ) + 1) / a)) -
    eulerMascheroniConstant / (a * b)
  -- A_N → L
  have hσ : ∀ {c : ℕ}, 1 ≤ c → Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq (N * c))) atTop
      (𝓝 (Real.log (√π))) := fun hc =>
    ((Real.continuousAt_log (by positivity)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi).comp
      (tendsto_mul_nat hc)
  have hA : Tendsto A atTop (𝓝 L) := by
    have t1 := (hσ ha).div_const (a : ℝ)
    have t2 := (hσ hb).div_const (b : ℝ)
    have t3 := (P_asymp (a := a) (b := b) hb).const_mul (1 / (a : ℝ))
    have t4 := (P_asymp (a := b) (b := a) ha).const_mul (1 / (b : ℝ))
    have t5 := Real.tendsto_harmonic_sub_log.div_const ((a : ℝ) * b)
    have h := (((((t1.add t2).add (tendsto_const_nhds (x := Real.log (2 * a) / (2 * a)))).add
      (tendsto_const_nhds (x := Real.log (2 * b) / (2 * b)))).sub t3).sub t4).sub t5
    exact h
  -- J_N → I
  have hJ : Tendsto (fun N : ℕ => ∫ t in Set.Ioc 0 ((N : ℝ) * a * b), F a b t) atTop (𝓝 I) := by
    have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop)
      (b := fun N : ℕ => (N : ℝ) * a * b) 0 (integrableOn_F ha hb)
      (by
        have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (show (0 : ℝ) < a * b by positivity)
        simpa [mul_assoc] using this)
    refine h.congr' ?_
    filter_upwards with N
    rw [intervalIntegral.integral_of_le (by positivity)]
  -- J_N = A_N + κ log N
  have hJA : ∀ N : ℕ, 1 ≤ N → ∫ t in Set.Ioc 0 ((N : ℝ) * a * b), F a b t = A N + κ * Real.log N := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [pair_budget_sums ha hb hN]
    have hS := lattice_sum (N := N) hab ha hb
    have hk : ∑ k ∈ Icc 1 (N * a), (Real.log ((N : ℝ) * a * b) - Real.log ((k : ℝ) * b)) =
        (N * a : ℕ) * Real.log ((N : ℝ) * a * b) - (Real.log ((N * a).factorial) + (N * a : ℕ) * Real.log b) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        sum_congr rfl fun k hk => Real.log_mul (by
          have : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
          positivity) hb0.ne', sum_add_distrib, sum_log_Icc, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
    have hj : ∑ j ∈ Icc 1 (N * b), (Real.log ((N : ℝ) * a * b) - Real.log ((j : ℝ) * a)) =
        (N * b : ℕ) * Real.log ((N : ℝ) * a * b) - (Real.log ((N * b).factorial) + (N * b : ℕ) * Real.log a) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        sum_congr rfl fun j hj => Real.log_mul (by
          have : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
          positivity) ha0.ne', sum_add_distrib, sum_log_Icc, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
    have hX : ∑ j ∈ Icc 1 (N * b), ∑ k ∈ Icc 1 (N * a),
        (1 / max ((j : ℝ) * a) ((k : ℝ) * b) - 1 / ((N : ℝ) * a * b)) =
        (∑ j ∈ Icc 1 (N * b), ∑ k ∈ Icc 1 (N * a), 1 / max ((j : ℝ) * a) ((k : ℝ) * b)) - N := by
      rw [sum_congr rfl fun j _ => sum_sub_distrib _ _, sum_sub_distrib, sum_const, sum_const, Nat.card_Icc,
        Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [hk, hj, hX, hS, log_factorial_eq (by nlinarith : 1 ≤ N * a), log_factorial_eq (by nlinarith : 1 ≤ N * b)]
    simp only [A, κ, Pb, Qa]
    push_cast
    have l1 : Real.log ((N : ℝ) * a * b) = Real.log N + Real.log a + Real.log b := by
      rw [Real.log_mul (by positivity) hb0.ne', Real.log_mul hN0.ne' ha0.ne']
    have l2 : Real.log ((N : ℝ) * a) = Real.log N + Real.log a := Real.log_mul hN0.ne' ha0.ne'
    have l3 : Real.log ((N : ℝ) * b) = Real.log N + Real.log b := Real.log_mul hN0.ne' hb0.ne'
    have l4 : Real.log (2 * (a : ℝ)) = Real.log 2 + Real.log a := Real.log_mul (by norm_num) ha0.ne'
    have l5 : Real.log (2 * (b : ℝ)) = Real.log 2 + Real.log b := Real.log_mul (by norm_num) hb0.ne'
    rw [l1, l2, l3, l4, l5]
    field_simp
    ring
  -- κ = 0 and I = L
  have hdiff : Tendsto (fun N : ℕ => κ * Real.log N) atTop (𝓝 (I - L)) := by
    refine (hJ.sub hA).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hJA N hN]; ring
  have hκ : κ = 0 := by
    by_contra hne
    have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact not_tendsto_nhds_of_tendsto_atBot (hlog.const_mul_atTop_of_neg hneg) _ hdiff
    · exact not_tendsto_nhds_of_tendsto_atTop (hlog.const_mul_atTop hpos) _ hdiff
  rw [hκ] at hdiff
  simp only [zero_mul] at hdiff
  have hIL : I = L := by
    have := tendsto_nhds_unique tendsto_const_nhds hdiff
    linarith
  rw [hIL]
  simp only [L]
  have e1 : Real.log (2 * π * a) = Real.log 2 + Real.log π + Real.log a := by
    rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) Real.pi_ne_zero]
  have e2 : Real.log (2 * π * b) = Real.log 2 + Real.log π + Real.log b := by
    rw [Real.log_mul (by positivity) hb0.ne', Real.log_mul (by norm_num) Real.pi_ne_zero]
  have e3 : Real.log (2 * (a : ℝ)) = Real.log 2 + Real.log a := Real.log_mul (by norm_num) ha0.ne'
  have e4 : Real.log (2 * (b : ℝ)) = Real.log 2 + Real.log b := Real.log_mul (by norm_num) hb0.ne'
  rw [e1, e2, e3, e4, Real.log_sqrt Real.pi_pos.le]
  field_simp
  ring

#print axioms pair_ticks

end
end N.Vasyunin
