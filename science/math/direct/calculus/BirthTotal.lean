import TotalLaw

/-!
# The births' total

The law on the total, for the births alone: the births' error (their power minus the time), added
up over continuous time from 1 to `t`, stays within `C · t^(3/2)`. Later lifts add at most a
`t^(3/2)` share to the total, so this law gives the product's, and with it the Riemann Hypothesis.
Standard axioms only.
-/

namespace N.BoomBust

open MeasureTheory Set

noncomputable section

/-- The births' error: their power minus the time. -/
def Eb (t : ℝ) : ℝ := Chebyshev.theta t - t

lemma intervalIntegrable_Eb (a b : ℝ) : IntervalIntegrable Eb volume a b :=
  show IntervalIntegrable (fun t => Chebyshev.theta t - t) volume a b from
    (Chebyshev.theta_mono.intervalIntegrable).sub (continuous_id.intervalIntegrable a b)

/-- **The births' total:** the births' error added up from time 1 to time `t`. -/
def Ab (t : ℝ) : ℝ := ∫ x in (1 : ℝ)..t, Eb x

/-- **The law on the births' total.** -/
def BirthTotalLaw : Prop := ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → |Ab t| ≤ C * t ^ (3 / 2 : ℝ)

/-- Later lifts add at most a `t^(3/2)` share to the total. -/
theorem abs_A_sub_Ab_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t → |A t - Ab t| ≤ K * t ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|C|, abs_nonneg C, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hdiff : A t - Ab t = ∫ x in (1 : ℝ)..t, (Chebyshev.psi x - Chebyshev.theta x) := by
    unfold A Ab
    rw [← intervalIntegral.integral_sub (intervalIntegrable_E 1 t) (intervalIntegrable_Eb 1 t)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [E, Eb]; ring
  rw [hdiff]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := t)
    (f := fun x => Chebyshev.psi x - Chebyshev.theta x) (C := |C| * Real.sqrt t) (fun x hx => by
      rw [uIoc_of_le ht] at hx
      have hx0 : (0 : ℝ) ≤ x := by linarith [hx.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
      calc Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x := hC x
        _ ≤ |C| * Real.sqrt x := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg x)
        _ ≤ |C| * Real.sqrt t :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) (abs_nonneg C))
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - 1)] at h
  refine h.trans ?_
  have hpow : t ^ (3 / 2 : ℝ) = Real.sqrt t * t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' ht0 (by norm_num)]; norm_num
  rw [hpow]
  have hs := Real.sqrt_nonneg t
  nlinarith [mul_nonneg (abs_nonneg C) hs, abs_nonneg C]

open Filter Asymptotics in
theorem isBigO_rpow_mono {p q : ℝ} (h : p ≤ q) :
    (fun t : ℝ => t ^ p) =O[atTop] (fun t : ℝ => t ^ q) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : (0 : ℝ) ≤ t := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), Real.norm_of_nonneg (Real.rpow_nonneg ht0 _),
    one_mul]
  exact Real.rpow_le_rpow_of_exponent_le ht h

open Filter Asymptotics in
/-- Later lifts' share of the total grows no faster than `t^(3/2)`. -/
theorem A_sub_Ab_isBigO : (fun t : ℝ => A t - Ab t) =O[atTop] (fun t : ℝ => t ^ (3 / 2 : ℝ)) := by
  obtain ⟨K, hK, hKt⟩ := abs_A_sub_Ab_le
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : (0 : ℝ) ≤ t := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
  exact hKt t ht

open Filter Asymptotics in
/-- The births' total grows no faster than `t^2` (plain counting). -/
theorem Ab_isBigO_sq : (fun t : ℝ => Ab t) =O[atTop] (fun t : ℝ => t ^ (2 : ℝ)) := by
  have hA : (fun t : ℝ => A t) =O[atTop] (fun t : ℝ => t ^ (2 : ℝ)) := by
    refine IsBigO.of_bound (Real.log 4 + 5) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), Real.rpow_two]
    exact abs_A_le ht
  have hd := A_sub_Ab_isBigO.trans (isBigO_rpow_mono (by norm_num : (3 / 2 : ℝ) ≤ 2))
  have := hA.sub hd
  simpa using this

open Filter Asymptotics in
/-- **Growth of the births' total gives growth of the product's.** -/
theorem totalGrowth_of_birthGrowth
    (h : ∀ δ : ℝ, 0 < δ → (fun t : ℝ => Ab t) =O[atTop] (fun t : ℝ => t ^ (3 / 2 + δ))) :
    TotalGrowth := by
  intro δ hδ
  have hd := A_sub_Ab_isBigO.trans (isBigO_rpow_mono (by linarith : (3 / 2 : ℝ) ≤ 3 / 2 + δ))
  have := (h δ hδ).add hd
  simpa using this


/-- **The births' total law gives the product's.** -/
theorem totalLaw_of_birthTotalLaw (h : BirthTotalLaw) : TotalLaw := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨K, hK, hKt⟩ := abs_A_sub_Ab_le
  refine ⟨C + K, fun t ht => ?_⟩
  have h1 := hC t ht
  have h2 := hKt t ht
  have : |A t| ≤ |Ab t| + |A t - Ab t| := by
    have := abs_add_le (Ab t) (A t - Ab t)
    simpa using this
  linarith [add_mul C K (t ^ (3 / 2 : ℝ))]

/-- **The births' total law gives the Riemann Hypothesis.** -/
theorem RH_of_birthTotal (h : BirthTotalLaw) : RiemannHypothesis :=
  RH_of_total (totalLaw_of_birthTotalLaw h)

end
end N.BoomBust

#print axioms N.BoomBust.RH_of_birthTotal
