import FTN
import Births
import Epsilon

/-!
# FTN's own law gives the Riemann Hypothesis

`N.ProductLaw` is defined in `FTN.lean`, with ε and own numbers and nothing else: everything the
spins have composed by time `t` is `ε ^ t`, with ε's exponent off by no more than
`ε ^ (½ × t's own number)`. Proved here: that law gives `N.SpinLaw`, and with it the Riemann
Hypothesis. Nothing new is defined in this file. Standard axioms only.
-/

namespace N

open MeasureTheory Set Filter Asymptotics

theorem own_eq_log' (b : ℝ) : own b = Real.log b := by
  unfold own Real.logb
  rw [show Real.log ε = 1 by rw [ε_eq, Real.log_exp], div_one]

/-- How far ε's exponent is off at tick `t`. -/
theorem off_eq (t : ℕ) : own (product t) - t = BoomBust.E t := by
  rw [own_eq_log', log_product]; rfl

theorem eps_pow_own_time {t : ℝ} (ht : 0 < t) (a : ℝ) : ε ^ (a * own t) = t ^ a := by
  rw [eps_rpow, own_eq_log', Real.rpow_def_of_pos ht, mul_comm]

/-- A bound `|W t| ≤ C·t^θ` gives finite energy at every level `σ > θ` (from 093). -/
theorem energy_of_bound_law {W : ℝ → ℝ} (hW : Measurable W) {C θ σ : ℝ}
    (hC : ∀ t : ℝ, 1 ≤ t → |W t| ≤ C * t ^ θ) (hθ : θ < σ) :
    IntegrableOn (fun t : ℝ => W t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1) := by
  have hint : IntegrableOn (fun t : ℝ => C ^ 2 * t ^ (2 * θ - 2 * σ - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine hint.mono' ?_ ?_
  · exact ((hW.pow_const 2).mul (measurable_id.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    have hE : W t ^ 2 ≤ (C * t ^ θ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC t ht.le) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc W t ^ 2 * t ^ (-2 * σ - 1) ≤ (C * t ^ θ) ^ 2 * t ^ (-2 * σ - 1) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = C ^ 2 * t ^ (2 * θ - 2 * σ - 1) := by
          rw [mul_pow, N.BoomBust.sq_rpow ht0.le, mul_assoc, ← Real.rpow_add ht0]; ring_nf

/-- **The law gives the law on the log clock.** -/
theorem spinLaw_of_productLaw (h : ProductLaw) : SpinLaw := by
  intro δ hδ
  unfold ProductLaw at h
  have hK : (0 : ℝ) ≤ Real.log 4 + 5 := by positivity
  set θ : ℝ := 1 / 2 + min δ (1 / 2) / 2 with hθ
  have hmin : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hθ1 : 1 / 2 < θ := by rw [hθ]; linarith
  have hθ2 : θ < 1 / 2 + δ := by rw [hθ]; linarith [min_le_left δ (1 / 2)]
  have hθ0 : 0 ≤ θ := by linarith
  -- the set in the law is not empty: plain counting gives the power 1
  have hne : {a : ℝ | IsBigO atTop (fun t : ℕ => own (product t) - t)
      (fun t : ℕ => ε ^ (a * own t))}.Nonempty := by
    refine ⟨1, IsBigO.of_bound (Real.log 4 + 5) ?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    rw [off_eq, eps_pow_own_time (by linarith), Real.rpow_one, Real.norm_eq_abs,
      Real.norm_of_nonneg (by linarith)]
    exact BoomBust.abs_E_le ht1
  obtain ⟨p, hp, hlt⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt h hθ1)
  obtain ⟨c, hc⟩ := (show IsBigO atTop (fun t : ℕ => own (product t) - t)
    (fun t : ℕ => ε ^ (p * own t)) from hp).bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hc
  -- a bound at every tick
  have hnat : ∀ n : ℕ, 1 ≤ n → |BoomBust.E n| ≤ (|c| + (Real.log 4 + 5) * max (T : ℝ) 1) * (n : ℝ) ^ θ := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1 hθ0
    have hmax : (0 : ℝ) ≤ max (T : ℝ) 1 := le_trans zero_le_one (le_max_right _ 1)
    by_cases hlarge : T ≤ n
    · have := hT n hlarge
      rw [off_eq, eps_pow_own_time hn0, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at this
      calc |BoomBust.E n| ≤ c * (n : ℝ) ^ p := this
        _ ≤ |c| * (n : ℝ) ^ p := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
        _ ≤ |c| * (n : ℝ) ^ θ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 hlt.le) (abs_nonneg c)
        _ ≤ (|c| + (Real.log 4 + 5) * max (T : ℝ) 1) * (n : ℝ) ^ θ :=
            mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hK hmax]) (by positivity)
    · have hsmall : (n : ℝ) ≤ max (T : ℝ) 1 :=
        (by exact_mod_cast (le_of_lt (not_le.mp hlarge)) : (n : ℝ) ≤ T).trans (le_max_left _ 1)
      calc |BoomBust.E n| ≤ (Real.log 4 + 5) * n := BoomBust.abs_E_le hn1
        _ ≤ (Real.log 4 + 5) * max (T : ℝ) 1 := mul_le_mul_of_nonneg_left hsmall hK
        _ ≤ (Real.log 4 + 5) * max (T : ℝ) 1 * (n : ℝ) ^ θ :=
            le_mul_of_one_le_right (mul_nonneg hK hmax) hpow
        _ ≤ (|c| + (Real.log 4 + 5) * max (T : ℝ) 1) * (n : ℝ) ^ θ :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) (by positivity)
  -- between ticks
  set C1 : ℝ := |c| + (Real.log 4 + 5) * max (T : ℝ) 1 with hC1
  have hC10 : 0 ≤ C1 := by
    rw [hC1]; have := mul_nonneg hK (le_trans zero_le_one (le_max_right (T : ℝ) 1))
    linarith [abs_nonneg c]
  have hbound : ∀ t : ℝ, 1 ≤ t → |BoomBust.E t| ≤ (C1 + 1) * t ^ θ := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have hn : 1 ≤ ⌊t⌋₊ := Nat.floor_pos.mpr ht
    have h1 := hnat ⌊t⌋₊ hn
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
    have hpow : ((⌊t⌋₊ : ℕ) : ℝ) ^ θ ≤ t ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl hθ0
    have hone : (1 : ℝ) ≤ t ^ θ := Real.one_le_rpow ht hθ0
    have hCn : C1 * ((⌊t⌋₊ : ℕ) : ℝ) ^ θ ≤ C1 * t ^ θ := mul_le_mul_of_nonneg_left hpow hC10
    unfold BoomBust.E at h1 ⊢
    rw [Chebyshev.psi_eq_psi_coe_floor t]
    have h2 := abs_le.mp (h1.trans hCn)
    rw [abs_le]
    constructor <;> nlinarith
  have hen := energy_of_bound_law BoomBust.measurable_E hbound hθ2
  have hw := (energy_clock_change' BoomBust.E δ).mp hen
  unfold WobbleAt wobble
  simpa only [drift_eq_E] using hw

/-- **FTN's law gives the Riemann Hypothesis.** -/
theorem RH_of_productLaw (h : ProductLaw) : RiemannHypothesis :=
  RH_of_spinLaw (spinLaw_of_productLaw h)

end N

#print axioms N.RH_of_productLaw
