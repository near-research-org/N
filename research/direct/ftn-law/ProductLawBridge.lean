import FTN
import Births

/-!
# FTN's own law gives the Riemann Hypothesis

`N.ProductLaw` is defined in `FTN.lean`: "Time adds and the product composes: for every θ > 1/2, the
product at time `t` stays between `e^(t − C·t^θ)` and `e^(t + C·t^θ)`." Proved here, against the
current `FTN.lean`: that law gives `N.SpinLaw`, and with it the Riemann Hypothesis. Nothing is
defined in this file; every name in the law is `FTN.lean`'s own. Standard axioms only.
-/

namespace N

open MeasureTheory Set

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

/-- **The law as a product gives the law on the log clock.** -/
theorem spinLaw_of_productLaw (h : ProductLaw) : SpinLaw := by
  intro ε hε
  set θ : ℝ := 1 / 2 + min ε (1 / 2) / 2 with hθ
  have hmin : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hθ1 : 1 / 2 < θ := by rw [hθ]; linarith
  have hθ2 : θ < 1 / 2 + ε := by rw [hθ]; linarith [min_le_left ε (1 / 2)]
  have hθ0 : 0 ≤ θ := by linarith
  obtain ⟨C, hC⟩ := h θ hθ1
  have hbound : ∀ t : ℝ, 1 ≤ t → |BoomBust.E t| ≤ (|C| + 1) * t ^ θ := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have hn : 1 ≤ ⌊t⌋₊ := Nat.floor_pos.mpr ht
    have h1 := (product_bounds_iff ⌊t⌋₊ _).mp (hC ⌊t⌋₊ hn)
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
    have hpow : ((⌊t⌋₊ : ℕ) : ℝ) ^ θ ≤ t ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl hθ0
    have hone : (1 : ℝ) ≤ t ^ θ := Real.one_le_rpow ht hθ0
    have hCn : C * ((⌊t⌋₊ : ℕ) : ℝ) ^ θ ≤ |C| * t ^ θ :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
    unfold BoomBust.E
    rw [Chebyshev.psi_eq_psi_coe_floor t]
    have h2 := abs_le.mp (h1.trans hCn)
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg C]
  have hen := energy_of_bound_law BoomBust.measurable_E hbound hθ2
  have hw := (energy_clock_change' BoomBust.E ε).mp hen
  unfold WobbleAt wobble
  simpa only [drift_eq_E] using hw

/-- **FTN's law, as a product, gives the Riemann Hypothesis.** -/
theorem RH_of_productLaw (h : ProductLaw) : RiemannHypothesis :=
  RH_of_spinLaw (spinLaw_of_productLaw h)

end N

#print axioms N.RH_of_productLaw
