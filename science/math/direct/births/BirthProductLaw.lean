import FTN
import BirthProduct

/-!
# The births' product law

The law stated the way `FTN.lean` states `ProductLaw`, for the births alone and with ε:
the births' product at tick `t` stays between `ε^(t − C·t^(1/2+δ))` and `ε^(t + C·t^(1/2+δ))`.
No logarithm and no other clock appears. Proved here: this law gives the Riemann Hypothesis.
`FTN.lean` is unchanged; standard axioms only.
-/

namespace N

open MeasureTheory Set

/-- **The births' product law.** For every allowance `δ > 0` above the root, the births' product at
tick `t` stays between `ε^(t − C·t^(1/2 + δ))` and `ε^(t + C·t^(1/2 + δ))`. -/
def BirthProductLaw : Prop := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t →
    ε ^ ((t : ℝ) - C * (t : ℝ) ^ (1 / 2 + δ)) ≤ birthProduct t ∧
      (birthProduct t : ℝ) ≤ ε ^ ((t : ℝ) + C * (t : ℝ) ^ (1 / 2 + δ))

/-- The births' product within `ε^(t ± a)` is the births' power within `t ± a`. -/
theorem birthProduct_bounds_iff (t : ℕ) (a : ℝ) :
    (ε ^ ((t : ℝ) - a) ≤ birthProduct t ∧ (birthProduct t : ℝ) ≤ ε ^ ((t : ℝ) + a)) ↔
      |Chebyshev.theta t - t| ≤ a := by
  have hpos : (0 : ℝ) < birthProduct t := by exact_mod_cast birthProduct_pos t
  rw [eps_rpow, eps_rpow, ← Real.le_log_iff_exp_le hpos, ← Real.log_le_iff_le_exp hpos,
    ← birthPower_eq_theta, abs_le]
  have hlog : Real.log (birthProduct t) = birthPower t := by
    unfold birthPower Real.logb; rw [log_eps, div_one]
  rw [hlog]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A bound `|W(t)| ≤ C·t^θ` gives finite energy at every level `σ > θ` (from 093). -/
theorem energy_of_bound' {W : ℝ → ℝ} (hW : Measurable W) {C θ σ : ℝ}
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

/-- **The births' product law gives the births' law.** -/
theorem birthLaw_of_birthProductLaw (h : BirthProductLaw) : BirthLaw := by
  intro δ hδ
  -- a level strictly between 1/2 and 1/2 + δ, at most 1
  set θ : ℝ := 1 / 2 + min δ (1 / 2) / 2 with hθ
  have hmin : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hθ1 : 1 / 2 < θ := by rw [hθ]; linarith
  have hθ2 : θ < 1 / 2 + δ := by rw [hθ]; linarith [min_le_left δ (1 / 2)]
  have hθ0 : 0 ≤ θ := by linarith
  obtain ⟨C, hC⟩ := h (θ - 1 / 2) (by linarith)
  rw [show (1 : ℝ) / 2 + (θ - 1 / 2) = θ by ring] at hC
  have hbound : ∀ t : ℝ, 1 ≤ t → |Chebyshev.theta t - t| ≤ (|C| + 1) * t ^ θ := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have hn : 1 ≤ ⌊t⌋₊ := Nat.floor_pos.mpr ht
    have h1 := (birthProduct_bounds_iff ⌊t⌋₊ _).mp (hC ⌊t⌋₊ hn)
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
    have hpow : ((⌊t⌋₊ : ℕ) : ℝ) ^ θ ≤ t ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl hθ0
    have hone : (1 : ℝ) ≤ t ^ θ := Real.one_le_rpow ht hθ0
    have hCn : C * ((⌊t⌋₊ : ℕ) : ℝ) ^ θ ≤ |C| * t ^ θ :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
        (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
    rw [Chebyshev.theta_eq_theta_coe_floor t]
    have h2 := abs_le.mp (h1.trans hCn)
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg C]
  have hmeas : Measurable fun t : ℝ => Chebyshev.theta t - t :=
    Chebyshev.theta_mono.measurable.sub measurable_id
  have hen := energy_of_bound' hmeas hbound hθ2
  have := (energy_clock_change' (fun t => Chebyshev.theta t - t) δ).mp hen
  exact this

/-- **The births' product law gives the Riemann Hypothesis.** -/
theorem RH_of_birthProductLaw (h : BirthProductLaw) : RiemannHypothesis :=
  RH_of_birthLaw (birthLaw_of_birthProductLaw h)

end N

/-- Unconditional RH through the births' product. The failed goal is the births' product law.
No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthProductLaw
  intro δ hδ
  -- Missing: one constant C for this δ that holds the births' product between the two powers of ε
  -- at every tick.
  done

#print axioms N.RH_of_birthProductLaw
