import FTN
import FTNCalculus

/-!
# The gap: the births' product against ε ^ t

Item 14 of `research/NOTATION.md`. Every spin born by time `t`, composed, is ε raised to `t` plus an
excess. The failing goal is about that excess only.
-/

namespace N

open Filter Asymptotics MeasureTheory Set

/-- **The excess:** how far the births' product is from `ε ^ t`, in ε's exponent. -/
noncomputable def excess (t : ℝ) : ℝ := birthPower ⌊t⌋₊ - t

/-- **The births' product against `ε ^ t`.** Every spin born by tick `t`, composed, is
`ε ^ (t + excess t)`. -/
theorem birthProduct_eq_eps (t : ℕ) : (birthProduct t : ℝ) = ε ^ ((t : ℝ) + excess t) := by
  unfold excess
  rw [Nat.floor_natCast, add_sub_cancel, birthProduct_eq]

theorem excess_eq : excess = BoomBust.Eb := birthError_eq

/-- **Growth**, with ε as the only thing raised to a power: the least `p` such that `f` at time `t`
stays within a constant times `ε ^ (p × t's own number)`. -/
noncomputable def growth (f : ℝ → ℝ) : ℝ :=
  sInf {p : ℝ | f =O[atTop] (fun t : ℝ => ε ^ (p * own t))}

theorem growth_eq (f : ℝ → ℝ) : growth f = sInf {p : ℝ | f =O[atTop] (fun t : ℝ => t ^ p)} := by
  unfold growth
  congr 1
  ext p
  refine isBigO_congr EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact eps_pow_own ht p

theorem abs_Eb_le {t : ℝ} (ht : 1 ≤ t) : |BoomBust.Eb t| ≤ (Real.log 4 + 5) * t := by
  have h0 := Chebyshev.theta_nonneg t
  have h1 := (Chebyshev.theta_le_psi t).trans
    (Chebyshev.psi_le_const_mul_self (by linarith : (0 : ℝ) ≤ t))
  unfold BoomBust.Eb
  rw [abs_le]; constructor <;> nlinarith

/-- A bound `|W t| ≤ C·t^θ` gives finite energy at every level `σ > θ` (from 093). -/
theorem energy_of_bound'' {W : ℝ → ℝ} (hW : Measurable W) {C θ σ : ℝ}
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

/-- **If the excess grows no faster than `ε ^ (1/2 × t's own number)`, the Riemann Hypothesis
follows.** -/
theorem RH_of_excess (h : growth excess ≤ 1 / 2) : RiemannHypothesis := by
  apply RH_of_birthLaw
  intro δ hδ
  rw [growth_eq, excess_eq] at h
  have hne : {p : ℝ | BoomBust.Eb =O[atTop] (fun t : ℝ => t ^ p)}.Nonempty := by
    refine ⟨1, IsBigO.of_bound (Real.log 4 + 5) ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, Real.rpow_one, Real.norm_of_nonneg (by linarith)]
    exact abs_Eb_le ht
  set a : ℝ := 1 / 2 + δ / 2 with ha
  obtain ⟨p, hp, hlt⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt h (by linarith : (1 / 2 : ℝ) < a))
  have hO : BoomBust.Eb =O[atTop] (fun t : ℝ => t ^ a) :=
    (show BoomBust.Eb =O[atTop] (fun t : ℝ => t ^ p) from hp).trans
      (BoomBust.isBigO_rpow_mono hlt.le)
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hc
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hK : (0 : ℝ) ≤ Real.log 4 + 5 := by positivity
  have hbound : ∀ t : ℝ, 1 ≤ t → |BoomBust.Eb t| ≤ (|c| + (Real.log 4 + 5) * max T 1) * t ^ a := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have hpow : (1 : ℝ) ≤ t ^ a := Real.one_le_rpow ht ha0
    have hmax : (0 : ℝ) ≤ max T 1 := le_trans zero_le_one (le_max_right T 1)
    by_cases hlarge : T ≤ t
    · have := hT t hlarge
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)] at this
      calc |BoomBust.Eb t| ≤ c * t ^ a := this
        _ ≤ |c| * t ^ a := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
        _ ≤ (|c| + (Real.log 4 + 5) * max T 1) * t ^ a :=
            mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hK hmax]) (by positivity)
    · have hsmall : t ≤ max T 1 := (le_of_lt (not_le.mp hlarge)).trans (le_max_left T 1)
      calc |BoomBust.Eb t| ≤ (Real.log 4 + 5) * t := abs_Eb_le ht
        _ ≤ (Real.log 4 + 5) * max T 1 := mul_le_mul_of_nonneg_left hsmall hK
        _ ≤ (Real.log 4 + 5) * max T 1 * t ^ a := le_mul_of_one_le_right (mul_nonneg hK hmax) hpow
        _ ≤ (|c| + (Real.log 4 + 5) * max T 1) * t ^ a :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) (by positivity)
  have hen := energy_of_bound'' measurable_Eb hbound (by rw [ha]; linarith : a < 1 / 2 + δ)
  exact (energy_clock_change' BoomBust.Eb δ).mp hen

end N

/-- Unconditional RH, in FTN proper. The failed goal is the excess of the births' product over
`ε ^ t`. No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_excess
  -- Missing: the excess grows no faster than ε ^ (1/2 × t's own number).
  done

#print axioms N.birthProduct_eq_eps
#print axioms N.RH_of_excess
