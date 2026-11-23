import FractionalPartCarry
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
namespace FractionalPartCarry

noncomputable def twoRingDensity (x : ℝ) : ℝ :=
  if 0 < x then (Int.fract (1 / x) - 2 * Int.fract (1 / (2 * x))) ^ 2 else 0

 theorem twoRingDensity_nonneg (x : ℝ) : 0 ≤ twoRingDensity x := by
  unfold twoRingDensity
  split_ifs <;> positivity

 theorem twoRingDensity_le_one (x : ℝ) : twoRingDensity x ≤ 1 := by
  unfold twoRingDensity
  split_ifs
  · rw [inverse_two_ring_carry_square]
    have h : ⌊1 / x⌋ % 2 ≤ 1 := by omega
    exact_mod_cast h
  · norm_num

 theorem twoRingDensity_zero_of_one_lt {x : ℝ} (hx : 1 < x) : twoRingDensity x = 0 := by
  have hx0 : 0 < x := by linarith
  have hf : ⌊1 / x⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_zero, Int.cast_ofNat, zero_add, Nat.reduceAdd]
    constructor
    · change (0 : ℝ) ≤ 1 / x
      positivity
    · change 1 / x < (1 : ℝ)
      exact (div_lt_one hx0).mpr hx
  rw [twoRingDensity, ite_eq_left hx0, inverse_two_ring_carry_square, hf]
  norm_num

 theorem twoRingDensity_zero_on_gap {x : ℝ} (hx : x ∈ Ioc (1 / 3 : ℝ) (1 / 2)) :
    twoRingDensity x = 0 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hf : ⌊1 / x⌋ = (2 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_zero, Int.cast_ofNat, zero_add, Nat.reduceAdd]
    constructor
    · change (2 : ℝ) ≤ 1 / x
      exact (le_div_iff₀ hx0).mpr (by linarith [hx.2])
    · change 1 / x < (3 : ℝ)
      exact (div_lt_iff₀ hx0).mpr (by linarith [hx.1])
  rw [twoRingDensity, ite_eq_left hx0, inverse_two_ring_carry_square, hf]
  norm_num

noncomputable def twoRingEnvelope (x : ℝ) : ℝ :=
  (Ioc (0 : ℝ) (1 / 3)).indicator (fun _ => 1) x +
    (Ioc (1 / 2 : ℝ) 1).indicator (fun _ => 1) x

 theorem twoRingDensity_le_envelope (x : ℝ) : twoRingDensity x ≤ twoRingEnvelope x := by
  have h1 := twoRingDensity_le_one x
  unfold twoRingEnvelope
  by_cases ha : x ∈ Ioc (0 : ℝ) (1 / 3)
  · simp only [indicator_of_mem ha]
    have hb : 0 ≤ (Ioc (1 / 2 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ Ioc (1 / 2 : ℝ) 1
      · rw [indicator_of_mem hx]; norm_num
      · rw [indicator_of_notMem hx]
    linarith
  by_cases hb : x ∈ Ioc (1 / 2 : ℝ) 1
  · rw [indicator_of_notMem ha, indicator_of_mem hb]
    simpa using h1
  simp only [indicator_of_notMem ha, indicator_of_notMem hb, add_zero]
  by_cases hx0 : 0 < x
  · by_cases hx1 : 1 < x
    · rw [twoRingDensity_zero_of_one_lt hx1]
    · have hg : x ∈ Ioc (1 / 3 : ℝ) (1 / 2) := by
        simp only [mem_Ioc, not_and, not_le] at ha hb
        exact ⟨ha hx0, le_of_not_gt (fun h => hx1 (hb h))⟩
      rw [twoRingDensity_zero_on_gap hg]
  · simp [twoRingDensity, hx0]

 theorem twoRingEnvelope_integrable : Integrable twoRingEnvelope := by
  have hi (a b : ℝ) : Integrable ((Ioc a b).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  exact (hi 0 (1 / 3)).add (hi (1 / 2) 1)

 theorem twoRingDensity_integrable : Integrable twoRingDensity := by
  apply twoRingEnvelope_integrable.mono'
  · have hm : Measurable twoRingDensity := by
      unfold twoRingDensity
      apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
      · fun_prop
      · exact measurable_const
    exact hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (twoRingDensity_nonneg x)]
      exact twoRingDensity_le_envelope x

 theorem integral_twoRingDensity_le : (∫ x : ℝ, twoRingDensity x) ≤ 5 / 6 := by
  have h := integral_mono_of_nonneg
    (Filter.Eventually.of_forall twoRingDensity_nonneg) twoRingEnvelope_integrable
    (Filter.Eventually.of_forall twoRingDensity_le_envelope)
  have hi (a b : ℝ) : Integrable ((Ioc a b).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have he : (∫ x : ℝ, twoRingEnvelope x) = 5 / 6 := by
    unfold twoRingEnvelope
    rw [integral_add (hi _ _) (hi _ _), integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioc]
    norm_num [setIntegral_const, measureReal_def, Real.volume_Ioc]
  exact he ▸ h

/-- Genuine integrability of the NB two-ring energy on the positive half-line. -/
theorem nb_two_ring_integrable : IntegrableOn
    (fun x : ℝ => (Int.fract (1 / x) - 2 * Int.fract (1 / (2 * x))) ^ 2) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  change Integrable twoRingDensity
  exact twoRingDensity_integrable

/-- A strict, unconditional correction to the ideal lcm-inverse Gram model.
The ideal matrix gives 1 for coefficients (1,-2); the actual NB energy is less.
Only two retained intervals are needed, so no infinite cell decomposition is used. -/
theorem nb_two_ring_energy_lt_ideal :
    (∫ x : ℝ in Ioi 0, (Int.fract (1 / x) - 2 * Int.fract (1 / (2 * x))) ^ 2) < 1 := by
  rw [← integral_indicator measurableSet_Ioi]
  change (∫ x : ℝ, twoRingDensity x) < 1
  exact lt_of_le_of_lt integral_twoRingDensity_le (by norm_num)

/-- A quantitative negative correction to the ideal finite arithmetic Gram. -/
theorem nb_two_ring_discrepancy_le :
    (∫ x : ℝ in Ioi 0, (Int.fract (1 / x) - 2 * Int.fract (1 / (2 * x))) ^ 2) - 1 ≤ -1 / 6 := by
  rw [← integral_indicator measurableSet_Ioi]
  change (∫ x : ℝ, twoRingDensity x) - 1 ≤ -1 / 6
  linarith [integral_twoRingDensity_le]

end FractionalPartCarry

/-- info: 'FractionalPartCarry.twoRingDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FractionalPartCarry.twoRingDensity_integrable

/-- info: 'FractionalPartCarry.integral_twoRingDensity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FractionalPartCarry.integral_twoRingDensity_le

/-- info: 'FractionalPartCarry.nb_two_ring_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FractionalPartCarry.nb_two_ring_integrable

/-- info: 'FractionalPartCarry.nb_two_ring_energy_lt_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FractionalPartCarry.nb_two_ring_energy_lt_ideal

/-- info: 'FractionalPartCarry.nb_two_ring_discrepancy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FractionalPartCarry.nb_two_ring_discrepancy_le
