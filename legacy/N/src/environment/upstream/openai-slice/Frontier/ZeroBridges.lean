import ProofConstruction.FloorExamples
import ProofConstruction.Presentation
import EtaSeries
import Frontier.HardyZ
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Analytic.Order

/-!
Faithful zero predicates for the existing completed native construction.
Logical quantification, real order, derivatives and zero-counting stay in Lean;
the arithmetic object is the already admitted prime-indexed paired winding.
No new literal syntax or assumed zero-free/proportion theorem is introduced.
-/
namespace Frontier.ZeroBridges
open RHSerialization RHSerialization.Native ProofConstruction
open AllSyntax Filter
open scoped Topology
noncomputable section

abbrev etaTerm : Term := FloorExamples.etaCompletedTerm

/-- A null equation has actual derivations of both sides. -/
def NativeNull (z : ℂ) : Prop := Equation z etaTerm AllSyntax.zero

theorem nativeNull_iff_eta_zero {z : ℂ} (hz : 0 < z.re) :
    NativeNull z ↔ pairedEta z = 0 := by
  constructor
  · intro h
    exact h.values_equal (FloorExamples.eta_completed_derives z hz).sound
      (zero_derives z).sound
  · intro h
    exact .common (h ▸ FloorExamples.eta_completed_derives z hz) (zero_derives z)

theorem nativeNull_iff_zeta_zero {z : ℂ} (hpos : 0 < z.re) (hlt : z.re < 1) :
    NativeNull z ↔ riemannZeta z = 0 :=
  (nativeNull_iff_eta_zero hpos).trans (pairedEta_zero_iff_zeta_zero hpos hlt)

/-- Set equality transports zero-counting statements, rather than merely
matching a finite list of numerical samples. The region must lie in the strip. -/
theorem native_zero_set_eq (region : Set ℂ)
    (inside : ∀ z ∈ region, 0 < z.re ∧ z.re < 1) :
    {z | z ∈ region ∧ NativeNull z} = {z | z ∈ region ∧ riemannZeta z = 0} := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨hz, (nativeNull_iff_zeta_zero (inside z hz).1 (inside z hz).2).mp hn⟩
  · rintro ⟨hz, hn⟩
    exact ⟨hz, (nativeNull_iff_zeta_zero (inside z hz).1 (inside z hz).2).mpr hn⟩

/-- An interface for applying an independently proved zero-free theorem.
The zero-free assertion is an explicit hypothesis, never a new axiom. -/
theorem native_nonnull_of_zero_free {z : ℂ} (hpos : 0 < z.re) (hlt : z.re < 1)
    (nonzero : riemannZeta z ≠ 0) : ¬ NativeNull z :=
  fun h => nonzero ((nativeNull_iff_zeta_zero hpos hlt).mp h)

/-- The critical-line input is composed using the existing scalar half,
quarter-turn phase, and a supplied construction of the real height. -/
def criticalInput {ambient : ℂ} (height : Construction ambient) : Construction ambient :=
  Construction.wind
    (Construction.click 1 (Construction.ring ambient twoLabel)
      (by norm_num [Construction.ring, twoLabel]))
    (Construction.spin height (Construction.phase ambient quarterClick))

theorem criticalInput_value {ambient : ℂ} (height : Construction ambient) :
    (criticalInput height).value = 1 / 2 + height.value * Complex.I := by
  simp [criticalInput, Construction.wind, Construction.click, Construction.ring,
    Construction.spin, Construction.phase, twoLabel, quarter_phase]

def criticalPoint (t : ℝ) : ℂ := 1 / 2 + t * Complex.I

theorem criticalPoint_re (t : ℝ) : (criticalPoint t).re = 1 / 2 := by
  simp [criticalPoint]

theorem hardyZ_zero_iff_nativeNull (t : ℝ) :
    hardyZ t = 0 ↔ NativeNull (criticalPoint t) := by
  rw [nativeNull_iff_zeta_zero (by rw [criticalPoint_re]; norm_num)
    (by rw [criticalPoint_re]; norm_num)]
  exact hardyZ_eq_zero_iff t

/-- A checked sign change supplies a native null equation at a height in the
interval. This theorem does not pretend that unverified numerical signs are proofs. -/
theorem native_zero_of_sign_change {a b : ℝ} (hab : a ≤ b)
    (ha : hardyZ a ≤ 0) (hb : 0 ≤ hardyZ b) :
    ∃ t ∈ Set.Icc a b, NativeNull (criticalPoint t) := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab continuous_hardyZ.continuousOn ⟨ha, hb⟩
  exact ⟨t, ht, (hardyZ_zero_iff_nativeNull t).mp hz⟩

theorem native_zero_of_reverse_sign_change {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ hardyZ a) (hb : hardyZ b ≤ 0) :
    ∃ t ∈ Set.Icc a b, NativeNull (criticalPoint t) := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hab continuous_hardyZ.continuousOn ⟨hb, ha⟩
  exact ⟨t, ht, (hardyZ_zero_iff_nativeNull t).mp hz⟩

/-- Composing a constructed critical-line input with the native eta recipe
preserves its meaning in the ambient input context. -/
theorem bound_eta_derives {ambient : ℂ} (height : Construction ambient)
    (t : ℝ) (height_value : height.value = (t : ℂ)) :
    Derives ambient (Presentation.substitute (criticalInput height).term etaTerm)
      (pairedEta (criticalPoint t)) := by
  have hv : (criticalInput height).value = criticalPoint t := by
    rw [criticalInput_value, height_value]
    rfl
  have hp : Derives ambient (criticalInput height).term (criticalPoint t) :=
    hv ▸ (criticalInput height).proof
  exact Presentation.substitute_derivation hp
    (FloorExamples.eta_completed_derives _ (by rw [criticalPoint_re]; norm_num))

/-- At a zeta zero, the derivative of the native completed function differs
only by the nonvanishing eta multiplier. This is needed to retain simplicity. -/
theorem deriv_eta_at_zeta_zero {z : ℂ} (hpos : 0 < z.re) (hlt : z.re < 1)
    (hz : riemannZeta z = 0) :
    deriv pairedEta z = (1 - (2 : ℂ) ^ (1 - z)) * deriv riemannZeta z := by
  have hz1 : z ≠ 1 := by intro he; simp [he] at hlt
  have heq : pairedEta =ᶠ[𝓝 z]
      (fun w => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos,
      eventually_ne_nhds hz1] with w hw hw1
    exact pairedEta_eq_factor_mul_zeta hw hw1
  have hd : Differentiable ℂ (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) :=
    (differentiable_const 1).sub
      (((differentiable_const 1).sub differentiable_id).const_cpow (.inl (by norm_num)))
  rw [heq.deriv_eq]
  simpa only [hz, mul_zero, zero_add] using
    deriv_fun_mul (hd z) (differentiableAt_riemannZeta hz1)

def SimpleNativeNull (z : ℂ) : Prop := NativeNull z ∧ deriv pairedEta z ≠ 0

theorem simpleNativeNull_iff {z : ℂ} (hpos : 0 < z.re) (hlt : z.re < 1) :
    SimpleNativeNull z ↔ riemannZeta z = 0 ∧ deriv riemannZeta z ≠ 0 := by
  rw [SimpleNativeNull, nativeNull_iff_zeta_zero hpos hlt]
  constructor
  · rintro ⟨hz, hd⟩
    rw [deriv_eta_at_zeta_zero hpos hlt hz] at hd
    exact ⟨hz, fun h => hd (by rw [h, mul_zero])⟩
  · rintro ⟨hz, hd⟩
    refine ⟨hz, ?_⟩
    rw [deriv_eta_at_zeta_zero hpos hlt hz]
    exact mul_ne_zero (one_sub_two_cpow_ne_zero hlt) hd

theorem native_simple_zero_set_eq (region : Set ℂ)
    (inside : ∀ z ∈ region, 0 < z.re ∧ z.re < 1) :
    {z | z ∈ region ∧ SimpleNativeNull z} =
      {z | z ∈ region ∧ riemannZeta z = 0 ∧ deriv riemannZeta z ≠ 0} := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨hz, (simpleNativeNull_iff (inside z hz).1 (inside z hz).2).mp hn⟩
  · rintro ⟨hz, hn⟩
    exact ⟨hz, (simpleNativeNull_iff (inside z hz).1 (inside z hz).2).mpr hn⟩

/-- Multiplicity is preserved as well as the location of each zero. This
allows the native construction to inherit counting statements with multiplicity. -/
theorem eta_analyticOrder_eq {z : ℂ} (hpos : 0 < z.re) (hlt : z.re < 1) :
    analyticOrderAt pairedEta z = analyticOrderAt riemannZeta z := by
  have hz1 : z ≠ 1 := by intro he; simp [he] at hlt
  have heq : pairedEta =ᶠ[𝓝 z]
      ((fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) * riemannZeta) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos,
      eventually_ne_nhds hz1] with w hw hw1
    exact pairedEta_eq_factor_mul_zeta hw hw1
  have hd : Differentiable ℂ (fun w : ℂ => 1 - (2 : ℂ) ^ (1 - w)) :=
    (differentiable_const 1).sub
      (((differentiable_const 1).sub differentiable_id).const_cpow (.inl (by norm_num)))
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul (hd.analyticAt z)
    (analyticOn_riemannZeta z hz1),
    (hd.analyticAt z).analyticOrderAt_eq_zero.mpr (one_sub_two_cpow_ne_zero hlt), zero_add]

end
end Frontier.ZeroBridges
