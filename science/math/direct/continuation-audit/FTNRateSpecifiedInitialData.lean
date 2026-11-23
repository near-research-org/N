import FTNReadLocationRates

/-! Review-only interface for the complete proposed starting construction.
The specification uses distance-valued curves, their declared rates, an
explicit source/location pairing, finite tallies and an actual integral.
No new core law or surface syntax is adopted by this closed audit. -/
namespace FTNRateSpecifiedInitialData
open FTNNative FTNBirthSource FTNRateDefinedKernelPreview FTNReadLocationIntegral
open FTNReadLocationRates FTNTwoInputPreview FTNRealSliceData FTNRemoveExcludedPoint
open FTNCRRateTable MeasureTheory Set
open scoped FTNSurfaceSyntax

structure Construction (parameter : Expression) where
  source : ℝ → Expression
  position : ℝ → Expression
  atPosition : ℝ → Expression
  source_spec : SelfRate source
  position_spec : PositionSpecification parameter position
  paired : ∀ u, DistanceEq (atPosition (position u).epsilonAmount) (source u)

noncomputable def concrete (x : ℝ) (hx : 0 < x) : Construction (ε^(x·τ)) where
  source := sourceCurve
  position := positionCurve (ε^(x·τ))
  atPosition := fun r => ε^((readLocation x r)·τ)
  source_spec := source_specification
  position_spec := ⟨position_start _, position_rate _⟩
  paired := by
    intro u
    simpa only [DistanceEq, epsilon_amount] using paired_location x u hx

theorem location_determined (x r : ℝ) (hx : 0 < x) (hr : 0 < r)
    (C : Construction (ε^(x·τ))) :
    (C.atPosition r).epsilonAmount = readLocation x r := by
  let u := -Real.log r / x
  have hp := position_unique _ C.position C.position_spec u
  change (C.position u).epsilonAmount = (positionCurve (ε^(x·τ)) u).epsilonAmount at hp
  have hrp : (C.position u).epsilonAmount = r := hp.trans (position_reaches x r hx hr)
  have hs := self_rate_unique C.source C.source_spec u
  change (C.source u).epsilonAmount = (sourceCurve u).epsilonAmount at hs
  have hpair := C.paired u
  change (C.atPosition (C.position u).epsilonAmount).epsilonAmount = (C.source u).epsilonAmount at hpair
  rw [hrp] at hpair
  have hc := paired_location x u hx
  rw [position_reaches x r hx hr] at hc
  exact hpair.trans (hs.trans hc.symm)

noncomputable def sourceReading {parameter : Expression} (C : Construction parameter) (r : ℝ) : ℤ :=
  N.tally (N.bornBy ⌊(C.atPosition r).epsilonAmount⌋₊) ⌊(C.atPosition r).epsilonAmount⌋₊

noncomputable def result {parameter : Expression} (C : Construction parameter) : Expression :=
  ε^((∫ r in (0 : ℝ)..1, (sourceReading C r : ℝ))·τ)

theorem result_determined (x : ℝ) (hx : 0 < x) (C : Construction (ε^(x·τ))) :
    DistanceEq (result C) (initialDistance x) := by
  simp only [DistanceEq, result, initialDistance, epsilon_amount,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only
  simp only [sourceReading, reading, location_determined x r hx hr.1 C]

def RateSpecifiedData (G : Field) : Prop :=
  ∀ x : ℝ, x ∈ Ioo 2 3 → ∃ C : Construction (ε^(x·τ)),
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).1 (result C) ∧
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).2 (ε^(0·τ))

theorem rate_specified_data_iff (G : Field) : RateSpecifiedData G ↔ ReadingData G := by
  constructor
  · intro h x hx
    obtain ⟨C, h1, h2⟩ := h x hx
    exact ⟨h1.trans (result_determined x (by linarith [hx.1]) C), h2⟩
  · intro h x hx
    obtain ⟨h1, h2⟩ := h x hx
    let C := concrete x (by linarith [hx.1])
    exact ⟨C, h1.trans (result_determined x (by linarith [hx.1]) C).symm, h2⟩

/-- This exact RH equivalence uses the reviewed construction specification,
not an unexplained weighting or an unbounded integral in the initial data. -/
theorem RH_iff_rate_specified_data : RiemannHypothesis ↔
    ∃ G : Field, RespectsDistance G ∧ RateSpecifiedData G ∧ readField G 1 = 0 ∧
      ∀ z ∈ fullDomain, DifferentiableAt ℝ (readField G) z ∧
        RateTable (fderiv ℝ (readField G) z) := by
  simp only [rate_specified_data_iff]
  exact RH_iff_reading_data

end FTNRateSpecifiedInitialData
#print axioms FTNRateSpecifiedInitialData.location_determined
#print axioms FTNRateSpecifiedInitialData.RH_iff_rate_specified_data
