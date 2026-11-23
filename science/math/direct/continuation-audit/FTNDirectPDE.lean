import FTNContinuationUniqueness

/-! Direct two-input PDE criterion. This introduces no continuation-step
operation. Inputs and output rates use the accepted separate-power interface.
The complete starting-integral construction and input-range presentation are
still subject to the user's review; proving this equivalence is not adoption.
-/
namespace FTNDirectPDE
open FTNNative FTNTwoInputPreview FTNCRRateTable FTNContinuationPDEAudit
open FTNRealSliceData FTNRemoveExcludedPoint FTNReadLocationIntegral
open FTNRateSpecifiedInitialData FTNContinuationUniqueness
open scoped FTNSurfaceSyntax

/-- A genuine joint derivative and the accepted contextual rate table at
the two independent input distances. The joint derivative requirement must
not silently be weakened to existence of two separate partial derivatives. -/
def RatesAt (G : Field) (t u : ℝ) : Prop :=
  DifferentiableAt ℝ (readField G) (argument (ε^(t·τ)) (ε^(u·τ))) ∧
  RateTable (fderiv ℝ (readField G) (argument (ε^(t·τ)) (ε^(u·τ))))

/-- The complete direct problem: a single distance-respecting construction,
specified initial integral, and the same rate table at every required pair.
There is no extra prescribed output at the unit input. -/
def Problem (G : Field) : Prop :=
  RespectsDistance G ∧ RateSpecifiedData G ∧
    ∀ t u : ℝ, (1 : ℝ) / 2 < t → RatesAt G t u

theorem rates_iff_regular (G : Field) :
    (∀ t u : ℝ, (1 : ℝ) / 2 < t → RatesAt G t u) ↔
      RegularOn G fullDomain := by
  constructor
  · intro h z hz
    have hh := h z.re z.im hz
    simpa only [RatesAt, argument_powers, Complex.eta] using hh
  · intro h t u ht
    exact h (argument (ε^(t·τ)) (ε^(u·τ))) (by
      simpa only [fullDomain, Set.mem_setOf_eq, argument_powers] using ht)

/-- No new premise beyond the direct PDE problem. The old prescribed zero
at the unit input was redundant for the RH equivalence and is absent here. -/
theorem RH_iff_direct_PDE : RiemannHypothesis ↔ ∃ G : Field, Problem G := by
  constructor
  · intro h
    obtain ⟨G, hr, hd, _, hp⟩ := RH_iff_rate_specified_data.mp h
    exact ⟨G, hr, hd, (rates_iff_regular G).mpr hp⟩
  · rintro ⟨G, hr, hd, hp⟩
    have hs : RealSliceData G :=
      (reading_data_iff G).mp ((rate_specified_data_iff G).mp hd)
    apply RH_iff_native_real_slice.mpr
    exact ⟨G, hr, hs, fun z hz => (rates_iff_regular G).mp hp z hz.1⟩

/-- The apparent free rates in the table are actual derivatives of the
unknown output distances. They cannot be selected independently to make a
table true. This exposes their pointwise meaning in the direct interface. -/
theorem rates_explicit (G : Field) (t u : ℝ) (h : RatesAt G t u) :
    ∃ a b : ℝ,
      DistanceEq (ε^((((fderiv ℝ (readField G)
        (argument (ε^(t·τ)) (ε^(u·τ)))) 1).re)·τ)) (ε^(a·τ)) ∧
      DistanceEq (ε^((((fderiv ℝ (readField G)
        (argument (ε^(t·τ)) (ε^(u·τ)))) 1).im)·τ)) (ε^(b·τ)) ∧
      DistanceEq (ε^((((fderiv ℝ (readField G)
        (argument (ε^(t·τ)) (ε^(u·τ)))) Complex.I).re)·τ)) (ε^((-b)·τ)) ∧
      DistanceEq (ε^((((fderiv ℝ (readField G)
        (argument (ε^(t·τ)) (ε^(u·τ)))) Complex.I).im)·τ)) (ε^(a·τ)) := h.2

end FTNDirectPDE
#print axioms FTNDirectPDE.RH_iff_direct_PDE
#print axioms FTNDirectPDE.rates_explicit
