import FTNCRRateTable

/-! Semantic preview only, pending the user's decision on two independent
FTN distance inputs. This does not declare a new FTN law or notation.
The spectral domain and differentiation are still backend obligations.
No product of the two input coefficients is used in the interface. -/
namespace FTNTwoInputPreview
open FTNNative FTNCRRateTable FTNContinuationPDEAudit FTNInverseExtensionAudit
open scoped FTNSurfaceSyntax

abbrev Field := Expression → Expression → Expression × Expression

/-- The two inputs supply separate coordinate distances. This is a coordinate
encoding, not a claim that either input is a physical time or a prime base. -/
noncomputable def argument (x y : Expression) : ℂ :=
  ⟨x.epsilonAmount, y.epsilonAmount⟩

def RespectsDistance (G : Field) : Prop :=
  ∀ x y x' y', DistanceEq x x' → DistanceEq y y' →
    DistanceEq (G x y).1 (G x' y').1 ∧
    DistanceEq (G x y).2 (G x' y').2

noncomputable def liftField (F : ℂ → ℂ) : Field := fun x y =>
  (ε^(((F (argument x y)).re)·τ), ε^(((F (argument x y)).im)·τ))

noncomputable def readField (G : Field) (z : ℂ) : ℂ :=
  let v := G (ε^((z.re)·τ)) (ε^((z.im)·τ))
  ⟨v.1.epsilonAmount, v.2.epsilonAmount⟩

@[simp] theorem argument_powers (a b : ℝ) :
    argument (ε^(a·τ)) (ε^(b·τ)) = (⟨a, b⟩ : ℂ) := by
  simp [argument, epsilon_amount]

@[simp] theorem read_lift (F : ℂ → ℂ) : readField (liftField F) = F := by
  funext z
  simp [readField, liftField, epsilon_amount]

theorem lift_respects (F : ℂ → ℂ) : RespectsDistance (liftField F) := by
  intro x y x' y' hx hy
  have ha : argument x y = argument x' y' := by
    exact Complex.ext hx hy
  simp [liftField, ha, DistanceEq, epsilon_amount]

/-- Base conversions leave both the represented argument and output distances
unchanged. Angular positions are not identified by this assertion. -/
theorem argument_base_change (x y : Expression) (p q : Base) :
    argument (x.inBase p) (y.inBase q) = argument x y := by
  exact Complex.ext (x.inBase_preserves_distance p).symm
    (y.inBase_preserves_distance q).symm

theorem field_base_change (G : Field) (hG : RespectsDistance G)
    (x y : Expression) (p q : Base) :
    DistanceEq (G x y).1 (G (x.inBase p) (y.inBase q)).1 ∧
    DistanceEq (G x y).2 (G (x.inBase p) (y.inBase q)).2 :=
  hG x y _ _ (x.inBase_preserves_distance p) (y.inBase_preserves_distance q)

/-- The known integral fixes BOTH output distances. Merely satisfying the rate
pattern, for example with both rates zero, does not discharge this condition. -/
def MatchesIntegral (G : Field) : Prop :=
  ∀ x y, 1 < x.epsilonAmount →
    DistanceEq (G x y).1 (ε^(((nativeTransform (argument x y)).re)·τ)) ∧
    DistanceEq (G x y).2 (ε^(((nativeTransform (argument x y)).im)·τ))

theorem read_matches (G : Field) (h : MatchesIntegral G) :
    ∀ z : ℂ, 1 < z.re → readField G z = nativeTransform z := by
  intro z hz
  have hh := h (ε^((z.re)·τ)) (ε^((z.im)·τ)) (by simpa [epsilon_amount] using hz)
  apply Complex.ext
  · simpa [readField, DistanceEq, epsilon_amount] using hh.1
  · simpa [readField, DistanceEq, epsilon_amount] using hh.2

/-- Exact preview of the full criterion, not a completed native statement:
backend domain membership and differentiability are deliberately visible. -/
theorem RH_iff_two_input_preview : RiemannHypothesis ↔
    ∃ G : Field, RespectsDistance G ∧ MatchesIntegral G ∧
      ∀ z ∈ continuationDomain, DifferentiableAt ℝ (readField G) z ∧
        RateTable (fderiv ℝ (readField G) z) := by
  rw [RH_iff_rateTable_continuation]
  constructor
  · rintro ⟨F, hF, hm⟩
    refine ⟨liftField F, lift_respects F, ?_, ?_⟩
    · intro x y hx
      have hh := hm (argument x y) hx
      simp [liftField, hh, DistanceEq, epsilon_amount]
    · simpa only [read_lift] using hF
  · rintro ⟨G, _, hm, hG⟩
    exact ⟨readField G, hG, read_matches G hm⟩

end FTNTwoInputPreview
#print axioms FTNTwoInputPreview.RH_iff_two_input_preview
#print axioms FTNTwoInputPreview.field_base_change
