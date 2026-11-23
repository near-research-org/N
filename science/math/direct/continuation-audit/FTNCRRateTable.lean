import FTNContinuationPDEAudit
import FTNDistanceEquality

/-! Review-only presentation of the actual Cauchy-Riemann condition.
Each displayed epsilon expression has one coefficient. No product of the two
varying inputs is introduced. The two rate names are chosen afresh at each
point and denote derivative values, not independent clocks or prime bases.
-/
namespace FTNCRRateTable
open FTNNative FTNContinuationPDEAudit FTNInverseExtensionAudit Complex
open scoped FTNSurfaceSyntax

/-- Rows: vary the first input, vary the second input. Columns: the two
output components. L is the actual real derivative at the chosen point. -/
def RateTable (L : ℂ →L[ℝ] ℂ) : Prop :=
  ∃ a b : ℝ,
    DistanceEq (ε^(((L 1).re)·τ)) (ε^(a·τ)) ∧
    DistanceEq (ε^(((L 1).im)·τ)) (ε^(b·τ)) ∧
    DistanceEq (ε^(((L I).re)·τ)) (ε^((-b)·τ)) ∧
    DistanceEq (ε^(((L I).im)·τ)) (ε^(a·τ))

theorem rateTable_iff_components (L : ℂ →L[ℝ] ℂ) :
    RateTable L ↔ (L I).re = -(L 1).im ∧ (L I).im = (L 1).re := by
  simp only [RateTable, DistanceEq, epsilon_amount]
  constructor
  · rintro ⟨a,b,ha,hb,hc,hd⟩
    exact ⟨by rw [hb]; exact hc, by rw [ha]; exact hd⟩
  · rintro ⟨hr,hi⟩
    exact ⟨(L 1).re, (L 1).im, rfl, rfl, hr, hi⟩

theorem rateTable_iff_CR (L : ℂ →L[ℝ] ℂ) :
    RateTable L ↔ L I = I • L 1 := by
  rw [rateTable_iff_components]
  simp [Complex.ext_iff, smul_eq_mul, Complex.mul_re, Complex.mul_im]

/-- The entire established RH criterion with the PDE expressed by the rate
table. Domain, initial-data and continuation interpretations remain separate. -/
theorem RH_iff_rateTable_continuation : RiemannHypothesis ↔
    ∃ F : ℂ → ℂ,
      (∀ s ∈ continuationDomain, DifferentiableAt ℝ F s ∧
        RateTable (fderiv ℝ F s)) ∧
      ∀ s : ℂ, 1 < s.re → F s = nativeTransform s := by
  simp only [rateTable_iff_CR]
  exact RH_iff_Cauchy_Riemann_continuation

end FTNCRRateTable
#print axioms FTNCRRateTable.rateTable_iff_CR
#print axioms FTNCRRateTable.RH_iff_rateTable_continuation
