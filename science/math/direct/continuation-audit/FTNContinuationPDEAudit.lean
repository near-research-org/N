import FTNOriginalGapEquivalence
import FTNInverseExtensionAudit
import Mathlib.Analysis.Complex.Conformal

/-! Candidate audit, not adopted FTN syntax.
Unlike the already-solved auxiliary mixed-derivative equation, this is an
existence/continuation problem equivalent to the preserved RH gap. Its initial
data is the saved transform of FTN's rule-distance, not a new chosen source.
Complex spectral coordinates and their native interpretation remain explicit.
-/
namespace FTNContinuationPDEAudit
open Complex Set Filter Topology FTNInverseExtensionAudit

 def continuationDomain : Set ℂ := {s : ℂ | (1:ℝ)/2 < s.re} \ {1}

theorem domain_open : IsOpen continuationDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

theorem RH_iff_holomorphic_continuation : RiemannHypothesis ↔
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F continuationDomain ∧
      ∀ s : ℂ, 1 < s.re → F s = nativeTransform s := by
  constructor
  · intro hRH
    have hnz := LittlewoodResults.zeroFreeAbove_half_of_RH hRH
    refine ⟨fun s => (riemannZeta s)⁻¹, ?_, ?_⟩
    · intro s hs
      exact ((differentiableAt_riemannZeta hs.2).inv
        (hnz s hs.1 hs.2)).differentiableWithinAt
    · intro s hs
      have hz : riemannZeta s ≠ 0 := hnz s (by linarith) (by
        intro he; simp [he] at hs)
      have hi := native_inverse_on_initial_domain hs
      calc
        (riemannZeta s)⁻¹ = (riemannZeta s)⁻¹ * (riemannZeta s * nativeTransform s) := by
          rw [hi, mul_one]
        _ = nativeTransform s := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  · rintro ⟨F, hF, hmatch⟩
    apply LowerLeg.riemannHypothesis_of_no_zeros_right
    intro s hs hs1
    have hd : DifferentiableOn ℂ (fun z => riemannZeta z * F z) continuationDomain := by
      intro z hz
      exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt.mul (hF z hz)
    have ha := hd.analyticOnNhd domain_open
    have h2 : (2 : ℂ) ∈ continuationDomain := by
      constructor <;> norm_num
    have he : (fun z => riemannZeta z * F z) =ᶠ[𝓝 (2 : ℂ)] fun _ => (1 : ℂ) := by
      have hv : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [hv] with z hz
      rw [hmatch z hz]
      exact native_inverse_on_initial_domain hz
    have hi := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (LowerLeg.isPreconnected_halfPlane_diff_one (by norm_num : (1:ℝ)/2 < 1))
      h2 he (show s ∈ continuationDomain from ⟨hs, hs1⟩)
    intro hz
    simp [hz] at hi

/-- A real-differentiable solution of the Cauchy-Riemann PDE, matching the
known FTN-derived initial function, exists throughout the domain iff RH. -/
theorem RH_iff_Cauchy_Riemann_continuation : RiemannHypothesis ↔
    ∃ F : ℂ → ℂ,
      (∀ s ∈ continuationDomain, DifferentiableAt ℝ F s ∧
        fderiv ℝ F s Complex.I = Complex.I • fderiv ℝ F s 1) ∧
      ∀ s : ℂ, 1 < s.re → F s = nativeTransform s := by
  rw [RH_iff_holomorphic_continuation]
  apply exists_congr
  intro F
  apply and_congr_left
  intro _
  constructor
  · intro h s hs
    exact differentiableAt_complex_iff_differentiableAt_real.mp
      (h.differentiableAt (domain_open.mem_nhds hs))
  · intro h s hs
    exact (differentiableAt_complex_iff_differentiableAt_real.mpr
      (h s hs)).differentiableWithinAt

/-- This candidate is equivalent to the original obligation, rather than
just sufficient for RH or an unrelated equation satisfied by the data. -/
theorem preserved_gap_iff_Cauchy_Riemann_continuation : N.PairProjectionLaw ↔
    ∃ F : ℂ → ℂ,
      (∀ s ∈ continuationDomain, DifferentiableAt ℝ F s ∧
        fderiv ℝ F s Complex.I = Complex.I • fderiv ℝ F s 1) ∧
      ∀ s : ℂ, 1 < s.re → F s = nativeTransform s :=
  FTNOriginalGapEquivalence.RH_iff_pairProjectionLaw.symm.trans
    RH_iff_Cauchy_Riemann_continuation

end FTNContinuationPDEAudit
#print axioms FTNContinuationPDEAudit.RH_iff_holomorphic_continuation
#print axioms FTNContinuationPDEAudit.RH_iff_Cauchy_Riemann_continuation
#print axioms FTNContinuationPDEAudit.preserved_gap_iff_Cauchy_Riemann_continuation
