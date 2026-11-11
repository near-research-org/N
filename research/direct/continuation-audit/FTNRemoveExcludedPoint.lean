import FTNRealSliceData
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Remove the artificial puncture from the checked continuation region.
This is a backend equivalence simplification, not new FTN syntax and not a
proof that the required continuation exists unconditionally. -/
namespace FTNRemoveExcludedPoint
open Complex Set Filter Topology FTNNative FTNTwoInputPreview FTNCRRateTable
open FTNContinuationPDEAudit FTNInverseExtensionAudit FTNRealSliceData

noncomputable def filledInverse : ℂ → ℂ :=
  Function.update (fun z => (riemannZeta z)⁻¹) 1 0

theorem inverse_tends_zero_at_one :
    Tendsto (fun z => (riemannZeta z)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => z - 1) := by fun_prop
    have hh := hc.tendsto (1 : ℂ)
    rw [sub_self] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have h := (riemannZeta_residue_one.inv₀ (by norm_num : (1 : ℂ) ≠ 0)).mul ht
  have hh : Tendsto (fun z => ((z-1)*riemannZeta z)⁻¹*(z-1))
      (𝓝[≠] (1 : ℂ)) (𝓝 0) := by simpa using h
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hn, mul_one]

theorem filled_continuous_at_one : ContinuousAt filledInverse 1 :=
  continuousAt_update_same.mpr inverse_tends_zero_at_one

@[simp] theorem filled_at_one : filledInverse 1 = 0 := by
  classical
  simp [filledInverse]

theorem filled_eq_inverse {z : ℂ} (hz : z ≠ 1) :
    filledInverse z = (riemannZeta z)⁻¹ := by
  classical
  simp [filledInverse, hz]

def fullDomain : Set ℂ := {z : ℂ | (1 : ℝ)/2 < z.re}

theorem fullDomain_open : IsOpen fullDomain :=
  isOpen_lt continuous_const Complex.continuous_re

theorem filled_holomorphic_of_RH (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ filledInverse fullDomain := by
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (fullDomain_open.mem_nhds (by norm_num [fullDomain] : (1 : ℂ) ∈ fullDomain))).mp
  refine ⟨?_, filled_continuous_at_one⟩
  intro z hz
  have hd : DifferentiableAt ℂ (fun w => (riemannZeta w)⁻¹) z :=
    (differentiableAt_riemannZeta hz.2).inv
      (LittlewoodResults.zeroFreeAbove_half_of_RH hRH z hz.1 hz.2)
  have he : filledInverse =ᶠ[𝓝 z] (fun w => (riemannZeta w)⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hz.2] with w hw
    exact filled_eq_inverse hw
  exact (hd.congr_of_eventuallyEq he).differentiableWithinAt

theorem filled_matches_initial {x : ℝ} (hx : 1 < x) :
    filledInverse x = nativeTransform x := by
  have hz : (x : ℂ) ≠ 1 := by
    intro h
    have hh : x = 1 := by simpa using congrArg Complex.re h
    linarith
  rw [filled_eq_inverse hz]
  have hn := riemannZeta_ne_zero_of_one_lt_re (show 1 < (x : ℂ).re from hx)
  have hi := native_inverse_on_initial_domain (show 1 < (x : ℂ).re from hx)
  calc
    (riemannZeta x)⁻¹ = (riemannZeta x)⁻¹ * (riemannZeta x * nativeTransform x) := by
      rw [hi, mul_one]
    _ = nativeTransform x := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- The RH-equivalent condition on the entire half-plane, with a verified
zero value at the previously excluded input pair. Initial data is unchanged. -/
theorem RH_iff_full_continuation : RiemannHypothesis ↔
    ∃ G : Field, RespectsDistance G ∧ RealSliceData G ∧
      readField G 1 = 0 ∧
      ∀ z ∈ fullDomain, DifferentiableAt ℝ (readField G) z ∧
        RateTable (fderiv ℝ (readField G) z) := by
  constructor
  · intro hRH
    refine ⟨liftField filledInverse, lift_respects _, (slice_iff _).mpr ?_, ?_, ?_⟩
    · intro x hx
      rw [read_lift]
      exact filled_matches_initial (by linarith [hx.1])
    · rw [read_lift, filled_at_one]
    · intro z hz
      rw [read_lift]
      have hd := (filled_holomorphic_of_RH hRH).differentiableAt (fullDomain_open.mem_nhds hz)
      obtain ⟨hr, hc⟩ := differentiableAt_complex_iff_differentiableAt_real.mp hd
      exact ⟨hr, (rateTable_iff_CR _).mpr hc⟩
  · rintro ⟨G, hG, hm, _, hd⟩
    apply RH_iff_native_real_slice.mpr
    exact ⟨G, hG, hm, fun z hz => hd z hz.1⟩

end FTNRemoveExcludedPoint
#print axioms FTNRemoveExcludedPoint.inverse_tends_zero_at_one
#print axioms FTNRemoveExcludedPoint.RH_iff_full_continuation
