import FTNTwoInputPreview
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Closed audit narrowing the initial data required by the PDE criterion.
No new surface syntax or theory law is introduced. Domain intervals and
analytic continuation remain explicit backend interpretation requirements. -/
namespace FTNRealSliceData
open Complex Set Filter Topology FTNNative FTNTwoInputPreview FTNCRRateTable
open FTNContinuationPDEAudit FTNInverseExtensionAudit
open scoped FTNSurfaceSyntax

/-- A short real segment determines an analytic function on the continuation
region. The segment is inside that region, not its boundary. -/
theorem analytic_eq_of_real_segment {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F continuationDomain)
    (hG : AnalyticOnNhd ℂ G continuationDomain)
    (hm : ∀ x : ℝ, x ∈ Ioo 2 3 → F x = G x) :
    EqOn F G continuationDomain := by
  apply hF.eqOn_of_preconnected_of_mem_closure hG
    (LowerLeg.isPreconnected_halfPlane_diff_one (by norm_num : (1:ℝ)/2 < 1))
    (show (2 : ℂ) ∈ continuationDomain by constructor <;> norm_num)
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝 (2 : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h3 : ∀ᶠ x in 𝓝[>] (2 : ℝ), x < 3 :=
    (eventually_lt_nhds (by norm_num : (2 : ℝ) < 3)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h3] with x hx hx3
  refine ⟨hm x ⟨hx, hx3⟩, ?_⟩
  intro he
  have hh : x = 2 := by simpa using congrArg Complex.re he
  exact (ne_of_gt (show (2 : ℝ) < x from hx)) hh

theorem RH_iff_real_segment : RiemannHypothesis ↔
    ∃ F : ℂ → ℂ,
      (∀ z ∈ continuationDomain, DifferentiableAt ℝ F z ∧
        RateTable (fderiv ℝ F z)) ∧
      ∀ x : ℝ, x ∈ Ioo 2 3 → F x = nativeTransform x := by
  constructor
  · intro h
    obtain ⟨F, hF, hm⟩ := RH_iff_rateTable_continuation.mp h
    exact ⟨F, hF, fun x hx => hm x (by simpa using (show (1:ℝ) < x by linarith [hx.1]))⟩
  · rintro ⟨F, hF, hm⟩
    have hd : DifferentiableOn ℂ F continuationDomain := by
      intro z hz
      exact (differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨(hF z hz).1, (rateTable_iff_CR _).mp (hF z hz).2⟩).differentiableWithinAt
    have hp : DifferentiableOn ℂ (fun z => riemannZeta z * F z) continuationDomain := by
      intro z hz
      exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt.mul (hd z hz)
    have he : EqOn (fun z => riemannZeta z * F z) (fun _ => 1) continuationDomain :=
      analytic_eq_of_real_segment (hp.analyticOnNhd domain_open) analyticOnNhd_const (by
        intro x hx
        rw [hm x hx]
        exact native_inverse_on_initial_domain (by simpa using (show (1:ℝ) < x by linarith [hx.1])))
    apply LowerLeg.riemannHypothesis_of_no_zeros_right
    intro z hz hz1 heq
    have hh := he (show z ∈ continuationDomain from ⟨hz, hz1⟩)
    simp [heq] at hh

/-- Only one nonzero output distance is needed on the real initial segment. -/
theorem transform_im_zero {x : ℝ} (hx : 1 < x) :
    (nativeTransform x).im = 0 := by
  have h := congrArg Complex.im (native_inverse_on_initial_domain
    (show 1 < (x : ℂ).re by simpa using hx))
  rw [Complex.mul_im, riemannZeta_im_eq_zero_of_one_lt hx] at h
  simp only [zero_mul, add_zero, Complex.one_im] at h
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (riemannZeta_re_pos_of_one_lt hx))

/-- Initial data in the accepted separate-power presentation. The second
input and second output are zero-distance expressions. The first output is
still the real integral from the existing transform, not an arbitrary value. -/
def RealSliceData (G : Field) : Prop :=
  ∀ x : ℝ, x ∈ Ioo 2 3 →
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).1 (ε^(((nativeTransform x).re)·τ)) ∧
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).2 (ε^(0·τ))

theorem slice_iff (G : Field) : RealSliceData G ↔
    ∀ x : ℝ, x ∈ Ioo 2 3 → readField G x = nativeTransform x := by
  constructor
  · intro h x hx
    have hh := h x hx
    apply Complex.ext
    · simpa [readField, DistanceEq, epsilon_amount] using hh.1
    · simpa [readField, DistanceEq, epsilon_amount, transform_im_zero (show (1:ℝ) < x by linarith [hx.1])] using hh.2
  · intro h x hx
    have hh := h x hx
    constructor
    · simpa [readField, DistanceEq, epsilon_amount] using congrArg Complex.re hh
    · simpa [readField, DistanceEq, epsilon_amount, transform_im_zero (show (1:ℝ) < x by linarith [hx.1])] using congrArg Complex.im hh

theorem RH_iff_native_real_slice : RiemannHypothesis ↔
    ∃ G : Field, RespectsDistance G ∧ RealSliceData G ∧
      ∀ z ∈ continuationDomain, DifferentiableAt ℝ (readField G) z ∧
        RateTable (fderiv ℝ (readField G) z) := by
  rw [RH_iff_real_segment]
  constructor
  · rintro ⟨F, hF, hm⟩
    refine ⟨liftField F, lift_respects F, (slice_iff _).mpr ?_, ?_⟩
    · simpa only [read_lift] using hm
    · simpa only [read_lift] using hF
  · rintro ⟨G, _, hm, hG⟩
    exact ⟨readField G, hG, (slice_iff G).mp hm⟩

end FTNRealSliceData
#print axioms FTNRealSliceData.RH_iff_native_real_slice
#print axioms FTNRealSliceData.transform_im_zero
