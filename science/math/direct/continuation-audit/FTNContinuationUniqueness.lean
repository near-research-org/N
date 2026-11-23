import FTNRateSpecifiedInitialData
import FTNContinuationStep

/-! Closed uniqueness audit for continuation. On a connected open common
range containing the initial segment's accumulation point, the accepted
rate relation and the specified initial data force agreement. Existence
of any extension is not assumed or proved by this uniqueness result.
-/
namespace FTNContinuationUniqueness
open Complex Set Filter Topology FTNNative FTNTwoInputPreview FTNCRRateTable
open FTNContinuationPDEAudit FTNRealSliceData FTNRateSpecifiedInitialData
open FTNReadLocationIntegral FTNContinuationStep
open scoped FTNSurfaceSyntax

def RegularOn (G : Field) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, DifferentiableAt ℝ (readField G) z ∧ RateTable (fderiv ℝ (readField G) z)

theorem analytic_of_regular {G : Field} {U : Set ℂ} (hU : IsOpen U)
    (hG : RegularOn G U) : AnalyticOnNhd ℂ (readField G) U := by
  have hd : DifferentiableOn ℂ (readField G) U := by
    intro z hz
    exact (differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨(hG z hz).1, (rateTable_iff_CR _).mp (hG z hz).2⟩).differentiableWithinAt
  exact hd.analyticOnNhd hU

theorem initial_data_unique_on {G H : Field} {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (h2 : (2 : ℂ) ∈ U)
    (hG : RegularOn G U) (hH : RegularOn H U)
    (dG : RealSliceData G) (dH : RealSliceData H) :
    EqOn (readField G) (readField H) U := by
  apply (analytic_of_regular hU hG).eqOn_of_preconnected_of_mem_closure
    (analytic_of_regular hU hH) hconn h2
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝 (2 : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h3 : ∀ᶠ x in 𝓝[>] (2 : ℝ), x < 3 :=
    (eventually_lt_nhds (by norm_num : (2 : ℝ) < 3)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h3] with x hx hx3
  refine ⟨((slice_iff G).mp dG x ⟨hx, hx3⟩).trans
    ((slice_iff H).mp dH x ⟨hx, hx3⟩).symm, ?_⟩
  intro he
  have hh : x = 2 := by simpa using congrArg Complex.re he
  exact (ne_of_gt (show (2 : ℝ) < x from hx)) hh

theorem rate_specified_unique_on {G H : Field} {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (h2 : (2 : ℂ) ∈ U)
    (hG : RegularOn G U) (hH : RegularOn H U)
    (dG : RateSpecifiedData G) (dH : RateSpecifiedData H) :
    EqOn (readField G) (readField H) U :=
  initial_data_unique_on hU hconn h2 hG hH
    ((reading_data_iff G).mp ((rate_specified_data_iff G).mp dG))
    ((reading_data_iff H).mp ((rate_specified_data_iff H).mp dH))

/-- For nested connected ranges, matching is a theorem, not an extra
condition one must separately guess when finding the next solution. -/
theorem nested_extension_agrees {G H : Field} {U V : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (h2 : (2 : ℂ) ∈ U)
    (hUV : U ⊆ V) (hG : RegularOn G U) (hH : RegularOn H V)
    (dG : RateSpecifiedData G) (dH : RateSpecifiedData H) :
    EqOn (readField G) (readField H) U :=
  rate_specified_unique_on hU hconn h2 hG (fun z hz => hH z (hUV hz)) dG dH

theorem join_regular_without_extra_matching {G H : Field} {U V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hconn : IsPreconnected (U ∩ V))
    (h2 : (2 : ℂ) ∈ U ∩ V)
    (hG : RegularOn G U) (hH : RegularOn H V)
    (dG : RateSpecifiedData G) (dH : RateSpecifiedData H) :
    RegularOn (join U G H) (U ∪ V) := by
  have hag := rate_specified_unique_on (hU.inter hV) hconn h2
    (fun z hz => hG z hz.1) (fun z hz => hH z hz.2) dG dH
  exact join_regular U V hU hV G H hG hH hag

/-- Directly in the separate-power input/output interface. -/
theorem output_distances_agree {G H : Field} {U : Set ℂ}
    (he : EqOn (readField G) (readField H) U) (t u : ℝ)
    (h : (⟨t, u⟩ : ℂ) ∈ U) :
    DistanceEq (G (ε^(t·τ)) (ε^(u·τ))).1 (H (ε^(t·τ)) (ε^(u·τ))).1 ∧
    DistanceEq (G (ε^(t·τ)) (ε^(u·τ))).2 (H (ε^(t·τ)) (ε^(u·τ))).2 := by
  have hh := he h
  exact ⟨congrArg Complex.re hh, congrArg Complex.im hh⟩

end FTNContinuationUniqueness
#print axioms FTNContinuationUniqueness.nested_extension_agrees
#print axioms FTNContinuationUniqueness.join_regular_without_extra_matching
#print axioms FTNContinuationUniqueness.output_distances_agree
