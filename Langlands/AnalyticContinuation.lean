module

public import N
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.Convex

/-!
# What survives analytic continuation

A local observation determines an analytic function throughout a connected
domain. This is uniqueness of an extension whenever one exists.
-/

open Filter Complex
open scoped Topology ArithmeticFunction.zeta

namespace N.AnalyticContinuation

/-- Functions analytic near every point of the given domain. -/
public abbrev Analytic (domain : Set ℂ) :=
  {f : ℂ → ℂ // AnalyticOnNhd ℂ f domain}

/-- Observe only values inside the domain. -/
@[expose] public def restrict {domain : Set ℂ} (f : Analytic domain) (s : domain) :=
  f.val s

/-- Local agreement preserves every proposition about the full restriction. -/
public theorem observations {domain : Set ℂ} (connected : IsPreconnected domain)
    {base : ℂ} (inside : base ∈ domain) :
    ObservationRoundTrips (fun f g : Analytic domain ↦ f.val =ᶠ[𝓝 base] g.val) restrict :=
  ObservationRoundTrips.ofSound fun f g same ↦
    funext fun s ↦ f.property.eqOn_of_preconnected_of_eventuallyEq
      g.property connected inside same s.property

/-- Read a local identity anywhere in the connected domain. -/
public theorem read {domain : Set ℂ} (connected : IsPreconnected domain)
    {base : ℂ} (inside : base ∈ domain) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f domain) (hg : AnalyticOnNhd ℂ g domain)
    (same : f =ᶠ[𝓝 base] g) : Set.EqOn f g domain :=
  fun z hz ↦ congrFun ((observations connected inside).sound
    (lhs := ⟨f, hf⟩) (rhs := ⟨g, hg⟩) same) ⟨z, hz⟩

private theorem regularized {domain : Set ℂ} : AnalyticOnNhd ℂ riemannZeta₁ domain :=
  fun s _ ↦ differentiable_riemannZeta₁.analyticAt s

/-- Removing the pole at one lets the arithmetic values determine an entire function.
The original zeta function is recovered everywhere except at that pole. -/
public theorem zeta_unique {f : ℂ → ℂ} (entire : Differentiable ℂ f)
    (matchesSeries : ∀ s : ℂ, 1 < s.re →
      f s = (s - 1) * LSeries (fun n ↦ (ζ n : ℂ)) s) :
    f = riemannZeta₁ := by
  have same : f =ᶠ[𝓝 (2 : ℂ)] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    rw [matchesSeries s hs, ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
      riemannZeta_eq_inv_sub_mul ne, mul_inv_cancel_left₀ (sub_ne_zero.mpr ne)]
  exact funext fun s ↦ read isPreconnected_univ (Set.mem_univ 2)
    (fun z _ ↦ entire.analyticAt z) regularized same (Set.mem_univ s)

/-- An analytic candidate for the reciprocal carries its product identity from
the convergent region to any larger right half-plane where it is analytic. -/
public theorem inverse_identity {boundary : ℝ} (hb : boundary ≤ 1) {g : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ g {s | boundary < s.re})
    (inverse : ∀ s : ℂ, 1 < s.re → riemannZeta s * g s = 1) :
    ∀ s : ℂ, boundary < s.re → riemannZeta₁ s * g s = s - 1 := by
  have same : (fun s ↦ riemannZeta₁ s * g s) =ᶠ[𝓝 (2 : ℂ)] fun s ↦ s - 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    have inv := inverse s hs
    rw [riemannZeta_eq_inv_sub_mul ne, mul_assoc] at inv
    simpa [← mul_assoc, sub_ne_zero.mpr ne] using congrArg ((s - 1) * ·) inv
  have inside : (2 : ℂ) ∈ {s : ℂ | boundary < s.re} :=
    lt_of_le_of_lt hb (by norm_num : (1 : ℝ) < (2 : ℂ).re)
  exact fun _ hs ↦ read (convex_halfSpace_re_gt boundary).isPreconnected inside
    (regularized.mul analytic)
    (analyticOnNhd_id.sub analyticOnNhd_const) same hs

end N.AnalyticContinuation
