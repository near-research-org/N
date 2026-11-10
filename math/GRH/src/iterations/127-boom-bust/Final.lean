import Mellin

/-! **127: the boom-and-bust law closes the chain.** Under Pedro's law (the births follow the trend x
with booms and busts of size at most x^θ for every θ > 1/2): the identity Z·Φ + (s − 1)Z' − Z = 0 with
Φ(s) = s + s(s − 1)M(s) holds for Re s > 1 (from Σ Λ(n)n^{−s} = −ζ'/ζ), extends to Re s > 1/2 by the
identity theorem, so ζ has no zero there; the functional equation reflects this, so every zero is its
own mirror (Mathlib's `RiemannHypothesis`), and reflection positivity holds at every reach. -/

namespace N.BoomBust

open Complex Filter Topology
open scoped Real

noncomputable section

def Φ (s : ℂ) : ℂ := s + s * (s - 1) * M s

lemma deriv_Zf {s : ℂ} (hs : s ≠ 1) : deriv Zf s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
  have hev : Zf =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz using Zf_eq hz
  rw [hev.deriv_eq]
  have h := ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt
  rw [show (fun z => (z - 1) * riemannZeta z) = (fun z => id z - 1) * riemannZeta from rfl, h.deriv]
  simp

/-- The identity on Re s > 1. -/
lemma identity_right (hL : Law) {s : ℂ} (hs : 1 < s.re) :
    Zf s * Φ s + (s - 1) * deriv Zf s - Zf s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hL1 := LSeries_split hL hs
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at hL1
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hd : deriv riemannZeta s = -(riemannZeta s * (s / (s - 1) + s * M s)) := by
    field_simp at hL1 ⊢; linear_combination -hL1
  rw [Zf_eq hs1, deriv_Zf hs1, hd, Φ]
  field_simp
  ring

/-- **Pedro's law ⇒ ζ has no zero with real part above 1/2.** -/
theorem zeroFree_of_law (hL : Law) : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  set H : Set ℂ := {s | 1 / 2 < s.re}
  have hHo : IsOpen H := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hΦ : ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Φ s := by
    have hdiff : DifferentiableOn ℂ Φ H := fun s hs =>
      (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (M_differentiableAt hL hs))).differentiableWithinAt
    exact fun s hs => hdiff.analyticAt (hHo.mem_nhds hs)
  refine zeroFree_of_identity hΦ ?_
  -- extend the identity from Re s > 1 to Re s > 1/2
  set A : ℂ → ℂ := fun s => Zf s * Φ s + (s - 1) * deriv Zf s - Zf s
  have hAan : AnalyticOnNhd ℂ A H := by
    intro s hs
    have hZ : AnalyticAt ℂ Zf s := differentiable_Zf.analyticAt s
    have hZ' : AnalyticAt ℂ (deriv Zf) s := hZ.deriv
    exact ((hZ.mul (hΦ s hs)).add ((analyticAt_id.sub analyticAt_const).mul hZ')).sub hZ
  have hconv : Convex ℝ H := convex_halfSpace_re_gt (1 / 2)
  have hev : A =ᶠ[𝓝 2] 0 := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage (Set.Ioi 1) isOpen_Ioi).mem_nhds
      (show (2 : ℂ) ∈ Complex.re ⁻¹' Set.Ioi 1 by simp)] with s hs
    exact identity_right hL hs
  intro s hs
  exact hAan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected
    (show (2 : ℂ) ∈ H by simp [H]; norm_num) hev hs

/-- **Pedro's boom-and-bust law ⇒ every non-trivial zero is its own mirror.** -/
theorem RH_of_law (hL : Law) : RiemannHypothesis := RH_of_zeroFree (zeroFree_of_law hL)

#print axioms RH_of_law

end
end N.BoomBust
