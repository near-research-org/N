import FTNRuleDistance
import FTNDistanceEquality
import RHBridge

/-! Backend candidate audit only; NOT new FTN surface syntax or a theory law.
The purpose is to separate an actual equality-based RH characterization from
renaming an order predicate. The Mellin transform and complex spectral domain
are explicit additional interpretation requirements; they are not adopted.
-/
namespace FTNInverseExtensionAudit
open FTNNative

/-- The existing bridge's transform, with its input read from the native
rule-distance coefficient. This is not a new integral surface operator. -/
noncomputable def nativeTransform (s : ℂ) : ℂ :=
  s * mellin (fun t : ℝ => ((ruleDistance ⌊t⌋₊).epsilonAmount : ℂ)) (-s)

theorem nativeTransform_eq_existing (s : ℂ) : nativeTransform s = LowerLeg.Fm s := by
  unfold nativeTransform LowerLeg.Fm
  congr 1
  congr 1
  funext t
  rw [ruleDistance_eq_walk, N.walk_eq_moebius]
  simp [LowerLeg.Mf, Int.cast_sum]

theorem native_inverse_on_initial_domain {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * nativeTransform s = 1 := by
  rw [nativeTransform_eq_existing]
  exact LowerLeg.zeta_mul_Fm_eq_one hs

private theorem no_zero_right_of_RH (h : RiemannHypothesis) {s : ℂ}
    (hs : 1/2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre : s.re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hre] at hs
    linarith
  have he := h s hz htriv hs1
  linarith

/-- Exact RH characterization by extension of the known inverse identity.
The extended function is not asserted to equal the raw Mellin integral where
that integral's convergence has not been established. -/
theorem RH_iff_inverse_extension : RiemannHypothesis ↔
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → F s = nativeTransform s) ∧
      (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s * F s = 1) := by
  constructor
  · intro hRH
    refine ⟨fun s => (riemannZeta s)⁻¹, ?_, ?_⟩
    · intro s hs
      have hz : riemannZeta s ≠ 0 := no_zero_right_of_RH hRH (by linarith) (by
        intro he; simp [he] at hs)
      have hi := native_inverse_on_initial_domain hs
      calc
        (riemannZeta s)⁻¹ = (riemannZeta s)⁻¹ * (riemannZeta s * nativeTransform s) := by
          rw [hi, mul_one]
        _ = nativeTransform s := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    · intro s hs hs1
      exact mul_inv_cancel₀ (no_zero_right_of_RH hRH hs hs1)
  · rintro ⟨F, _, hF⟩
    apply LowerLeg.riemannHypothesis_of_no_zeros_right
    intro s hs hs1 hz
    have hi := hF s hs hs1
    rw [hz, zero_mul] at hi
    exact zero_ne_one hi

open scoped FTNSurfaceSyntax

/-- The arithmetic of a complex inverse needs only two native distance
identities. The generation of z and w remains an explicit, separate issue. -/
theorem inverse_iff_two_distance_equalities (z w : ℂ) :
    z * w = 1 ↔
      DistanceEq (ε^((z.re*w.re - z.im*w.im)·τ)) (ε^(1·τ)) ∧
      DistanceEq (ε^((z.re*w.im + z.im*w.re)·τ)) (ε^(0·τ)) := by
  simp only [DistanceEq, epsilon_amount, Complex.ext_iff, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im]

/-- This is still a BACKEND proposal, not a completed native statement:
complex spectral arguments, zeta and nativeTransform are not FTN syntax. -/
theorem RH_iff_distance_inverse_extension : RiemannHypothesis ↔
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → F s = nativeTransform s) ∧
      (∀ s : ℂ, 1/2 < s.re → s ≠ 1 →
        DistanceEq
          (ε^(((riemannZeta s).re*(F s).re - (riemannZeta s).im*(F s).im)·τ))
          (ε^(1·τ)) ∧
        DistanceEq
          (ε^(((riemannZeta s).re*(F s).im + (riemannZeta s).im*(F s).re)·τ))
          (ε^(0·τ))) := by
  simp only [← inverse_iff_two_distance_equalities]
  exact RH_iff_inverse_extension

end FTNInverseExtensionAudit
#print axioms FTNInverseExtensionAudit.nativeTransform_eq_existing
#print axioms FTNInverseExtensionAudit.native_inverse_on_initial_domain
#print axioms FTNInverseExtensionAudit.RH_iff_inverse_extension

#print axioms FTNInverseExtensionAudit.RH_iff_distance_inverse_extension
