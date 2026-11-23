import Zeta23.WeilEF.Main
import Zeta23.ExplicitFormula.Bridge
import Zeta23.GammaFacts.Complete

/-!
The actual-zeta analytic interface for the N-inspired spin-square question.

The existing Weil explicit formula supplies the identity, absolute convergence,
and a real prime-side integral. No explicit-formula hypothesis is assumed here.
Positivity remains a separate mathematical target; the off-line zero summand is
`h(gamma) * conj (h(conj gamma))`, not an absolute square.
-/

namespace NWeilBridge

open Complex MeasureTheory Set Zeta23
open scoped ComplexConjugate

noncomputable section

/-- The existing unconditional explicit formula applied to a convolution pair. -/
theorem pair_explicit_formula {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Summable (fun ρ : zetaZeroConfig.carrier => zetaZeroConfig.Wsummand f g ρ) ∧
      zetaZeroConfig.W f g = EF.literatureRHS (EF.weilTest f g) := by
  obtain ⟨hsum, heq⟩ := WeilEF.EF_lit_zetaZeroConfig (EF.weilTest f g)
    (EF.weilTest_contDiff hf hg.continuous hfc) (EF.weilTest_hasCompactSupport hfc hgc)
  have hterm :
      (fun ρ : zetaZeroConfig.carrier =>
        (zetaZeroConfig.mult ρ : ℂ) * paperFT (EF.weilTest f g) (gammaOf ρ)) =
      (fun ρ : zetaZeroConfig.carrier => zetaZeroConfig.Wsummand f g ρ) := by
    funext ρ
    rw [EF.paperFT_weilTest hf.continuous hg.continuous hfc hgc]
    simp only [ZeroConfig.Wsummand, mul_assoc]
  exact ⟨hterm ▸ hsum, by simpa only [ZeroConfig.W, hterm] using heq⟩

/-- The real prime-side quadratic expression, with all pole and Gamma terms retained. -/
def primeQuadratic (f : ℝ → ℂ) : ℝ :=
  (EF.literatureRHS (EF.weilTest f f)).re

/-- Equality with the real part of the sum over actual zeta zeros and their multiplicities. -/
theorem zero_prime_quadratic_eq {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (zetaZeroConfig.W f f).re = primeQuadratic f := by
  rw [(pair_explicit_formula hf hf hfc hfc).2]
  rfl

/-- The exact positivity target can be stated on either side of the explicit formula. -/
theorem zero_prime_nonneg_iff {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    0 ≤ (zetaZeroConfig.W f f).re ↔ 0 ≤ primeQuadratic f := by
  rw [zero_prime_quadratic_eq hf hfc]

/-- The same quadratic expression is a real integral on any admissible support window.
The factor `nuX` is not assumed nonnegative. -/
theorem square_real_integral {f : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hf : ContDiff ℝ 2 f) (hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2)) :
    zetaZeroConfig.W f f =
      ((∫ t : ℝ, ‖paperFT f t‖ ^ 2 * nuX (Real.exp L) t : ℝ) : ℂ) := by
  have hEF := EF.explicitFormulaPaper_of_lit zetaZeroConfig
    WeilEF.EF_lit_zetaZeroConfig gammaFacts L hL f f hf hf hfs hfs
  rw [hEF.2.2, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.mul_conj']
  push_cast
  rfl

/-- Reality holds without RH; compact support supplies an admissible window. -/
theorem square_im_zero {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (zetaZeroConfig.W f f).im = 0 := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let L : ℝ := 2 * (|R| + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2) := by
    intro x hx
    have hb : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
    have hR' : R ≤ |R| := le_abs_self R
    have hx' := abs_le.mp hb
    constructor <;> dsimp [L] <;> linarith
  rw [square_real_integral hL hf hfs]
  exact Complex.ofReal_im _

/-- The whole complex zero sum equals the real prime-side expression, not only its real part. -/
theorem square_eq_primeQuadratic {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    zetaZeroConfig.W f f = (primeQuadratic f : ℂ) := by
  apply Complex.ext
  · exact zero_prime_quadratic_eq hf hfc
  · simpa using square_im_zero hf hfc

#print axioms pair_explicit_formula
#print axioms zero_prime_quadratic_eq
#print axioms zero_prime_nonneg_iff
#print axioms square_real_integral
#print axioms square_im_zero
#print axioms square_eq_primeQuadratic

end
end NWeilBridge
