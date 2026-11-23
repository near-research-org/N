import NoZerosRight
import Reflect

/-! **The glyph walk bound implies Mathlib's `RiemannHypothesis`.**

Chain: direction walk bound (no priors, 045)
  → class walk bound (inverse stacking over see-through words, ClassBound)
  → no zeros of ζ right of 1/2 (Abel continuation of 1/ζ + identity theorem, NoZerosRight)
  → no nontrivial zeros off the line (functional equation s ↔ 1 − s, Reflect).

This is the easy direction of the classical equivalence. The converse
(RH ⇒ walk bound) is not proved here. -/

open NoPriors

/-- The class (Mertens) walk bound implies RH. -/
theorem classBound_implies_RH (h : EpsilonBound M) : RiemannHypothesis :=
  rh_of_no_zeros_right (no_zeros_right_of_classBound h)

/-- The direction (Liouville) walk bound implies RH. -/
theorem walkBound_implies_RH (h : EpsilonBound L) : RiemannHypothesis :=
  classBound_implies_RH (classBound_of_walkBound h)

/-- **No priors.** If for every level k some word C makes the unmatched leftover of
even against odd words fit inside C · (square scale) · (k-fold scale), then RH. -/
theorem noPriors_implies_RH
    (h : ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N : ℕ, leftover N ≤ C * Nat.sqrt N * root_k k N) :
    RiemannHypothesis :=
  walkBound_implies_RH (no_priors_iff_epsilon.mp h)

/-- Only repetition and composition: leftover^(2k) ≤ D · N^(k+1) for every k gives RH. -/
theorem powerForm_implies_RH
    (h : ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ, leftover N ^ (2 * k) ≤ D * N ^ (k + 1)) :
    RiemannHypothesis :=
  noPriors_implies_RH (no_priors_iff_power.mpr h)

/-- **The dictionary, glyph side → zeros.** If the direction walk has exponent θ
(1/2 ≤ θ < 1), every nontrivial zero of ζ lies in the strip 1 − θ ≤ Re s ≤ θ.
At θ = 1/2 the strip is the critical line: RH. -/
theorem walkTheta_confines_zeros {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) (h : ThetaBound θ L)
    (s : ℂ) (hz : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (hs1 : s ≠ 1) :
    1 - θ ≤ s.re ∧ s.re ≤ θ :=
  zeros_in_strip hθ (no_zeros_right_of_classTheta (by linarith) hθ1
    (classTheta_of_walkTheta hθ h)) s hz htriv hs1

#print axioms walkTheta_confines_zeros
#print axioms classBound_implies_RH
#print axioms walkBound_implies_RH
#print axioms noPriors_implies_RH
#print axioms powerForm_implies_RH
