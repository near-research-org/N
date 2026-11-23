import ThetaLittlewood
import WalkToRH

/-! RH ⟺ the class (Mertens) walk bound, without the OAI import that `Results.lean` needs for the
unconditional 7/8 exponent. `Results.lean` builds on this file. -/

namespace LittlewoodResults

open NoPriors

def ZeroFreeAbove (θ : ℝ) : Prop :=
  ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0

theorem zeroFreeAbove_iff_classBound (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    ZeroFreeAbove θ ↔ ThetaBound θ M := by
  constructor
  · exact Littlewood.mertens_bound_of_zero_free hθ hθ1
  · exact no_zeros_right_of_classTheta (by linarith) hθ1

theorem zeroFreeAbove_half_of_RH (hRH : RiemannHypothesis) : ZeroFreeAbove (1 / 2) := by
  intro s hs hs1 hz
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre : s.re = -2 * ((n : ℝ) + 1) := by
      rw [hn]
      simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hre] at hs
    linarith
  have hline := hRH s hz htriv hs1
  linarith

theorem RH_iff_zeroFreeAbove_half : RiemannHypothesis ↔ ZeroFreeAbove (1 / 2) :=
  ⟨zeroFreeAbove_half_of_RH, rh_of_no_zeros_right⟩

theorem RH_iff_classBound : RiemannHypothesis ↔ EpsilonBound M :=
  RH_iff_zeroFreeAbove_half.trans
    (zeroFreeAbove_iff_classBound (1 / 2) (by norm_num) (by norm_num))

end LittlewoodResults
