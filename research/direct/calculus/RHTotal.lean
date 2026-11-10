import FTN
import Calculus
import BirthTotal

/-!
# The failing theorem: the births' integral

Stated with FTN's own names only: the tick `t` in continuous time, the births' power
(`N.birthPower`, the power of ε equal to the births' product), and the total over continuous time
(`N.total`). No discount and no rate of decay appears.
-/

namespace N

/-- The births' integral, in FTN's names. -/
theorem birthIntegral_eq (t : ℝ) :
    BoomBust.Ab t = N.integral (fun x : ℝ => birthPower ⌊x⌋₊ - x) 1 t := by
  unfold BoomBust.Ab N.integral
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [BoomBust.Eb]
  rw [birthPower_eq_theta, ← Chebyshev.theta_eq_theta_coe_floor]

/-- **The births' integral law.** The births' power minus the time, added up over continuous time
from 1 to `t`, stays within `C · t^(3/2)`. -/
def BirthIntegralLaw : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → |N.integral (fun x : ℝ => birthPower ⌊x⌋₊ - x) 1 t| ≤ C * t ^ (3 / 2 : ℝ)

/-- **The births' integral law gives the Riemann Hypothesis.** -/
theorem RH_of_birthIntegralLaw (h : BirthIntegralLaw) : RiemannHypothesis := by
  apply BoomBust.RH_of_birthTotal
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun t ht => by rw [birthIntegral_eq]; exact hC t ht⟩

end N

/-- Unconditional RH. The failed goal is the births' integral law. No hypothesis of RH or another open
conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthIntegralLaw
  unfold N.BirthIntegralLaw
  -- Missing: one constant C that bounds the births' integral at every time.
  done

#print axioms N.RH_of_birthIntegralLaw
