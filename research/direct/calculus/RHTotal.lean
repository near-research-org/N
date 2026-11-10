import FTN
import Calculus
import BirthTotal

/-!
# The failing theorem: the births' total

Stated with FTN's own names only: the tick `t` in continuous time, the births' height
(`N.birthHeight`, the power of ε equal to the births' product), and the total over continuous time
(`N.total`). No discount and no rate of decay appears.
-/

namespace N

/-- The births' total, in FTN's names. -/
theorem birthTotal_eq (t : ℝ) :
    BoomBust.Ab t = total (fun x : ℝ => birthHeight ⌊x⌋₊ - x) 1 t := by
  unfold BoomBust.Ab total
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [BoomBust.Eb]
  rw [birthHeight_eq_theta, ← Chebyshev.theta_eq_theta_coe_floor]

/-- **The births' total law.** The births' height minus the time, added up over continuous time
from 1 to `t`, stays within `C · t^(3/2)`. -/
def BirthTotalLaw : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → |total (fun x : ℝ => birthHeight ⌊x⌋₊ - x) 1 t| ≤ C * t ^ (3 / 2 : ℝ)

/-- **The births' total law gives the Riemann Hypothesis.** -/
theorem RH_of_birthTotalLaw (h : BirthTotalLaw) : RiemannHypothesis := by
  apply BoomBust.RH_of_birthTotal
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun t ht => by rw [birthTotal_eq]; exact hC t ht⟩

end N

/-- Unconditional RH. The failed goal is the births' total law. No hypothesis of RH or another open
conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthTotalLaw
  unfold N.BirthTotalLaw
  -- Missing: one constant C that bounds the births' total at every time.
  done

#print axioms N.RH_of_birthTotalLaw
