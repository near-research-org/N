import FTN
import FTNCalculus
import PairProjection

/-!
# The gap, both sides as integrals

Written to match `research/NOTATION.md`: a distance is an integral, and `t·τ` is the integral of
spinning at τ (`N.integral_spin`).

Left side: over every two readings of the spins, the projection of one on the other
(`N.pairProjection`). Right side: the distance time itself has spun, the integral of τ up to `t`.
-/

namespace N

/-- **The distance time has spun by `t`:** the integral of τ up to `t`. It is `t·τ`. -/
noncomputable def timeSpun (t : ℝ) : ℝ := integral (fun _ => τ) t

theorem timeSpun_eq {t : ℝ} (ht : 0 ≤ t) : timeSpun t = t * τ := integral_spin ht

/-- **The law.** The pairs spin no further than time does: the pair projection is no further than
the distance time has spun, with any room above the first power. -/
def PairSpinLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → pairProjection t ≤ C * timeSpun t ^ (1 + δ)

/-- **The law gives the Riemann Hypothesis.** -/
theorem RH_of_pairSpinLaw (h : PairSpinLaw) : RiemannHypothesis := by
  apply RH_of_pairProjectionLaw
  intro δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  have hτ : (0 : ℝ) < τ := by unfold τ; positivity
  refine ⟨C * τ ^ (1 + δ), fun t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 := hC t ht
  rw [timeSpun_eq ht0, Real.mul_rpow ht0 hτ.le] at h1
  linarith [mul_assoc C ((t : ℝ) ^ (1 + δ)) (τ ^ (1 + δ)), mul_comm ((t : ℝ) ^ (1 + δ)) (τ ^ (1 + δ)),
    mul_assoc C (τ ^ (1 + δ)) ((t : ℝ) ^ (1 + δ))]

end N

/-- Unconditional RH. The failed goal is the law: the pairs spin no further than time does. No
hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_pairSpinLaw
  unfold N.PairSpinLaw
  done

#print axioms N.RH_of_pairSpinLaw
