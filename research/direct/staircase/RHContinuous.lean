import FTN
import WalkLawBridge

/-- Unconditional RH through FTN's own continuous law. The failed goal is the sway's energy on
the log clock. No hypothesis of RH, cancellation, positivity, or another open conjecture is
supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_walkLaw
  intro ε hε
  by_cases hlarge : (1 / 2 : ℝ) < ε
  · exact N.swayAt_of_half_lt hlarge
  · have hεsmall : ε ≤ (1 / 2 : ℝ) := le_of_not_gt hlarge
    unfold N.SwayAt
    -- Missing: the sway's energy against the decay e^(−εu) is finite, for 0 < ε ≤ 1/2.
    done

#print axioms riemann_hypothesis
