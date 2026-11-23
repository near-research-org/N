import FTNCoefficientCalculus
import FTNRuleDistance
import ContinuousPhaseIntegral

/-!
Migration of the existing continuous phase construction to the confirmed
FTN coefficient convention. This preserves a proved mathematical construction;
it does not adopt its averaging or return-correction as new native operations.
The correction remains explicit. Agreement at sampled times alone does not
identify an uncorrected phase integral with the rule's accumulated amount.
-/

namespace FTNNative
open MeasureTheory
open scoped FTNSurfaceSyntax

noncomputable def originAverage (p : PrimeBase) (t : ℝ) : ℂ :=
  N.phaseMean p.val ((ε^(t·τ)).atPrime p).position

noncomputable def secondOriginAverage (p : PrimeBase) (t : ℝ) : ℂ :=
  N.phaseMean (p.val ^ 2) ((ε^((t / (p.val : ℝ))·τ)).atPrime p).position

noncomputable def phaseRule (p : PrimeBase) (t : ℝ) : ℂ :=
  1 - 2 * originAverage p t + secondOriginAverage p t

noncomputable def finitePhaseRule (R : ℕ) (t : ℝ) : ℂ :=
  ∏ p ∈ (N.births R).attach,
    phaseRule ⟨p.val, (N.mem_births.mp p.property).2⟩ t

theorem originAverage_eq_existing (p : PrimeBase) (t : ℝ) :
    originAverage p t = FTNExpressions.primeOriginKernel p t := by
  unfold originAverage FTNExpressions.primeOriginKernel
  rw [component_position]
  rfl

theorem secondOriginAverage_eq_existing (p : PrimeBase) (t : ℝ) :
    secondOriginAverage p t = FTNExpressions.secondLapKernel p t := by
  unfold secondOriginAverage FTNExpressions.secondLapKernel
  rw [component_position]
  rfl

theorem phaseRule_eq_existing (p : PrimeBase) (t : ℝ) :
    phaseRule p t = FTNExpressions.localFromPhases p t := by
  simp only [phaseRule, FTNExpressions.localFromPhases,
    originAverage_eq_existing, secondOriginAverage_eq_existing]

theorem finitePhaseRule_eq_existing (R : ℕ) :
    finitePhaseRule R = FTNExpressions.finiteFromPhases R := by
  funext t
  simp only [finitePhaseRule, FTNExpressions.finiteFromPhases, phaseRule_eq_existing]

theorem continuous_finitePhaseRule (R : ℕ) : Continuous (finitePhaseRule R) := by
  rw [finitePhaseRule_eq_existing]
  exact FTNExpressions.continuous_finiteFromPhases R

theorem finitePhaseRule_at_tick (R n : ℕ) (hn : 1 ≤ n) (hR : n ≤ R) :
    finitePhaseRule R n = (N.spin n : ℂ) := by
  rw [finitePhaseRule_eq_existing]
  exact FTNExpressions.finiteFromPhases_nat R n hn hR

/-- The existing exact integral construction, including its correction. -/
noncomputable def correctedPhaseRate (R : ℕ) (t : ℝ) : ℂ :=
  finitePhaseRule R t + (t - (⌊t⌋₊ : ℝ)) • deriv (finitePhaseRule R) t

theorem correctedPhaseRate_eq_existing (R : ℕ) :
    correctedPhaseRate R =
      ContinuousPhaseAudit.returnCorrected (FTNExpressions.finiteFromPhases R) := by
  unfold correctedPhaseRate ContinuousPhaseAudit.returnCorrected
    ContinuousPhaseAudit.epsilonRemainder
  rw [finitePhaseRule_eq_existing]

theorem integral_correctedPhaseRate (R n : ℕ) (hR : n ≤ R) :
    (∫ t in (0 : ℝ)..(n : ℝ), correctedPhaseRate R t) = (N.walk n : ℂ) := by
  rw [correctedPhaseRate_eq_existing]
  exact FTNExpressions.integral_returnCorrected_finiteFromPhases R n hR

/-- Read the integrated real component as an epsilon distance. This is an
internal construction, not a new spelling for the user's integral. -/
noncomputable def integratedPhaseDistance (R : ℕ) (t : ℝ) : Expression :=
  ε^(((∫ u in (0 : ℝ)..t, correctedPhaseRate R u).re)·τ)

/-- The accumulated coefficient is continuous throughout each finite interval,
not merely specified at the integer arguments of the original rule. -/
theorem continuousOn_integratedPhaseDistance (R n : ℕ) :
    ContinuousOn (fun t => (integratedPhaseDistance R t).epsilonAmount)
      (Set.uIcc (0 : ℝ) (n : ℝ)) := by
  unfold integratedPhaseDistance
  simp only [epsilon_amount]
  have hi : IntervalIntegrable (correctedPhaseRate R) volume 0 (n : ℝ) := by
    rw [correctedPhaseRate_eq_existing]
    exact ContinuousPhaseAudit.intervalIntegrable_returnCorrected
      ((FTNExpressions.contDiff_finiteFromPhases R).of_le (by norm_num)) n
  exact Complex.continuous_re.comp_continuousOn
    (intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc)

theorem integratedPhaseDistance_matches_rule (R n : ℕ) (hR : n ≤ R) :
    DistanceEq (integratedPhaseDistance R n) (ruleDistance n) := by
  unfold DistanceEq integratedPhaseDistance
  rw [epsilon_amount, integral_correctedPhaseRate R n hR, ruleDistance_eq_walk]
  simp

theorem integratedPhaseDistance_matches_RH (R n : ℕ) (hR : n ≤ R) :
    (integratedPhaseDistance R n).epsilonAmount ^ 2 = N.pairProjection n := by
  have h := integratedPhaseDistance_matches_rule R n hR
  change (integratedPhaseDistance R n).epsilonAmount =
    (ruleDistance n).epsilonAmount at h
  rw [h, ruleDistance_square_eq_pairProjection]

end FTNNative

#print axioms FTNNative.continuous_finitePhaseRule
#print axioms FTNNative.finitePhaseRule_at_tick
#print axioms FTNNative.integral_correctedPhaseRate
#print axioms FTNNative.integratedPhaseDistance_matches_rule
#print axioms FTNNative.integratedPhaseDistance_matches_RH
#print axioms FTNNative.continuousOn_integratedPhaseDistance
