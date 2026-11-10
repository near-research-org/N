import ProofConstruction.AllSyntax
import ProofConstruction.Completion
import ProofConstruction.RationalNormalization
import ProofConstruction.PowerLaws
import RHSerialization.NativeDisplay

/-!
Integration checks for the unified construction language.

These examples use the generated derivations and actual convergence evidence.
They combine phase, arithmetic, roots, powers, and completion within one syntax;
they do not assert that the paired eta value is zero or prove RH. The arbitrary
complex input remains bound throughout, with each required domain stated.
-/
namespace ProofConstruction.FloorExamples
open RHSerialization RHSerialization.Native AllSyntax Filter
open scoped Topology
noncomputable section

def quarter : Term := .phase quarterClick

theorem quarter_derives (z : ℂ) : Derives z quarter Complex.I := by
  simpa only [quarter, quarter_phase] using
    Derives.phase (z := z) quarterClick quarterClick.denominator_pos

theorem quarter_spin_derives (z : ℂ) :
    Derives z (.spin quarter quarter) (-1) := by
  simpa only [Complex.I_mul_I] using Derives.spin (quarter_derives z) (quarter_derives z)

/-- Root zero uses the explicitly proved continuous extension, not totalized division. -/
theorem positive_root_zero_derives (z : ℂ) (n : ℕ) (hn : 0 < n) :
    Derives z (ofExpr (.root (factoredNatural n) RHSerialization.Native.zero)) 0 :=
  ofExpr_derivation (ZeroBoundary.positive_nat_root_zero z n hn)

def completedQuarter : Term := .completion (fun _ => quarter)
def nestedCompletedQuarter : Term := .completion (fun _ => completedQuarter)

theorem completedQuarter_derives (z : ℂ) : Derives z completedQuarter Complex.I :=
  .completion (fun _ => quarter_derives z) tendsto_const_nhds

theorem nestedCompletedQuarter_derives (z : ℂ) :
    Derives z nestedCompletedQuarter Complex.I :=
  .completion (fun _ => completedQuarter_derives z) tendsto_const_nhds

/-- A completed phase is an operand of ordinary arithmetic, with its proof retained. -/
theorem completedPhase_inside_arithmetic (z : ℂ) :
    Derives z (.wind (.spin nestedCompletedQuarter quarter) AllSyntax.unit) 0 := by
  have hs : Derives z (.spin nestedCompletedQuarter quarter) (-1) := by
    simpa only [Complex.I_mul_I] using
      Derives.spin (nestedCompletedQuarter_derives z) (quarter_derives z)
  simpa only [neg_add_cancel] using Derives.wind hs (AllSyntax.unit_derives z)

/-- The existing completed-expression witnesses embed as actual completion nodes. -/
def completedTerm {z : ℂ} (a : Completion.Completed z) : Term :=
  .completion (fun n => ofExpr (a.stages n))

theorem completed_derives {z : ℂ} (a : Completion.Completed z) :
    Derives z (completedTerm a) a.value :=
  .completion (fun n => legacy_derivation (a.stageProofs n)) a.converges

def etaCompletedTerm : Term :=
  .completion (fun n => ofExpr (etaPartial (primeStage n)))

/-- Every prime-indexed finite stage is derived, and its genuine limit is paired eta.
The input ranges over the whole right half-plane; no zero condition is assumed. -/
theorem eta_completed_derives (z : ℂ) (hz : 0 < z.re) :
    Derives z etaCompletedTerm (pairedEta z) :=
  completed_derives (Completion.pairedEtaCompletion z hz)

theorem eta_completion_meaning (z : ℂ) (hz : 0 < z.re) :
    Meaning z etaCompletedTerm (pairedEta z) := (eta_completed_derives z hz).sound

/-- General complex inputs, rather than one closed example, enter a checked power law. -/
theorem input_natural_power_equation (z : ℂ) (hz : z ≠ 0) (n : ℕ) :
    Equation z (ofExpr (.power .input (factoredNatural n)))
      (ofExpr (PowerLaws.repeatSpin .input n)) :=
  Equation.ofEquivalentOn
    (PowerLaws.natural_power_repeated (fun w : ℂ => w ≠ 0) .input n
      (fun _ _ => trivial) (fun _ hw => hw)) z hz

theorem half_plus_third_normalized_equation (z : ℂ) :
    Equation z (ofExpr RationalNormalization.Examples.halfPlusThird)
      (ofExpr (RationalNormalization.reify (5/6))) :=
  Equation.ofEvaluation (RationalNormalization.Examples.halfPlusThird_equation z)

def fiveSixths : Expr :=
  .click 5 (.spin (.ring twoLabel) (.ring RationalNormalization.Examples.threeLabel))

theorem fiveSixths_normalizes : RationalNormalization.normalize fiveSixths = some (5/6 : ℚ) := by
  norm_num [fiveSixths, RationalNormalization.normalize, twoLabel,
    RationalNormalization.Examples.threeLabel]

theorem half_plus_third_explicit_equation (z : ℂ) :
    Equation z (ofExpr RationalNormalization.Examples.halfPlusThird) (ofExpr fiveSixths) :=
  .common
    (legacy_derivation (RationalNormalization.normalize_sound
      RationalNormalization.Examples.halfPlusThird_syntax
      RationalNormalization.Examples.halfPlusThird_normalizes z))
    (legacy_derivation (RationalNormalization.normalize_sound
      (RationalNormalization.normalize_implies_rational fiveSixths_normalizes)
      fiveSixths_normalizes z))

/-- This text comes from the two retained rational syntax trees. No input text is used. -/
theorem rational_equation_text (inputText : String) :
    RationalNormalization.Examples.halfPlusThird.displayText inputText .action ++ " ≅ " ++
      fiveSixths.displayText inputText .action = "→1τ2→1τ3 ≅ →5τ2τ3" := rfl

theorem prime_stages_cofinal : Tendsto primeStage atTop atTop :=
  (Nat.nth_strictMono
    (Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime)).tendsto_atTop

/-- Merely selecting larger primes is not a finite complex completion.
This guards the stage binder against silently assigning a limit to bare p. -/
theorem prime_stages_have_no_finite_completion (z value : ℂ) :
    ¬ Derives z (.completion (fun n => naturalStage (primeStage n))) value := by
  intro h
  obtain ⟨values, hs, hlim⟩ := h.sound
  have hv : values = fun n => (primeStage n : ℂ) :=
    funext (fun n => meaning_unique z (naturalStage (primeStage n)) _ _ (hs n)
      (naturalStage_derives z (primeStage n)).sound)
  rw [hv] at hlim
  have hreal : Tendsto (fun n => (primeStage n : ℝ)) atTop (𝓝 value.re) := by
    simpa only [Function.comp_def, Complex.natCast_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hlim
  have htop : Tendsto (fun n => (primeStage n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      prime_stages_cofinal
  exact not_tendsto_atTop_of_tendsto_nhds hreal htop

#print axioms quarter_spin_derives
#print axioms positive_root_zero_derives
#print axioms nestedCompletedQuarter_derives
#print axioms completedPhase_inside_arithmetic
#print axioms completed_derives
#print axioms eta_completed_derives
#print axioms input_natural_power_equation
#print axioms half_plus_third_normalized_equation
#print axioms half_plus_third_explicit_equation
#print axioms rational_equation_text
#print axioms prime_stages_have_no_finite_completion

end
end ProofConstruction.FloorExamples
