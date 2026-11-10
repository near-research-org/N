import ProofConstruction.AllSyntax
import ProofConstruction.RationalNormalization
import Mathlib

/-!
An exact construction of the Montgomery–Taylor coefficient used in the
Anthropic zeta23 ChallengeDeps.lean definition `cMT` (accessed 2026-11-01).

No exponential or trigonometric constructor is added to the native language.
Exponential is a completion of finite Taylor polynomials; sine and cosine
are arithmetic combinations of those completions and the existing quarter
phase. All divisions carry nonzero proofs. The user’s earlier e construction
is neither changed nor used as an unproved identity.

The closed real formula below is identical to upstream's definition; an
adapter to that separately pinned project can therefore use definitional
equality. This file proves construction of the coefficient, not Theorem D.
-/
namespace Frontier.MontgomeryConstant
open ProofConstruction ProofConstruction.AllSyntax RHSerialization.Native Filter
open scoped Topology BigOperators
noncomputable section

def rational (z : ℂ) (q : ℚ) : Construction z :=
  ⟨ofExpr (RationalNormalization.reify q), q,
    legacy_derivation (RationalNormalization.reify_derives q z)⟩

def negate {z : ℂ} (a : Construction z) : Construction z := (rational z (-1)).spin a
def subtract {z : ℂ} (a b : Construction z) : Construction z := a.wind (negate b)

@[simp] theorem rational_value (z : ℂ) (q : ℚ) : (rational z q).value = (q : ℂ) := rfl
@[simp] theorem negate_value {z : ℂ} (a : Construction z) : (negate a).value = -a.value := by
  simp [negate, Construction.spin, rational]
@[simp] theorem subtract_value {z : ℂ} (a b : Construction z) :
    (subtract a b).value = a.value - b.value := by
  simp [subtract, Construction.wind, sub_eq_add_neg]

/-- Finite natural powers are repeated spins, valid also when the operand is zero. -/
def spinPower {z : ℂ} (a : Construction z) : ℕ → Construction z
  | 0 => rational z 1
  | n + 1 => (spinPower a n).spin a

@[simp] theorem spinPower_value {z : ℂ} (a : Construction z) (n : ℕ) :
    (spinPower a n).value = a.value ^ n := by
  induction n with
  | zero => simp [spinPower]
  | succ n ih => simp [spinPower, Construction.spin, ih, pow_succ]

def taylorTerm {z : ℂ} (a : Construction z) (n : ℕ) : Construction z :=
  (spinPower a n).spin (rational z (1 / (n.factorial : ℚ)))

@[simp] theorem taylorTerm_value {z : ℂ} (a : Construction z) (n : ℕ) :
    (taylorTerm a n).value = a.value ^ n / (n.factorial : ℂ) := by
  simp [taylorTerm, Construction.spin, div_eq_mul_inv]

def taylorStage {z : ℂ} (a : Construction z) : ℕ → Construction z
  | 0 => rational z 0
  | n + 1 => (taylorStage a n).wind (taylorTerm a n)

@[simp] theorem taylorStage_value {z : ℂ} (a : Construction z) (n : ℕ) :
    (taylorStage a n).value = ∑ k ∈ Finset.range n, a.value ^ k / (k.factorial : ℂ) := by
  induction n with
  | zero => simp [taylorStage]
  | succ n ih => simp [taylorStage, Construction.wind, ih, Finset.sum_range_succ]

theorem taylor_converges {z : ℂ} (a : Construction z) :
    Tendsto (fun n => (taylorStage a n).value) atTop (𝓝 (Complex.exp a.value)) := by
  have h : HasSum (fun n : ℕ => a.value ^ n / (n.factorial : ℂ))
      (Complex.exp a.value) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp a.value
  simpa only [taylorStage_value] using h.tendsto_sum_nat

def exponential {z : ℂ} (a : Construction z) : Construction z :=
  Construction.completion (taylorStage a) (Complex.exp a.value) (taylor_converges a)

@[simp] theorem exponential_value {z : ℂ} (a : Construction z) :
    (exponential a).value = Complex.exp a.value := rfl

def imaginaryUnit (z : ℂ) : Construction z :=
  ⟨.phase quarterClick, Complex.I, by
    simpa only [quarter_phase] using
      Derives.phase (z := z) quarterClick quarterClick.denominator_pos⟩

@[simp] theorem imaginaryUnit_value (z : ℂ) : (imaginaryUnit z).value = Complex.I := rfl

def sine {z : ℂ} (a : Construction z) : Construction z :=
  ((subtract (exponential ((negate a).spin (imaginaryUnit z)))
      (exponential (a.spin (imaginaryUnit z)))).spin (imaginaryUnit z)).spin (rational z (1/2))

def cosine {z : ℂ} (a : Construction z) : Construction z :=
  ((exponential (a.spin (imaginaryUnit z))).wind
    (exponential ((negate a).spin (imaginaryUnit z)))).spin (rational z (1/2))

@[simp] theorem sine_value {z : ℂ} (a : Construction z) :
    (sine a).value = Complex.sin a.value := by
  simp [sine, Construction.spin, Complex.sin, div_eq_mul_inv]

@[simp] theorem cosine_value {z : ℂ} (a : Construction z) :
    (cosine a).value = Complex.cos a.value := by
  simp [cosine, Construction.spin, Construction.wind, Complex.cos, div_eq_mul_inv]

def tangent {z : ℂ} (a : Construction z) (h : Complex.cos a.value ≠ 0) : Construction z :=
  (sine a).spin (Construction.click 1 (cosine a) (by simpa only [cosine_value] using h))

@[simp] theorem tangent_value {z : ℂ} (a : Construction z) (h : Complex.cos a.value ≠ 0) :
    (tangent a h).value = Complex.tan a.value := by
  simp [tangent, Construction.spin, Construction.click, Complex.tan, div_eq_mul_inv]

def rootTwo (z : ℂ) : Construction z :=
  ⟨ofExpr (.root (.ring twoLabel) (.ring twoLabel)), (Real.sqrt 2 : ℂ), by
    apply legacy_derivation
    have hd : (Expr.root (.ring twoLabel) (.ring twoLabel)).Defined z := by
      norm_num [Expr.Defined, Expr.eval, twoLabel]
    simpa only [native_rootTwo_value] using Evaluation.complete z _ hd⟩

@[simp] theorem rootTwo_value (z : ℂ) : (rootTwo z).value = (Real.sqrt 2 : ℂ) := rfl

def theta : ℝ := 1 / Real.sqrt 2

theorem rootTwo_pos : 0 < Real.sqrt 2 := by positivity
theorem theta_pos : 0 < theta := by unfold theta; positivity
theorem theta_lt_one : theta < 1 := by
  unfold theta
  exact (div_lt_one rootTwo_pos).mpr Real.one_lt_sqrt_two
theorem theta_lt_pi_half : theta < Real.pi / 2 := by
  have hp := Real.pi_gt_three
  linarith [theta_lt_one]
theorem theta_cos_pos : 0 < Real.cos theta :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [theta_pos, Real.pi_pos], theta_lt_pi_half⟩
theorem theta_tan_pos : 0 < Real.tan theta :=
  Real.tan_pos_of_pos_of_lt_pi_div_two theta_pos theta_lt_pi_half

def thetaConstruction (z : ℂ) : Construction z :=
  Construction.click 1 (rootTwo z) (by
    rw [rootTwo_value]
    exact Complex.ofReal_ne_zero.mpr rootTwo_pos.ne')

@[simp] theorem thetaConstruction_value (z : ℂ) :
    (thetaConstruction z).value = (theta : ℂ) := by
  simp [thetaConstruction, Construction.click, theta]

theorem thetaConstruction_cos_nonzero (z : ℂ) :
    Complex.cos (thetaConstruction z).value ≠ 0 := by
  rw [thetaConstruction_value, ← Complex.ofReal_cos]
  exact Complex.ofReal_ne_zero.mpr theta_cos_pos.ne'

def tanTheta (z : ℂ) : Construction z :=
  tangent (thetaConstruction z) (thetaConstruction_cos_nonzero z)

@[simp] theorem tanTheta_value (z : ℂ) : (tanTheta z).value = (Real.tan theta : ℂ) := by
  simp [tanTheta, ← Complex.ofReal_tan]

/-- The exact closed form appearing in upstream ChallengeDeps.lean. -/
def cMT : ℝ :=
  Real.sqrt 2 * Real.tan (1 / Real.sqrt 2) /
    (1 + 1 / Real.sqrt 2 * Real.tan (1 / Real.sqrt 2))

def coefficient : ℝ := 2 - 1 / cMT

theorem cMT_denominator_pos : 0 < 1 + theta * Real.tan theta := by
  have h := mul_pos theta_pos theta_tan_pos
  linarith

theorem cMT_pos : 0 < cMT :=
  div_pos (mul_pos rootTwo_pos theta_tan_pos) cMT_denominator_pos

def denominator (z : ℂ) : Construction z :=
  (rational z 1).wind ((thetaConstruction z).spin (tanTheta z))

@[simp] theorem denominator_value (z : ℂ) :
    (denominator z).value = ((1 + theta * Real.tan theta : ℝ) : ℂ) := by
  simp [denominator, Construction.wind, Construction.spin]

theorem denominator_nonzero (z : ℂ) : (denominator z).value ≠ 0 := by
  rw [denominator_value]
  exact Complex.ofReal_ne_zero.mpr cMT_denominator_pos.ne'

def cMTConstruction (z : ℂ) : Construction z :=
  ((rootTwo z).spin (tanTheta z)).spin
    (Construction.click 1 (denominator z) (denominator_nonzero z))

@[simp] theorem cMTConstruction_value (z : ℂ) : (cMTConstruction z).value = (cMT : ℂ) := by
  simp [cMTConstruction, Construction.spin, Construction.click, cMT, theta, div_eq_mul_inv]

theorem cMTConstruction_nonzero (z : ℂ) : (cMTConstruction z).value ≠ 0 := by
  rw [cMTConstruction_value]
  exact Complex.ofReal_ne_zero.mpr cMT_pos.ne'

def coefficientConstruction (z : ℂ) : Construction z :=
  subtract (rational z 2)
    (Construction.click 1 (cMTConstruction z) (cMTConstruction_nonzero z))

@[simp] theorem coefficientConstruction_value (z : ℂ) :
    (coefficientConstruction z).value = (coefficient : ℂ) := by
  simp [coefficientConstruction, Construction.click, coefficient]

theorem cMT_derives (z : ℂ) : Derives z (cMTConstruction z).term (cMT : ℂ) := by
  rw [← cMTConstruction_value z]
  exact (cMTConstruction z).proof

theorem coefficient_derives (z : ℂ) :
    Derives z (coefficientConstruction z).term ((2 - 1 / cMT : ℝ) : ℂ) := by
  change Derives z (coefficientConstruction z).term (coefficient : ℂ)
  rw [← coefficientConstruction_value z]
  exact (coefficientConstruction z).proof

theorem coefficient_meaning (z : ℂ) :
    Meaning z (coefficientConstruction z).term ((2 - 1 / cMT : ℝ) : ℂ) :=
  (coefficient_derives z).sound

#print axioms taylor_converges
#print axioms sine_value
#print axioms cosine_value
#print axioms tangent_value
#print axioms thetaConstruction_cos_nonzero
#print axioms cMT_pos
#print axioms cMT_derives
#print axioms coefficient_derives
#print axioms coefficient_meaning

end
end Frontier.MontgomeryConstant
