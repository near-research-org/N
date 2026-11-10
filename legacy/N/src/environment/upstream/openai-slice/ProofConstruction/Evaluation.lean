import ProofConstruction.Arithmetic

/-!
Rule-by-rule construction proofs for every existing expression constructor.

Derives is an independently specified evaluation relation: each rule retains
the exact operands of one AST constructor. It is not defined as an evaluation
equality, and has no constructor accepting an arbitrary asserted equality.
Soundness and completeness are proved by induction.

The domain is precisely the existing conservative Expr.Defined domain. In
particular roots use principal complex powers and require nonzero degree AND
operand, and powers require a nonzero base. This file does not expand those
conditions to every mathematically definable zero-base specialization.
-/
namespace ProofConstruction.Evaluation
open RHSerialization.Native
open ProofConstruction.Arithmetic

noncomputable section

/-- A finite construction derivation, with one fixed arbitrary complex input. -/
inductive Derives (z : ℂ) : Expr → ℂ → Prop where
  | input : Derives z .input z
  | ring (r : RingLabel) : Derives z (.ring r) (r.val : ℂ)
  | click (k : Int) {operand : Expr} {value : ℂ} :
      Derives z operand value → value ≠ 0 →
      Derives z (.click k operand) ((k : ℂ) / value)
  | wind {a b : Expr} {u v : ℂ} : Derives z a u → Derives z b v →
      Derives z (.wind a b) (u + v)
  | spin {a b : Expr} {u v : ℂ} : Derives z a u → Derives z b v →
      Derives z (.spin a b) (u * v)
  | root {degree operand : Expr} {d v : ℂ} :
      Derives z degree d → Derives z operand v → d ≠ 0 → v ≠ 0 →
      Derives z (.root degree operand) (v ^ d⁻¹)
  | power {base exponent : Expr} {b e : ℂ} :
      Derives z base b → Derives z exponent e → b ≠ 0 →
      Derives z (.power base exponent) (b ^ e)

/-- A construction proof certifies its value and every original domain obligation. -/
theorem Derives.sound {z : ℂ} {expression : Expr} {value : ℂ}
    (proof : Derives z expression value) :
    expression.Defined z ∧ expression.eval z = value := by
  induction proof with
  | input => exact ⟨trivial, rfl⟩
  | ring r => exact ⟨trivial, rfl⟩
  | click k _ nonzero ih =>
    refine ⟨⟨ih.1, ?_⟩, congrArg (fun v : ℂ => (k : ℂ)/v) ih.2⟩
    simpa only [ih.2] using nonzero
  | wind _ _ iha ihb =>
    exact ⟨⟨iha.1, ihb.1⟩, congrArg₂ (fun a b : ℂ => a+b) iha.2 ihb.2⟩
  | spin _ _ iha ihb =>
    exact ⟨⟨iha.1, ihb.1⟩, congrArg₂ (fun a b : ℂ => a*b) iha.2 ihb.2⟩
  | root _ _ degreeNonzero operandNonzero ihd iha =>
    refine ⟨⟨ihd.1, iha.1, ?_, ?_⟩,
      congrArg₂ (fun d v : ℂ => v ^ d⁻¹) ihd.2 iha.2⟩
    · simpa only [ihd.2] using degreeNonzero
    · simpa only [iha.2] using operandNonzero
  | power _ _ baseNonzero ihb ihe =>
    refine ⟨⟨ihb.1, ihe.1, ?_⟩, congrArg₂ (fun b e : ℂ => b ^ e) ihb.2 ihe.2⟩
    simpa only [ihb.2] using baseNonzero

/-- Every defined expression has a construction proof, for every constructor. -/
theorem complete (z : ℂ) (expression : Expr) :
    expression.Defined z → Derives z expression (expression.eval z) := by
  induction expression with
  | input => intro _; exact .input
  | ring r => intro _; exact .ring r
  | click k operand ih =>
    intro h
    exact .click k (ih h.1) h.2
  | wind a b iha ihb =>
    intro h
    exact .wind (iha h.1) (ihb h.2)
  | spin a b iha ihb =>
    intro h
    exact .spin (iha h.1) (ihb h.2)
  | root degree operand ihd iha =>
    intro h
    exact .root (ihd h.1) (iha h.2.1) h.2.2.1 h.2.2.2
  | power base exponent ihb ihe =>
    intro h
    exact .power (ihb h.1) (ihe h.2.1) h.2.2

theorem Derives.unique {z : ℂ} {expression : Expr} {a b : ℂ}
    (ha : Derives z expression a) (hb : Derives z expression b) : a = b :=
  ha.sound.2.symm.trans hb.sound.2

theorem exists_derivation_iff_defined (z : ℂ) (expression : Expr) :
    (∃ value, Derives z expression value) ↔ expression.Defined z :=
  ⟨fun ⟨_, proof⟩ => proof.sound.1, fun h => ⟨_, complete z expression h⟩⟩

/-- A construction stores the expression, resulting value, and finite derivation. -/
structure Construction (z : ℂ) where
  expression : Expr
  value : ℂ
  derivation : Derives z expression value

namespace Construction
variable {z : ℂ}

def input (z : ℂ) : Construction z := ⟨.input, z, .input⟩
def ring (z : ℂ) (r : RingLabel) : Construction z := ⟨.ring r, r.val, .ring r⟩

def click (k : Int) (operand : Construction z) (nonzero : operand.value ≠ 0) :
    Construction z :=
  ⟨.click k operand.expression, (k : ℂ) / operand.value,
    .click k operand.derivation nonzero⟩

def wind (a b : Construction z) : Construction z :=
  ⟨.wind a.expression b.expression, a.value + b.value, .wind a.derivation b.derivation⟩

def spin (a b : Construction z) : Construction z :=
  ⟨.spin a.expression b.expression, a.value * b.value, .spin a.derivation b.derivation⟩

def root (degree operand : Construction z)
    (degreeNonzero : degree.value ≠ 0) (operandNonzero : operand.value ≠ 0) :
    Construction z :=
  ⟨.root degree.expression operand.expression, operand.value ^ degree.value⁻¹,
    .root degree.derivation operand.derivation degreeNonzero operandNonzero⟩

def power (base exponent : Construction z) (baseNonzero : base.value ≠ 0) :
    Construction z :=
  ⟨.power base.expression exponent.expression, base.value ^ exponent.value,
    .power base.derivation exponent.derivation baseNonzero⟩

def ofDefined (expression : Expr) (defined : expression.Defined z) : Construction z :=
  ⟨expression, expression.eval z, complete z expression defined⟩

theorem defined (construction : Construction z) : construction.expression.Defined z :=
  construction.derivation.sound.1

theorem value_spec (construction : Construction z) :
    construction.expression.eval z = construction.value := construction.derivation.sound.2

end Construction

/-- One expression and its construction proof for every input in the stated domain.
The input is not replaced by a fixed constant or restricted to closed syntax. -/
structure Family (D : ℂ → Prop) where
  expression : Expr
  value : ℂ → ℂ
  derivation : ∀ z, D z → Derives z expression (value z)

namespace Family
variable {D : ℂ → Prop}

def input (D : ℂ → Prop) : Family D := ⟨.input, id, fun _ _ => .input⟩
def ring (D : ℂ → Prop) (r : RingLabel) : Family D :=
  ⟨.ring r, fun _ => r.val, fun _ _ => .ring r⟩

def click (k : Int) (operand : Family D)
    (nonzero : ∀ z, D z → operand.value z ≠ 0) : Family D :=
  ⟨.click k operand.expression, fun z => (k : ℂ) / operand.value z,
    fun z hz => .click k (operand.derivation z hz) (nonzero z hz)⟩

def wind (a b : Family D) : Family D :=
  ⟨.wind a.expression b.expression, fun z => a.value z + b.value z,
    fun z hz => .wind (a.derivation z hz) (b.derivation z hz)⟩

def spin (a b : Family D) : Family D :=
  ⟨.spin a.expression b.expression, fun z => a.value z * b.value z,
    fun z hz => .spin (a.derivation z hz) (b.derivation z hz)⟩

def root (degree operand : Family D)
    (degreeNonzero : ∀ z, D z → degree.value z ≠ 0)
    (operandNonzero : ∀ z, D z → operand.value z ≠ 0) : Family D :=
  ⟨.root degree.expression operand.expression, fun z => operand.value z ^ (degree.value z)⁻¹,
    fun z hz => .root (degree.derivation z hz) (operand.derivation z hz)
      (degreeNonzero z hz) (operandNonzero z hz)⟩

def power (base exponent : Family D)
    (baseNonzero : ∀ z, D z → base.value z ≠ 0) : Family D :=
  ⟨.power base.expression exponent.expression, fun z => base.value z ^ exponent.value z,
    fun z hz => .power (base.derivation z hz) (exponent.derivation z hz) (baseNonzero z hz)⟩

def ofDefined (D : ℂ → Prop) (expression : Expr) (defined : DefinedOn D expression) :
    Family D :=
  ⟨expression, fun z => expression.eval z, fun z hz => complete z expression (defined z hz)⟩

def atInput (family : Family D) (z : ℂ) (hz : D z) : Construction z :=
  ⟨family.expression, family.value z, family.derivation z hz⟩

theorem definedOn (family : Family D) : DefinedOn D family.expression :=
  fun z hz => (family.derivation z hz).sound.1

theorem value_spec (family : Family D) (z : ℂ) (hz : D z) :
    family.expression.eval z = family.value z := (family.derivation z hz).sound.2

theorem unique_on {a b : Family D} (sameExpression : a.expression = b.expression)
    (z : ℂ) (hz : D z) : a.value z = b.value z := by
  have ha := a.derivation z hz
  rw [sameExpression] at ha
  exact ha.unique (b.derivation z hz)

end Family

/-- Exact coverage of every defined syntax tree, uniformly over an arbitrary domain. -/
theorem complete_on (D : ℂ → Prop) (expression : Expr) :
    DefinedOn D expression ↔ ∀ z, D z → ∃ value, Derives z expression value :=
  ⟨fun h z hz => ⟨_, complete z expression (h z hz)⟩,
    fun h z hz => by
      obtain ⟨value, proof⟩ := h z hz
      exact proof.sound.1⟩

/-- An equation is proved by two constructions of one shared value. It does
not assert that arbitrary syntax pairs are equal or automatically decidable. -/
inductive Equation (z : ℂ) (a b : Expr) : Prop where
  | shared (value : ℂ) : Derives z a value → Derives z b value → Equation z a b

theorem Equation.ofDerivations {z : ℂ} {a b : Expr} {value : ℂ}
    (left : Derives z a value) (right : Derives z b value) : Equation z a b :=
  .shared value left right

theorem Equation.sound {z : ℂ} {a b : Expr} (proof : Equation z a b) :
    a.Defined z ∧ b.Defined z ∧ a.eval z = b.eval z := by
  cases proof with
  | shared value left right =>
    exact ⟨left.sound.1, right.sound.1, left.sound.2.trans right.sound.2.symm⟩

/-- This adapter requires actual Lean evidence of BOTH domains and the claimed
equality. It transports a checked evaluation derivation to the shared value.
It is not an automatic identity test and adds no rule to Arithmetic.Certificate. -/
theorem Equation.ofSemantic {z : ℂ} {a b : Expr}
    (leftDefined : a.Defined z) (rightDefined : b.Defined z)
    (equality : a.eval z = b.eval z) : Equation z a b := by
  refine .shared (a.eval z) (complete z a leftDefined) ?_
  simpa only [equality] using complete z b rightDefined

theorem equation_iff {z : ℂ} {a b : Expr} :
    Equation z a b ↔ a.Defined z ∧ b.Defined z ∧ a.eval z = b.eval z :=
  ⟨Equation.sound, fun h => Equation.ofSemantic h.1 h.2.1 h.2.2⟩

/-- Checked analytic or conditional identities can use this interface while
retaining the same explicit domain and complete operands on both sides. -/
theorem Equation.ofEquivalentOn {D : ℂ → Prop} {a b : Expr}
    (proof : EquivalentOn D a b) (z : ℂ) (hz : D z) : Equation z a b :=
  Equation.ofSemantic (proof z hz).1 (proof z hz).2.1 (proof z hz).2.2

/-- Every finite folding certificate yields a shared-value construction proof.
The converse to this finite-rule relation is deliberately not asserted. -/
theorem Equation.ofCertificate {D : ℂ → Prop} {a b : Expr}
    (proof : Certificate D a b) (z : ℂ) (hz : D z) : Equation z a b :=
  Equation.ofEquivalentOn proof.sound z hz

/-- Invalid division cannot acquire a construction proof through totalized evaluation. -/
theorem no_divisionByNull (z value : ℂ) : ¬ Derives z (.click 1 zero) value := by
  intro proof
  have hn := proof.sound.1.2
  exact hn (zero_value z)

/-- This records the existing conservative root-domain boundary explicitly. -/
theorem no_rootOfNull (z value : ℂ) :
    ¬ Derives z (.root (.ring twoLabel) zero) value := by
  intro proof
  have hn := proof.sound.1.2.2.2
  exact hn (zero_value z)

#print axioms Derives.sound
#print axioms complete
#print axioms Derives.unique
#print axioms complete_on
#print axioms Equation.sound
#print axioms Equation.ofSemantic
#print axioms Equation.ofCertificate
#print axioms no_divisionByNull
#print axioms no_rootOfNull

end
end ProofConstruction.Evaluation

