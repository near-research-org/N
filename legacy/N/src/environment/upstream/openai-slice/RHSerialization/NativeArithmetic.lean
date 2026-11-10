import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Finite construction witnesses for the established arithmetic operations.

This file defines explicit trees and their complex denotation. The constructors
are Lean proof data, not additional printed glyphs. No renderer is imposed for
an arbitrary complex input, a whole-expression power, or completion. Root and
power nodes retain their operands and use mathlib's principal complex power;
any positive-real specialization must retain its domain/branch justification.

The free input ranges over all complex numbers, independently of which closed
numbers can be spelled using finite prime-ring constructions. In particular,
it is never replaced with the fixed imaginary unit.
-/
namespace RHSerialization.Native

noncomputable section

/-- Only a prime label or the unit label is admitted as a primitive ring. -/
def RingLabel := { n : ℕ // n = 1 ∨ n.Prime }

def unitLabel : RingLabel := ⟨1, Or.inl rfl⟩
def twoLabel : RingLabel := ⟨2, Or.inr Nat.prime_two⟩

inductive Expr where
  | input : Expr
  | ring : RingLabel → Expr
  | click : Int → Expr → Expr
  | wind : Expr → Expr → Expr
  | spin : Expr → Expr → Expr
  | root : Expr → Expr → Expr
  | power : Expr → Expr → Expr

/-- Direction is stored in the signed click count. Root stores degree then
operand; power stores base then the entire exponent expression. -/
def Expr.eval (z : ℂ) : Expr → ℂ
  | .input => z
  | .ring r => (r.val : ℂ)
  | .click k operand => (k : ℂ) / operand.eval z
  | .wind a b => a.eval z + b.eval z
  | .spin a b => a.eval z * b.eval z
  | .root degree operand => operand.eval z ^ ((degree.eval z)⁻¹)
  | .power base exponent => base.eval z ^ exponent.eval z

/-- Conservative domain bookkeeping, separate from Lean's totalized division.
A completed expression must justify these conditions at every operation used. -/
def Expr.Defined (z : ℂ) : Expr → Prop
  | .input => True
  | .ring _ => True
  | .click _ operand => operand.Defined z ∧ operand.eval z ≠ 0
  | .wind a b => a.Defined z ∧ b.Defined z
  | .spin a b => a.Defined z ∧ b.Defined z
  | .root degree operand => degree.Defined z ∧ operand.Defined z ∧
      degree.eval z ≠ 0 ∧ operand.eval z ≠ 0
  | .power base exponent => base.Defined z ∧ exponent.Defined z ∧ base.eval z ≠ 0

def unit : Expr := .ring unitLabel
def zero : Expr := .click 0 unit

def windAll (xs : List Expr) : Expr := xs.foldr Expr.wind zero
def spinAll (xs : List Expr) : Expr := xs.foldr Expr.spin unit

theorem windAll_value (z : ℂ) (xs : List Expr) :
    (windAll xs).eval z = (xs.map (Expr.eval z)).sum := by
  induction xs with
  | nil => simp [windAll, zero, unit, Expr.eval, unitLabel]
  | cons a xs ih => simpa [windAll, Expr.eval] using congrArg (fun v => a.eval z + v) ih

theorem spinAll_value (z : ℂ) (xs : List Expr) :
    (spinAll xs).eval z = (xs.map (Expr.eval z)).prod := by
  induction xs with
  | nil => simp [spinAll, unit, Expr.eval, unitLabel]
  | cons a xs ih => simpa [spinAll, Expr.eval] using congrArg (fun v => a.eval z * v) ih

/-- The semantic variable is unrestricted: this is not quantification over
only the values of finitely representable closed native expressions. -/
theorem input_denotes_every_complex :
    Function.Surjective (fun z : ℂ => Expr.input.eval z) := by
  intro z
  exact ⟨z, rfl⟩

/-- One positive click on ring two is the scalar half in this context. -/
def half : Expr := .click 1 (.ring twoLabel)

theorem half_value (z : ℂ) : half.eval z = 1/2 := by
  simp [half, Expr.eval, twoLabel]

/-- Recovered factor, with reciprocal scope around the complete denominator. -/
def factorDenominator (p : RingLabel) : Expr :=
  .wind (.spin (.ring p) (.ring p)) (.click (-1) unit)

def factor (p : RingLabel) : Expr :=
  .wind (.click 1 unit) (.click 1 (factorDenominator p))

theorem factor_value (z : ℂ) (p : RingLabel)
    (h : (p.val : ℂ)^2-1 ≠ 0) :
    (factor p).eval z = (p.val : ℂ)^2 / ((p.val : ℂ)^2-1) := by
  have hv : 1 + 1 / ((p.val : ℂ)^2-1) =
      (p.val : ℂ)^2 / ((p.val : ℂ)^2-1) := by
    field_simp [h]
    ring
  simpa [factor, factorDenominator, unit, unitLabel, Expr.eval,
    pow_two, sub_eq_add_neg] using hv

/-- A negative-even-zero exclusion will be represented through the existing
operations, with its arbitrary natural index supplied by the outer construction. -/
def negativeDouble (operand : Expr) : Expr :=
  .spin (.click (-2) unit) operand

theorem negativeDouble_value (z : ℂ) (operand : Expr) :
    (negativeDouble operand).eval z = -2 * operand.eval z := by
  simp [negativeDouble, unit, unitLabel, Expr.eval]

#print axioms windAll_value
#print axioms spinAll_value
#print axioms input_denotes_every_complex
#print axioms factor_value

end
end RHSerialization.Native
