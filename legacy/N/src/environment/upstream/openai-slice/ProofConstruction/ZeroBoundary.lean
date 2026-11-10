import ProofConstruction.Evaluation
import RHSerialization.NativeNaturals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
A separate, explicit continuous extension at zero for principal powers.

No native syntax, evaluator, or legacy domain is changed. At a zero base we
admit exactly exponents with positive real part; mathlib proves joint
continuity of principal power there. Roots use the same condition on the
reciprocal degree. Thus positive natural powers and roots of zero acquire
construction proofs, while zero-to-zero, negative, and purely imaginary
exponents remain inadmissible. This is a mathematical domain extension to
the formalizer, not a claim that every totalized complex power is meaningful.

The independent seven-rule relation below retains all original subexpression
obligations, including nonzero division denominators.
-/
namespace ProofConstruction.ZeroBoundary
open RHSerialization.Native ProofConstruction.Arithmetic
noncomputable section

def PowerDomain (base exponent : ℂ) : Prop := base ≠ 0 ∨ 0 < exponent.re
def RootDomain (degree operand : ℂ) : Prop :=
  degree ≠ 0 ∧ PowerDomain operand degree⁻¹

/-- The added zero-base values are justified by joint continuity, rather than
by accepting every value of mathlib's totalized operation. -/
theorem continuous_at_zero_power {exponent : ℂ} (h : 0 < exponent.re) :
    ContinuousAt (fun p : ℂ × ℂ => p.1 ^ p.2) (0, exponent) :=
  Complex.continuousAt_cpow_zero_of_re_pos h

def ExtendedDefined (z : ℂ) : Expr → Prop
  | .input => True
  | .ring _ => True
  | .click _ operand => ExtendedDefined z operand ∧ operand.eval z ≠ 0
  | .wind a b => ExtendedDefined z a ∧ ExtendedDefined z b
  | .spin a b => ExtendedDefined z a ∧ ExtendedDefined z b
  | .root degree operand => ExtendedDefined z degree ∧ ExtendedDefined z operand ∧
      RootDomain (degree.eval z) (operand.eval z)
  | .power base exponent => ExtendedDefined z base ∧ ExtendedDefined z exponent ∧
      PowerDomain (base.eval z) (exponent.eval z)

/-- Every previously admissible construction retains its domain and value. -/
theorem legacy_defined {z : ℂ} {expression : Expr} (h : expression.Defined z) :
    ExtendedDefined z expression := by
  induction expression with
  | input => trivial
  | ring _ => trivial
  | click _ _ ih => exact ⟨ih h.1, h.2⟩
  | wind _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | spin _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | root _ _ ihd iha => exact ⟨ihd h.1, iha h.2.1, h.2.2.1, Or.inl h.2.2.2⟩
  | power _ _ ihb ihe => exact ⟨ihb h.1, ihe h.2.1, Or.inl h.2.2⟩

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
      Derives z degree d → Derives z operand v → RootDomain d v →
      Derives z (.root degree operand) (v ^ d⁻¹)
  | power {base exponent : Expr} {b e : ℂ} :
      Derives z base b → Derives z exponent e → PowerDomain b e →
      Derives z (.power base exponent) (b ^ e)

theorem Derives.sound {z : ℂ} {expression : Expr} {value : ℂ}
    (proof : Derives z expression value) :
    ExtendedDefined z expression ∧ expression.eval z = value := by
  induction proof with
  | input => exact ⟨trivial, rfl⟩
  | ring _ => exact ⟨trivial, rfl⟩
  | click k _ hn ih =>
    refine ⟨⟨ih.1, ?_⟩, congrArg (fun v : ℂ => (k : ℂ)/v) ih.2⟩
    simpa only [ih.2] using hn
  | wind _ _ iha ihb =>
    exact ⟨⟨iha.1, ihb.1⟩, congrArg₂ (fun a b : ℂ => a+b) iha.2 ihb.2⟩
  | spin _ _ iha ihb =>
    exact ⟨⟨iha.1, ihb.1⟩, congrArg₂ (fun a b : ℂ => a*b) iha.2 ihb.2⟩
  | root _ _ hd ihd iha =>
    refine ⟨⟨ihd.1, iha.1, ?_⟩, congrArg₂ (fun d v : ℂ => v ^ d⁻¹) ihd.2 iha.2⟩
    simpa only [ihd.2, iha.2] using hd
  | power _ _ hd ihb ihe =>
    refine ⟨⟨ihb.1, ihe.1, ?_⟩, congrArg₂ (fun b e : ℂ => b ^ e) ihb.2 ihe.2⟩
    simpa only [ihb.2, ihe.2] using hd

theorem complete (z : ℂ) (expression : Expr) :
    ExtendedDefined z expression → Derives z expression (expression.eval z) := by
  induction expression with
  | input => intro _; exact .input
  | ring r => intro _; exact .ring r
  | click k _ ih => intro h; exact .click k (ih h.1) h.2
  | wind _ _ iha ihb => intro h; exact .wind (iha h.1) (ihb h.2)
  | spin _ _ iha ihb => intro h; exact .spin (iha h.1) (ihb h.2)
  | root _ _ ihd iha => intro h; exact .root (ihd h.1) (iha h.2.1) h.2.2
  | power _ _ ihb ihe => intro h; exact .power (ihb h.1) (ihe h.2.1) h.2.2

theorem Derives.unique {z : ℂ} {expression : Expr} {a b : ℂ}
    (ha : Derives z expression a) (hb : Derives z expression b) : a = b :=
  ha.sound.2.symm.trans hb.sound.2

theorem exists_derivation_iff_extendedDefined (z : ℂ) (expression : Expr) :
    (∃ value, Derives z expression value) ↔ ExtendedDefined z expression :=
  ⟨fun ⟨_, h⟩ => h.sound.1, fun h => ⟨_, complete z expression h⟩⟩

theorem legacy_derivation {z : ℂ} {expression : Expr} {value : ℂ}
    (h : Evaluation.Derives z expression value) : Derives z expression value := by
  rw [← h.sound.2]
  exact complete z expression (legacy_defined h.sound.1)

theorem zero_defined (z : ℂ) : ExtendedDefined z zero :=
  legacy_defined (Arithmetic.zero_defined (fun _ => True) z trivial)

theorem zero_derivation (z : ℂ) : Derives z zero 0 := by
  simpa only [zero_value] using complete z zero (zero_defined z)

/-- At zero, the new condition is exact, not merely sufficient. -/
theorem zero_power_defined_iff (z : ℂ) (exponent : Expr) :
    ExtendedDefined z (.power zero exponent) ↔
      ExtendedDefined z exponent ∧ 0 < (exponent.eval z).re := by
  constructor
  · rintro ⟨_, he, hn | hp⟩
    · exact False.elim (hn (zero_value z))
    · exact ⟨he, hp⟩
  · rintro ⟨he, hp⟩
    exact ⟨zero_defined z, he, Or.inr hp⟩

theorem zero_to_positive_re (z : ℂ) (exponent : Expr)
    (he : ExtendedDefined z exponent) (hp : 0 < (exponent.eval z).re) :
    Derives z (.power zero exponent) 0 := by
  have hne : exponent.eval z ≠ 0 := ne_of_apply_ne Complex.re hp.ne'
  simpa only [Complex.zero_cpow hne] using
    Derives.power (zero_derivation z) (complete z exponent he) (Or.inr hp)

theorem root_zero_positive_inverse_re (z : ℂ) (degree : Expr)
    (hd : ExtendedDefined z degree) (hne : degree.eval z ≠ 0)
    (hp : 0 < ((degree.eval z)⁻¹).re) : Derives z (.root degree zero) 0 := by
  have hinv : (degree.eval z)⁻¹ ≠ 0 := inv_ne_zero hne
  simpa only [Complex.zero_cpow hinv] using
    Derives.root (complete z degree hd) (zero_derivation z) ⟨hne, Or.inr hp⟩

/-- Positive natural powers include zero while retaining prime-factor operands. -/
theorem zero_to_positive_nat (z : ℂ) (n : ℕ) (hn : 0 < n) :
    Derives z (.power zero (factoredNatural n)) 0 := by
  apply zero_to_positive_re z _ (legacy_defined (factoredNatural_defined z n))
  rw [factoredNatural_value]
  simpa using (Nat.cast_pos.mpr hn : (0 : ℝ) < n)

/-- Positive natural roots of zero are zero in the extended construction domain. -/
theorem positive_nat_root_zero (z : ℂ) (n : ℕ) (hn : 0 < n) :
    Derives z (.root (factoredNatural n) zero) 0 := by
  apply root_zero_positive_inverse_re z _ (legacy_defined (factoredNatural_defined z n))
  · rw [factoredNatural_value]
    exact_mod_cast hn.ne'
  · rw [factoredNatural_value]
    have hreal : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    simpa using hreal

theorem no_zero_power_nonpositive_re (z : ℂ) (exponent : Expr)
    (h : (exponent.eval z).re ≤ 0) (value : ℂ) :
    ¬ Derives z (.power zero exponent) value := by
  intro proof
  exact (not_lt_of_ge h) ((zero_power_defined_iff z exponent).1 proof.sound.1).2

theorem no_zero_to_zero (z value : ℂ) : ¬ Derives z (.power zero zero) value := by
  apply no_zero_power_nonpositive_re
  simp

theorem no_zero_to_negative_one (z value : ℂ) :
    ¬ Derives z (.power zero (.click (-1) unit)) value := by
  apply no_zero_power_nonpositive_re
  norm_num [Expr.eval, unit_value]

theorem no_zero_to_imaginary_unit (value : ℂ) :
    ¬ Derives Complex.I (.power zero .input) value := by
  apply no_zero_power_nonpositive_re
  simp [Expr.eval]

theorem no_zero_degree_root (z value : ℂ) (operand : Expr) :
    ¬ Derives z (.root zero operand) value := by
  intro proof
  exact proof.sound.1.2.2.1 (zero_value z)

/-- A zero outer factor still cannot erase an undefined division subtree. -/
theorem no_zero_times_division_by_zero (z value : ℂ) :
    ¬ Derives z (.spin zero (.click 1 zero)) value := by
  intro proof
  exact proof.sound.1.2.2 (zero_value z)

#print axioms continuous_at_zero_power
#print axioms legacy_defined
#print axioms Derives.sound
#print axioms complete
#print axioms Derives.unique
#print axioms legacy_derivation
#print axioms zero_to_positive_nat
#print axioms positive_nat_root_zero
#print axioms no_zero_to_zero
#print axioms no_zero_to_negative_one
#print axioms no_zero_to_imaginary_unit
#print axioms no_zero_times_division_by_zero

end
end ProofConstruction.ZeroBoundary
