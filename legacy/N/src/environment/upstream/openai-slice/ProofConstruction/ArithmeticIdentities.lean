import ProofConstruction.Evaluation

/-!
General symbolic arithmetic identities over the existing Expr tree.

Every identity proves definedness of both original expressions on D. Zero
multiplication does not erase invalid subexpressions, and division identities
retain all nonzero premises. These are checked Lean identities exposed through
the shared-value Equation interface, not new rules or catchalls in the finite
21-rule Arithmetic.Certificate system. No printed syntax is added.
-/
namespace ProofConstruction.ArithmeticIdentities
open RHSerialization.Native
open ProofConstruction.Arithmetic
open ProofConstruction.Evaluation

noncomputable section

/-- Negation is the existing spin by a negative unit click. -/
def negate (a : Expr) : Expr := .spin (.click (-1) unit) a

theorem zeroAbsorption {D : ℂ → Prop} (a : Expr) (defined : DefinedOn D a) :
    EquivalentOn D (.spin a zero) zero := by
  intro z hz
  refine ⟨⟨defined z hz, zero_defined D z hz⟩, zero_defined D z hz, ?_⟩
  simp [Expr.eval, zero_value]

theorem additiveInverseCancellation {D : ℂ → Prop} (a : Expr)
    (defined : DefinedOn D a) :
    EquivalentOn D (.wind a (negate a)) zero := by
  intro z hz
  refine ⟨⟨defined z hz, clicks_defined D (-1) z hz, defined z hz⟩,
    zero_defined D z hz, ?_⟩
  simp [negate, Expr.eval, unit_value, zero_value]

theorem clickFactorization {D : ℂ → Prop} (k : Int) (a : Expr)
    (defined : DefinedOn D a) (nonzero : NonzeroOn D a) :
    EquivalentOn D (.click k a) (.spin (.click k unit) (.click 1 a)) := by
  intro z hz
  refine ⟨⟨defined z hz, nonzero z hz⟩,
    ⟨clicks_defined D k z hz, defined z hz, nonzero z hz⟩, ?_⟩
  simp [Expr.eval, unit_value, div_eq_mul_inv]

theorem doubleReciprocal {D : ℂ → Prop} (a : Expr)
    (defined : DefinedOn D a) (nonzero : NonzeroOn D a) :
    EquivalentOn D (.click 1 (.click 1 a)) a := by
  intro z hz
  have hi : (Expr.click 1 a).eval z ≠ 0 := by
    simpa only [Expr.eval, Int.cast_one, one_div] using inv_ne_zero (nonzero z hz)
  refine ⟨⟨⟨defined z hz, nonzero z hz⟩, hi⟩, defined z hz, ?_⟩
  simp [Expr.eval, one_div]

/-- k*b + l*a, built from integer unit-clicks, spinning and winding. -/
def commonNumerator (k l : Int) (a b : Expr) : Expr :=
  .wind (.spin (.click k unit) b) (.spin (.click l unit) a)

/-- The whole numerator multiplied by the reciprocal of the whole denominator. -/
def commonDenominatorForm (k l : Int) (a b : Expr) : Expr :=
  .spin (commonNumerator k l a b) (.click 1 (.spin a b))

theorem commonDenominatorSum {D : ℂ → Prop} (k l : Int) (a b : Expr)
    (aDefined : DefinedOn D a) (bDefined : DefinedOn D b)
    (aNonzero : NonzeroOn D a) (bNonzero : NonzeroOn D b) :
    EquivalentOn D (.wind (.click k a) (.click l b)) (commonDenominatorForm k l a b) := by
  intro z hz
  have ha := aDefined z hz
  have hb := bDefined z hz
  have hna := aNonzero z hz
  have hnb := bNonzero z hz
  have hprod : (Expr.spin a b).eval z ≠ 0 := mul_ne_zero hna hnb
  refine ⟨⟨⟨ha, hna⟩, hb, hnb⟩,
    ⟨⟨⟨clicks_defined D k z hz, hb⟩, clicks_defined D l z hz, ha⟩,
      ⟨ha, hb⟩, hprod⟩, ?_⟩
  simp only [commonDenominatorForm, commonNumerator, Expr.eval, unit_value,
    div_one, Int.cast_one]
  field_simp [hna, hnb]

theorem zeroAbsorption_equation {D : ℂ → Prop} (a : Expr)
    (defined : DefinedOn D a) (z : ℂ) (hz : D z) :
    Equation z (.spin a zero) zero :=
  Equation.ofEquivalentOn (zeroAbsorption a defined) z hz

theorem additiveInverseCancellation_equation {D : ℂ → Prop} (a : Expr)
    (defined : DefinedOn D a) (z : ℂ) (hz : D z) :
    Equation z (.wind a (negate a)) zero :=
  Equation.ofEquivalentOn (additiveInverseCancellation a defined) z hz

theorem clickFactorization_equation {D : ℂ → Prop} (k : Int) (a : Expr)
    (defined : DefinedOn D a) (nonzero : NonzeroOn D a) (z : ℂ) (hz : D z) :
    Equation z (.click k a) (.spin (.click k unit) (.click 1 a)) :=
  Equation.ofEquivalentOn (clickFactorization k a defined nonzero) z hz

theorem doubleReciprocal_equation {D : ℂ → Prop} (a : Expr)
    (defined : DefinedOn D a) (nonzero : NonzeroOn D a) (z : ℂ) (hz : D z) :
    Equation z (.click 1 (.click 1 a)) a :=
  Equation.ofEquivalentOn (doubleReciprocal a defined nonzero) z hz

theorem commonDenominatorSum_equation {D : ℂ → Prop} (k l : Int) (a b : Expr)
    (aDefined : DefinedOn D a) (bDefined : DefinedOn D b)
    (aNonzero : NonzeroOn D a) (bNonzero : NonzeroOn D b) (z : ℂ) (hz : D z) :
    Equation z (.wind (.click k a) (.click l b)) (commonDenominatorForm k l a b) :=
  Equation.ofEquivalentOn (commonDenominatorSum k l a b aDefined bDefined aNonzero bNonzero) z hz

#print axioms zeroAbsorption
#print axioms additiveInverseCancellation
#print axioms clickFactorization
#print axioms doubleReciprocal
#print axioms commonDenominatorSum
#print axioms commonDenominatorSum_equation

end
end ProofConstruction.ArithmeticIdentities

