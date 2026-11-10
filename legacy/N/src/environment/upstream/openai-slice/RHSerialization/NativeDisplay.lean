import RHSerialization.NativeConjecture
import RHSerialization.NativePhase

/-!
Contextual display of the proved construction.

The user-approved power order is the entire exponent action followed by its
base operand. An input spelling is supplied as a complete expression, without
introducing a new input glyph. This is a rendering of a retained typed tree;
the text is not claimed to determine that tree without its domain and scopes.

Arithmetic clicks remain fractional. Phase clicks have a separately tagged
display below, even when their glyphs coincide. Root displays are admitted
only with a literal prime/unit degree; a general degree is not certified here.
-/
namespace RHSerialization.Native
noncomputable section
open Filter
open scoped Topology

inductive DisplayContext where
  | action
  | operand
  deriving DecidableEq

inductive DisplayDomain where
  | fractionalArithmetic
  | complexPhase
  deriving DecidableEq

def ringText (r : RingLabel) : String := "τ" ++ toString r.val

def signedPrefix (k : Int) (omitUnitCount : Bool) : String :=
  (if k < 0 then "←" else "→") ++
    (if omitUnitCount && k.natAbs = 1 then "" else toString k.natAbs)

/-- The syntax tree decides which whole operand belongs to each action. -/
def Expr.displayText (inputText : String) (context : DisplayContext) : Expr → String
  | .input => inputText
  | .ring r => match context with
      | .operand => ringText r
      | .action => signedPrefix (r.val : Int) true ++ "τ1"
  | .click k operand =>
      let unitOperand := match operand with
        | .ring r => r.val == 1
        | _ => false
      if k == 0 && unitOperand then "≅"
      else signedPrefix k unitOperand ++ operand.displayText inputText .operand
  | .wind a b => a.displayText inputText .action ++ b.displayText inputText .action
  | .spin a b => a.displayText inputText context ++ b.displayText inputText context
  | .root degree operand =>
      "→" ++ degree.displayText inputText .operand ++ operand.displayText inputText .operand
  | .power base exponent =>
      exponent.displayText inputText .action ++ base.displayText inputText .operand

/-- No arbitrary-expression root degree spelling is certified by this file. -/
def Expr.DisplayAdmissible : Expr → Prop
  | .input => True
  | .ring _ => True
  | .click _ operand => operand.DisplayAdmissible
  | .wind a b => a.DisplayAdmissible ∧ b.DisplayAdmissible
  | .spin a b => a.DisplayAdmissible ∧ b.DisplayAdmissible
  | .root degree operand => (∃ r : RingLabel, degree = .ring r) ∧ operand.DisplayAdmissible
  | .power base exponent => base.DisplayAdmissible ∧ exponent.DisplayAdmissible

/-- An encoding contains the actual expression, its domain, and its display
context. Its spelling is computed from that expression, never supplied as an
unrelated string. The only external string is the bound whole input expression. -/
structure EncodedExpr where
  expression : Expr
  inputText : String
  context : DisplayContext
  admitted : expression.DisplayAdmissible

def EncodedExpr.domain (_ : EncodedExpr) : DisplayDomain := .fractionalArithmetic
def EncodedExpr.spelling (e : EncodedExpr) : String :=
  e.expression.displayText e.inputText e.context
def EncodedExpr.eval (e : EncodedExpr) (z : ℂ) : ℂ := e.expression.eval z

def encode (inputText : String) (e : Expr) (h : e.DisplayAdmissible)
    (context : DisplayContext := .action) : EncodedExpr := ⟨e, inputText, context, h⟩

theorem encode_value (inputText : String) (e : Expr) (h : e.DisplayAdmissible)
    (context : DisplayContext) (z : ℂ) :
    (encode inputText e h context).eval z = e.eval z := rfl

theorem unit_display (inputText : String) : unit.displayText inputText .action = "→τ1" := rfl
theorem half_display (inputText : String) : half.displayText inputText .action = "→1τ2" := rfl
theorem power_display (inputText : String) (base exponent : Expr) :
    (Expr.power base exponent).displayText inputText .action =
      exponent.displayText inputText .action ++ base.displayText inputText .operand := rfl
theorem rootTwo_display (inputText : String) :
    (Expr.root (.ring twoLabel) (.ring twoLabel)).displayText inputText .action = "→τ2τ2" := rfl

def RingClick.displayText (c : RingClick) : String :=
  signedPrefix c.count (c.denominator == 1) ++ String.join (c.rings.map ringText)

structure EncodedPhase where
  click : RingClick

def EncodedPhase.domain (_ : EncodedPhase) : DisplayDomain := .complexPhase
def EncodedPhase.spelling (e : EncodedPhase) : String := e.click.displayText
def EncodedPhase.eval (e : EncodedPhase) : ℂ := e.click.phase

def quarterPhaseDisplay : EncodedPhase := ⟨quarterClick⟩

theorem quarterPhase_display : quarterPhaseDisplay.spelling = "→1τ2τ2" := rfl
theorem quarterPhase_value : quarterPhaseDisplay.eval = Complex.I := quarter_phase

/-- This example uses the proved phase value for the bound input. It is not a
replacement of the arbitrary complex input in the general RH construction. -/
def powerTwoOnePlusI : EncodedExpr :=
  encode quarterPhaseDisplay.spelling
    (.power (.ring twoLabel) (.wind unit .input)) ⟨trivial, trivial, trivial⟩

theorem powerTwoOnePlusI_display : powerTwoOnePlusI.spelling = "→τ1→1τ2τ2τ2" := rfl

theorem powerTwoOnePlusI_value :
    powerTwoOnePlusI.eval quarterPhaseDisplay.eval = (2 : ℂ) ^ (1 + Complex.I) := by
  simp [powerTwoOnePlusI, encode, EncodedExpr.eval, Expr.eval, unit, unitLabel,
    twoLabel, quarterPhase_value]

theorem natural_displayAdmissible (n : ℕ) : (natural n).DisplayAdmissible := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih⟩

theorem etaPair_displayAdmissible (n : ℕ) : (etaPair n).DisplayAdmissible := by
  exact ⟨⟨natural_displayAdmissible _, trivial⟩, trivial,
    natural_displayAdmissible _, trivial⟩

theorem etaPartial_displayAdmissible (N : ℕ) : (etaPartial N).DisplayAdmissible := by
  have hw (xs : List Expr) (hx : ∀ x ∈ xs, x.DisplayAdmissible) :
      (windAll xs).DisplayAdmissible := by
    induction xs with
    | nil => trivial
    | cons a xs ih => exact ⟨hx a (by simp), ih (fun x h => hx x (by simp [h]))⟩
  apply hw
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  exact etaPair_displayAdmissible n

def displayedEtaPartial (inputText : String) (N : ℕ) : EncodedExpr :=
  encode inputText (etaPartial N) (etaPartial_displayAdmissible N)

theorem displayedEtaPartial_value (inputText : String) (N : ℕ) (z : ℂ) :
    (displayedEtaPartial inputText N).eval z = ∑ n ∈ Finset.range N, pairTerm z n :=
  etaPartial_value z N

def displayedZero (inputText : String) : EncodedExpr := encode inputText zero trivial
def displayedUnit (inputText : String) : EncodedExpr := encode inputText unit trivial
def displayedHalf (inputText : String) : EncodedExpr := encode inputText half trivial

/-- Recovered null spelling: the null value itself uses the isomorphism glyph.
This changes scalar display only, not the fractional or phase denotations. -/
theorem displayedZero_spelling (inputText : String) :
    (displayedZero inputText).spelling = "≅" := rfl

def cancellingThree : Expr := .wind (.click 3 unit) (.click (-3) unit)

theorem cancellingThree_spelling (inputText : String) :
    cancellingThree.displayText inputText .action = "→3τ1←3τ1" := rfl

theorem cancellingThree_null (inputText : String) (z : ℂ) :
    cancellingThree.eval z = (displayedZero inputText).eval z := by
  simp [cancellingThree, displayedZero, encode, EncodedExpr.eval,
    zero, unit, unitLabel, Expr.eval]

/-- The zero-completion relation refers to exactly the encoded finite objects
whose strings are displayed. The supplied spelling does not restrict z's domain. -/
def DisplayedPrimeNull (inputText : String) (z : ℂ) : Prop :=
  Tendsto (fun k : ℕ => (displayedEtaPartial inputText (primeStage k)).eval z)
    atTop (𝓝 ((displayedZero inputText).eval z))

def DisplayedRiemannHypothesis (inputSpelling : ℂ → String) : Prop :=
  ∀ z : ℂ, ((displayedZero (inputSpelling z)).eval z).re < z.re →
    z.re < ((displayedUnit (inputSpelling z)).eval z).re →
    DisplayedPrimeNull (inputSpelling z) z →
    z.re = ((displayedHalf (inputSpelling z)).eval z).re

/-- The displayed contextual construction and mathlib's full RH have the same
meaning. This theorem does not assert that a bare string can be parsed uniquely. -/
theorem displayedRiemannHypothesis_iff (inputSpelling : ℂ → String) :
    DisplayedRiemannHypothesis inputSpelling ↔ RiemannHypothesis := by
  exact nativeRiemannHypothesis_iff

#print axioms powerTwoOnePlusI_value
#print axioms displayedEtaPartial_value
#print axioms displayedRiemannHypothesis_iff

end
end RHSerialization.Native
