prelude
import Theorems

set_option autoImplicit false

namespace NIR

universe u v

structure Theory where
  Statement : Type u
  Axiom : Type u
  axiomStatement : Axiom → Statement
  Rule : Type u
  Premise : Rule → Type u
  premiseStatement : (rule : Rule) → Premise rule → Statement
  conclusion : Rule → Statement

inductive Derivation (theory : Theory.{u}) : theory.Statement → Type u where
  | axioms (name : theory.Axiom) : Derivation theory (theory.axiomStatement name)
  | rule (name : theory.Rule)
      (premises : (p : theory.Premise name) → Derivation theory (theory.premiseStatement name p)) :
      Derivation theory (theory.conclusion name)

structure Interpretation (theory : Theory.{u}) where
  Meaning : theory.Statement → Sort v
  onAxiom : (name : theory.Axiom) → Meaning (theory.axiomStatement name)
  onRule : (name : theory.Rule) →
    ((p : theory.Premise name) → Meaning (theory.premiseStatement name p)) →
    Meaning (theory.conclusion name)

def Derivation.interpret {theory : Theory.{u}} (meaning : Interpretation.{u, v} theory) :
    {statement : theory.Statement} → Derivation theory statement → meaning.Meaning statement
  | _, .axioms name => meaning.onAxiom name
  | _, .rule name premises => meaning.onRule name (fun p => (premises p).interpret meaning)

structure Encoding (Statement Code : Type u) where
  encode : Statement → Code
  decode : Code → Statement
  roundtrip : ∀ statement, decode (encode statement) = statement

def Theory.compile (theory : Theory.{u}) {Code : Type u}
    (encoding : Encoding theory.Statement Code) : Theory.{u} where
  Statement := Code
  Axiom := theory.Axiom
  axiomStatement := fun name => encoding.encode (theory.axiomStatement name)
  Rule := theory.Rule
  Premise := theory.Premise
  premiseStatement := fun name p => encoding.encode (theory.premiseStatement name p)
  conclusion := fun name => encoding.encode (theory.conclusion name)

def Theory.fromAxiom (theory : Theory.{u}) (name : theory.Axiom) :
    Derivation theory (theory.axiomStatement name) :=
  @Derivation.axioms theory name

def Theory.applyRule (theory : Theory.{u}) (name : theory.Rule)
    (premises : (p : theory.Premise name) → Derivation theory (theory.premiseStatement name p)) :
    Derivation theory (theory.conclusion name) :=
  @Derivation.rule theory name premises

def Derivation.encode {theory : Theory.{u}} {Code : Type u}
    (encoding : Encoding theory.Statement Code) : {statement : theory.Statement} →
    Derivation theory statement → Derivation (theory.compile encoding) (encoding.encode statement)
  | _, .axioms name => (theory.compile encoding).fromAxiom name
  | _, .rule name premises => (theory.compile encoding).applyRule name (fun p => (premises p).encode encoding)

def Derivation.decode {theory : Theory.{u}} {Code : Type u}
    (encoding : Encoding theory.Statement Code) {code : Code}
    (proof : Derivation (theory.compile encoding) code) : Derivation theory (encoding.decode code) :=
  proof.interpret {
    Meaning := fun code => Derivation theory (encoding.decode code)
    onAxiom := fun name => by
      change Derivation theory (encoding.decode (encoding.encode (theory.axiomStatement name)))
      rw [encoding.roundtrip]
      exact @Derivation.axioms theory name
    onRule := fun name premises => by
      change Derivation theory (encoding.decode (encoding.encode (theory.conclusion name)))
      rw [encoding.roundtrip]
      exact @Derivation.rule theory name (fun p => by
        have result := premises p
        change Derivation theory (encoding.decode (encoding.encode (theory.premiseStatement name p))) at result
        rw [encoding.roundtrip] at result
        exact result) }

theorem encoding_preserves_and_reflects {theory : Theory.{u}} {Code : Type u}
    (encoding : Encoding theory.Statement Code) (statement : theory.Statement) :
    Nonempty (Derivation (theory.compile encoding) (encoding.encode statement)) ↔
      Nonempty (Derivation theory statement) := by
  constructor
  case mp =>
    intro proof
    cases proof with
    | intro proof =>
      have result := proof.decode encoding
      rw [encoding.roundtrip] at result
      exact ⟨result⟩
  case mpr =>
    intro proof
    cases proof with
    | intro proof => exact ⟨proof.encode encoding⟩

structure Construction where
  Carrier : Type u
  spin : FTM.Spin Carrier
  generated : FTM.Theorems spin

structure Bridge (theory : Theory.{u}) where
  left : theory.Statement → Construction.{u}
  right : theory.Statement → Construction.{u}
  onAxiom : (name : theory.Axiom) →
    FTM.Isomorphism (left (theory.axiomStatement name)).spin (right (theory.axiomStatement name)).spin
  onRule : (name : theory.Rule) →
    ((p : theory.Premise name) →
      FTM.Isomorphism (left (theory.premiseStatement name p)).spin
        (right (theory.premiseStatement name p)).spin) →
    FTM.Isomorphism (left (theory.conclusion name)).spin (right (theory.conclusion name)).spin

private def Bridge.interpret {theory : Theory.{u}} (bridge : Bridge theory)
    {statement : theory.Statement} (proof : Derivation theory statement) :
    FTM.Isomorphism (bridge.left statement).spin (bridge.right statement).spin :=
  proof.interpret {
    Meaning := fun statement => FTM.Isomorphism (bridge.left statement).spin (bridge.right statement).spin
    onAxiom := bridge.onAxiom
    onRule := bridge.onRule }

def Bridge.realize {theory : Theory.{u}} {Code : Type u} (bridge : Bridge theory)
    (encoding : Encoding theory.Statement Code) {code : Code}
    (construction : Derivation (theory.compile encoding) code) :
    FTM.Isomorphism (bridge.left (encoding.decode code)).spin (bridge.right (encoding.decode code)).spin :=
  bridge.interpret (construction.decode encoding)

def Bridge.Faithful {theory : Theory.{u}} (bridge : Bridge theory) : Prop :=
  ∀ statement, Nonempty (FTM.Isomorphism (bridge.left statement).spin (bridge.right statement).spin) →
    Nonempty (Derivation theory statement)

theorem Bridge.equivalence {theory : Theory.{u}} (bridge : Bridge theory)
    (faithful : bridge.Faithful) (statement : theory.Statement) :
    Nonempty (Derivation theory statement) ↔
      Nonempty (FTM.Isomorphism (bridge.left statement).spin (bridge.right statement).spin) := by
  constructor
  case mp =>
    intro proof
    cases proof with
    | intro proof => exact ⟨bridge.interpret proof⟩
  case mpr => exact faithful statement

end NIR
