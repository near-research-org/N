import FTN
import Mathlib.Computability.TuringMachine.Computable

/-!
P versus NP over finite binary words, using Mathlib's step-counted Turing
machines. All stack alphabets are required to be finite: arbitrary values
or oracle computations cannot be hidden in a single stack symbol.

These define the benchmark, not new laws of FTN. FTN currently describes an
autonomous clock history; a connection to programs, inputs and their costs
has not been constructed. Merely importing FTN is not such a connection.
-/
namespace Complexity

abbrev Word := List Bool
abbrev Language := Set Word

/-- A uniform polynomial-time program, with finite alphabets on every stack. -/
def PolytimeFunction {α β Γ Δ : Type} (input : α → List Γ) (output : β → List Δ)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime input output f,
    ∀ k, Finite (machine.tm.Γ k)

abbrev Polytime {α Γ : Type} (encoding : α → List Γ) (f : α → Bool) : Prop :=
  PolytimeFunction encoding Computability.encodeBool f

/-- Polynomial-time decision languages. -/
def InP (L : Language) : Prop :=
  ∃ decide : Word → Bool,
    Polytime id decide ∧ ∀ x, decide x = true ↔ x ∈ L

/-- Input and certificate use disjoint tags, so the encoding is unambiguous
and its length is exactly the sum of their lengths. -/
def certificateEncoding : Computability.Encoding (Word × Word) (Bool ⊕ Bool) :=
  Computability.encodingProd (Computability.encodingList Bool) (Computability.encodingList Bool)

theorem certificateEncoding_injective : Function.Injective certificateEncoding.encode :=
  certificateEncoding.encode_injective

theorem certificateEncoding_length (x w : Word) :
    (certificateEncoding.encode (x, w)).length = x.length + w.length := by
  simp [certificateEncoding, Computability.encodingProd, Computability.encodingList]

/-- Polynomial-size certificates checked by one uniform polynomial-time machine. -/
def InNP (L : Language) : Prop :=
  ∃ verify : Word × Word → Bool,
    Polytime certificateEncoding.encode verify ∧
    ∃ bound : Polynomial ℕ, ∀ x,
      x ∈ L ↔ ∃ certificate : Word,
        certificate.length ≤ bound.eval x.length ∧ verify (x, certificate) = true

def P : Set Language := {L | InP L}
def NP : Set Language := {L | InNP L}

/-- Uniform polynomial-time many-one reduction of decision languages. -/
def Reduces (L K : Language) : Prop :=
  ∃ f : Word → Word, PolytimeFunction id id f ∧ ∀ x, x ∈ L ↔ f x ∈ K

def NPComplete (L : Language) : Prop :=
  InNP L ∧ ∀ K : Language, InNP K → Reduces K L

end Complexity

#print axioms Complexity.certificateEncoding_injective
#print axioms Complexity.certificateEncoding_length
