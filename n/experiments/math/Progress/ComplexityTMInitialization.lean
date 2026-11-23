import ComplexityTMChunks

set_option backward.isDefEq.respectTransparency false

/-! Initialization of the concrete SAT TM2 from the benchmark's tagged input:
separate both words, reverse the temporary tapes and enter formula parsing.
All bounds below count actual TM2 transitions. -/
namespace Complexity.SatTM
open Turing.TM2

def splitView (base : ∀ k, List (Alphabet k)) (input : List (Bool ⊕ Bool))
    (left right : Word) : ∀ k, List (Alphabet k) :=
  Function.update (Function.update (Function.update base .input input) .parseRev left) .certRev right

@[simp] theorem splitView_input (base : ∀ k, List (Alphabet k))
    (input : List (Bool ⊕ Bool)) (left right : Word) :
    splitView base input left right .input = input := by rfl
@[simp] theorem splitView_left (base : ∀ k, List (Alphabet k))
    (input : List (Bool ⊕ Bool)) (left right : Word) :
    splitView base input left right .parseRev = left := by rfl
@[simp] theorem splitView_right (base : ∀ k, List (Alphabet k))
    (input : List (Bool ⊕ Bool)) (left right : Word) :
    splitView base input left right .certRev = right := by rfl

@[simp] theorem splitView_update_input (base : ∀ k, List (Alphabet k))
    (input input' : List (Bool ⊕ Bool)) (left right : Word) :
    Function.update (splitView base input left right) .input input' =
      splitView base input' left right := by
  funext k; cases k <;> rfl
@[simp] theorem splitView_update_left (base : ∀ k, List (Alphabet k))
    (input : List (Bool ⊕ Bool)) (left right left' : Word) :
    Function.update (splitView base input left right) .parseRev left' =
      splitView base input left' right := by
  funext k; cases k <;> rfl
@[simp] theorem splitView_update_right (base : ∀ k, List (Alphabet k))
    (input : List (Bool ⊕ Bool)) (left right right' : Word) :
    Function.update (splitView base input left right) .certRev right' =
      splitView base input left right' := by
  funext k; cases k <;> rfl

theorem split_nil_step (base : ∀ k, List (Alphabet k)) (left right : Word) (r : Registers) :
    step program ⟨some .split, r, splitView base [] left right⟩ =
      some ⟨some .revParse, { r with tag := none }, splitView base [] left right⟩ := by
  simp [step, program, stepAux, jump, List.head?, List.tail, Option.isSome]

theorem split_left_view_step (base : ∀ k, List (Alphabet k))
    (tail : List (Bool ⊕ Bool)) (left right : Word) (r : Registers) (b : Bool) :
    step program ⟨some .split, r, splitView base (Sum.inl b :: tail) left right⟩ =
      some ⟨some .split, { r with tag := some (.inl b) }, splitView base tail (b :: left) right⟩ := by
  have h := split_input_step r (splitView base (Sum.inl b :: tail) left right) b tail rfl
  convert h using 1
  congr 1
  congr 1
  funext k; cases k <;> rfl

theorem split_right_view_step (base : ∀ k, List (Alphabet k))
    (tail : List (Bool ⊕ Bool)) (left right : Word) (r : Registers) (b : Bool) :
    step program ⟨some .split, r, splitView base (Sum.inr b :: tail) left right⟩ =
      some ⟨some .split, { r with tag := some (.inr b) }, splitView base tail left (b :: right)⟩ := by
  have h := split_certificate_step r (splitView base (Sum.inr b :: tail) left right) b tail rfl
  convert h using 1
  congr 1
  congr 1
  funext k; cases k <;> rfl

/-- All certificate tags are transferred before the empty-input phase switch. -/
def splitCertificateRun (base : ∀ k, List (Alphabet k)) (certificate left right : Word)
    (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .split, r, splitView base (certificate.map Sum.inr) left right⟩
      (some ⟨some .revParse, { r with tag := none },
        splitView base [] left (certificate.reverse ++ right)⟩)
      (certificate.length + 1) := by
  induction certificate generalizing right r with
  | nil =>
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      simpa [flip] using split_nil_step base left right r
  | cons b certificate ih =>
      have first : StateTransition.EvalsToInTime (step program)
          ⟨some .split, r, splitView base ((b :: certificate).map Sum.inr) left right⟩
          (some ⟨some .split, { r with tag := some (.inr b) },
            splitView base (certificate.map Sum.inr) left (b :: right)⟩) 1 := by
        refine ⟨⟨1, ?_⟩, le_rfl⟩
        simpa [flip] using split_right_view_step base (certificate.map Sum.inr) left right r b
      have rest := ih (b :: right) { r with tag := some (.inr b) }
      have both := StateTransition.EvalsToInTime.trans (step program) 1 (certificate.length+1)
        _ _ _ first rest
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using both

/-- Complete tagged-pair separation into reversed input and certificate tapes. -/
def splitPairRun (base : ∀ k, List (Alphabet k)) (word certificate left right : Word)
    (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .split, r, splitView base (word.map Sum.inl ++ certificate.map Sum.inr) left right⟩
      (some ⟨some .revParse, { r with tag := none },
        splitView base [] (word.reverse ++ left) (certificate.reverse ++ right)⟩)
      (word.length + certificate.length + 1) := by
  induction word generalizing left r with
  | nil => simpa using splitCertificateRun base certificate left right r
  | cons b word ih =>
      have first : StateTransition.EvalsToInTime (step program)
          ⟨some .split, r,
            splitView base ((b :: word).map Sum.inl ++ certificate.map Sum.inr) left right⟩
          (some ⟨some .split, { r with tag := some (.inl b) },
            splitView base (word.map Sum.inl ++ certificate.map Sum.inr) (b :: left) right⟩) 1 := by
        refine ⟨⟨1, ?_⟩, le_rfl⟩
        simpa [flip] using split_left_view_step base
          (word.map Sum.inl ++ certificate.map Sum.inr) left right r b
      have rest := ih (b :: left) { r with tag := some (.inl b) }
      have both := StateTransition.EvalsToInTime.trans (step program) 1
        (word.length+certificate.length+1) _ _ _ first rest
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using both


def emptyTapes : ∀ k, List (Alphabet k) := fun _ => []

def readyTapes (word certificate : Word) : ∀ k, List (Alphabet k)
  | .parse => word
  | .cert => certificate
  | _ => []

def preCertificateTapes (word reversedCertificate : Word) : ∀ k, List (Alphabet k)
  | .parse => word
  | .certRev => reversedCertificate
  | _ => []

theorem initialized_as_split (word certificate : Word) :
    Turing.initList machine (certificateEncoding.encode (word, certificate)) =
      ⟨some .split, initial,
        splitView emptyTapes (word.map Sum.inl ++ certificate.map Sum.inr) [] []⟩ := by
  unfold Turing.initList
  congr 1
  funext k; cases k <;> rfl

@[simp] theorem reverseParse_start_view (word certificate : Word) :
    TMTransfer.stackView (splitView emptyTapes [] word.reverse certificate.reverse)
      .parseRev .parse word.reverse [] =
      splitView emptyTapes [] word.reverse certificate.reverse := by
  funext k; cases k <;> rfl

@[simp] theorem reverseParse_end_view (word certificate : Word) :
    TMTransfer.stackView (splitView emptyTapes [] word.reverse certificate.reverse)
      .parseRev .parse [] word = preCertificateTapes word certificate.reverse := by
  funext k; cases k <;> rfl

@[simp] theorem reverseCert_start_view (word certificate : Word) :
    TMTransfer.stackView (preCertificateTapes word certificate.reverse)
      .certRev .cert certificate.reverse [] = preCertificateTapes word certificate.reverse := by
  funext k; cases k <;> rfl

@[simp] theorem reverseCert_end_view (word certificate : Word) :
    TMTransfer.stackView (preCertificateTapes word certificate.reverse)
      .certRev .cert [] certificate = readyTapes word certificate := by
  funext k; cases k <;> rfl

/-- From the benchmark's exact input encoding to the parser's ready state.
All auxiliary tapes are empty and the finite register is reset to initial. -/
def initializationRun (word certificate : Word) :
    StateTransition.EvalsToInTime (step program)
      (Turing.initList machine (certificateEncoding.encode (word, certificate)))
      (some ⟨some .readFirst, initial, readyTapes word certificate⟩)
      (2 * (word.length + certificate.length) + 3) := by
  have split := splitPairRun emptyTapes word certificate [] [] initial
  simp only [List.append_nil] at split
  have parsed := reverseParseRun
    (splitView emptyTapes [] word.reverse certificate.reverse) word.reverse [] initial
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
    reverseParse_start_view, reverseParse_end_view, putBit, initial] at parsed
  have cert := reverseCertRun (preCertificateTapes word certificate.reverse)
    certificate.reverse [] initial
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
    reverseCert_start_view, reverseCert_end_view, putBit, initial] at cert
  have parsed' : StateTransition.EvalsToInTime (step program)
      ⟨some .revParse, initial, splitView emptyTapes [] word.reverse certificate.reverse⟩
      (some ⟨some .revCert, initial, preCertificateTapes word certificate.reverse⟩)
      (word.length + 1) := by
    convert parsed using 1 <;> try rfl
    congr 1
    funext k; cases k <;> rfl
  have cert' : StateTransition.EvalsToInTime (step program)
      ⟨some .revCert, initial, preCertificateTapes word certificate.reverse⟩
      (some ⟨some .readFirst, initial, readyTapes word certificate⟩)
      (certificate.length + 1) := by
    convert cert using 1 <;> try rfl
    congr 1
    funext k; cases k <;> rfl
  have first := StateTransition.EvalsToInTime.trans (step program)
    (word.length + certificate.length + 1) (word.length + 1) _ _ _ split parsed'
  have both := StateTransition.EvalsToInTime.trans (step program)
    ((word.length + 1) + (word.length + certificate.length + 1))
    (certificate.length + 1) _ _ _ first cert'
  rw [initialized_as_split]
  convert both using 1 <;> omega

end Complexity.SatTM

#print axioms Complexity.SatTM.splitCertificateRun
#print axioms Complexity.SatTM.splitPairRun

#print axioms Complexity.SatTM.initialized_as_split
#print axioms Complexity.SatTM.initializationRun
