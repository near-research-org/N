import ComplexityTMProgram
import ComplexityTMTransfer

/-! Actual TM2 execution of arbitrary unary certificate lookup. The scanned
certificate prefix is restored before returning to formula evaluation. -/
namespace Complexity.SatTM
open Turing.TM2

def variableView (base : ∀ k, List (Alphabet k)) (input certificate saved : Word) :
    ∀ k, List (Alphabet k) :=
  Function.update (Function.update (Function.update base .parse input) .cert certificate) .restore saved

@[simp] theorem variableView_parse (base : ∀ k, List (Alphabet k)) (input certificate saved : Word) :
    variableView base input certificate saved .parse = input := by rfl
@[simp] theorem variableView_cert (base : ∀ k, List (Alphabet k)) (input certificate saved : Word) :
    variableView base input certificate saved .cert = certificate := by rfl
@[simp] theorem variableView_restore (base : ∀ k, List (Alphabet k)) (input certificate saved : Word) :
    variableView base input certificate saved .restore = saved := by rfl

@[simp] theorem variableView_update_parse (base : ∀ k, List (Alphabet k))
    (input certificate saved input' : Word) :
    Function.update (variableView base input certificate saved) .parse input' =
      variableView base input' certificate saved := by
  funext k; cases k <;> rfl
@[simp] theorem variableView_update_cert (base : ∀ k, List (Alphabet k))
    (input certificate saved certificate' : Word) :
    Function.update (variableView base input certificate saved) .cert certificate' =
      variableView base input certificate' saved := by
  funext k; cases k <;> rfl
@[simp] theorem variableView_update_restore (base : ∀ k, List (Alphabet k))
    (input certificate saved saved' : Word) :
    Function.update (variableView base input certificate saved) .restore saved' =
      variableView base input certificate saved' := by
  funext k; cases k <;> rfl

def lookupRegisters (r : Registers) (value : Bool) : Registers :=
  { r with bit := some false, value := value }

theorem index_zero_step (base : ∀ k, List (Alphabet k)) (r : Registers)
    (suffix certificate saved : Word) :
    step program ⟨some .readIndex, r, variableView base (false :: suffix) certificate saved⟩ =
      some ⟨some .restore, lookupRegisters r (certificate.head?.getD false),
        variableView base suffix certificate saved⟩ := by
  simp [step, program, stepAux, jump, lookupRegisters, List.head?, List.tail, Option.isSome, Option.getD]
  rfl

theorem index_empty_certificate_step (base : ∀ k, List (Alphabet k)) (r : Registers)
    (suffix saved : Word) :
    step program ⟨some .readIndex, r, variableView base (true :: suffix) [] saved⟩ =
      some ⟨some .readIndex, { r with bit := none }, variableView base suffix [] saved⟩ := by
  simp [step, program, stepAux, jump, List.head?, List.tail, Option.isSome, Option.getD]
  exact ⟨rfl, rfl⟩

theorem index_saved_step (base : ∀ k, List (Alphabet k)) (r : Registers)
    (suffix certificate saved : Word) (bit : Bool) :
    step program ⟨some .readIndex, r, variableView base (true :: suffix) (bit :: certificate) saved⟩ =
      some ⟨some .readIndex, { r with bit := some bit },
        variableView base suffix certificate (bit :: saved)⟩ := by
  have h := index_cons_step r (variableView base (true :: suffix) (bit :: certificate) saved)
    suffix bit certificate (by rfl) (by rfl)
  convert h using 1
  congr 1
  congr 1
  funext k; cases k <;> rfl

/-- Exactly i unary scan transitions plus the zero terminator. Exhausted
certificates keep scanning the index and correctly yield false. -/
def indexScanRun (base : ∀ k, List (Alphabet k)) (i : ℕ)
    (suffix certificate saved : Word) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .readIndex, r,
        variableView base (List.replicate i true ++ false :: suffix) certificate saved⟩
      (some ⟨some .restore, lookupRegisters r (certificate[i]?.getD false),
        variableView base suffix (certificate.drop i) ((certificate.take i).reverse ++ saved)⟩)
      (i + 1) := by
  induction i generalizing certificate saved r with
  | zero =>
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      simpa [flip, List.head?_eq_getElem?] using index_zero_step base r suffix certificate saved
  | succ i ih =>
      cases certificate with
      | nil =>
          have first : StateTransition.EvalsToInTime (step program)
              ⟨some .readIndex, r,
                variableView base (List.replicate (i+1) true ++ false :: suffix) [] saved⟩
              (some ⟨some .readIndex, { r with bit := none },
                variableView base (List.replicate i true ++ false :: suffix) [] saved⟩) 1 := by
            refine ⟨⟨1, ?_⟩, le_rfl⟩
            simpa [flip, List.replicate_succ] using
              index_empty_certificate_step base r (List.replicate i true ++ false :: suffix) saved
          have rest := ih [] saved { r with bit := none }
          have both := StateTransition.EvalsToInTime.trans (step program) 1 (i+1) _ _ _ first rest
          simpa [lookupRegisters, Nat.add_assoc] using both
      | cons bit certificate =>
          have first : StateTransition.EvalsToInTime (step program)
              ⟨some .readIndex, r,
                variableView base (List.replicate (i+1) true ++ false :: suffix) (bit :: certificate) saved⟩
              (some ⟨some .readIndex, { r with bit := some bit },
                variableView base (List.replicate i true ++ false :: suffix) certificate (bit :: saved)⟩) 1 := by
            refine ⟨⟨1, ?_⟩, le_rfl⟩
            simpa [flip, List.replicate_succ] using
              index_saved_step base r (List.replicate i true ++ false :: suffix) certificate saved bit
          have rest := ih certificate (bit :: saved) { r with bit := some bit }
          have both := StateTransition.EvalsToInTime.trans (step program) 1 (i+1) _ _ _ first rest
          simpa [lookupRegisters, List.reverse_cons, List.append_assoc, Nat.add_assoc] using both


@[simp] theorem variableView_as_transfer (base : ∀ k, List (Alphabet k))
    (suffix certificate saved : Word) :
    TMTransfer.stackView (Function.update base .parse suffix) .restore .cert saved certificate =
      variableView base suffix certificate saved := by
  funext k; cases k <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Actual restoration loop in the variable-lookup stack view. -/
def restoreVariableRun (base : ∀ k, List (Alphabet k))
    (suffix certificate saved : Word) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .restore, r, variableView base suffix certificate saved⟩
      (some ⟨some .returnValue, { r with bit := none },
        variableView base suffix (saved.reverse ++ certificate) []⟩)
      (saved.length + 1) := by
  have h := TMTransfer.run (Γ := Alphabet) (Λ := Label) (σ := Registers)
    Stack.restore Stack.cert (by decide) false (fun b : Bool => b) Registers.bit
    (fun (r : Registers) (b : Option Bool) => { r with bit := b })
    (fun _ _ => rfl) (fun _ _ _ => rfl) .restore .returnValue program
    (by
      simp [program, reverseLoop, TMTransfer.code, jump]
      funext r b; cases b <;> rfl)
    (Function.update base .parse suffix) saved certificate r
  have hm (xs : Word) : List.map (fun b : Alphabet Stack.restore => (b : Alphabet Stack.cert)) xs = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (List.cons a) ih
  simp only [variableView_as_transfer] at h
  convert h using 1
  congr 1
  congr 1
  funext k
  cases k <;> try rfl
  exact congrArg (fun xs : Word => xs ++ certificate) (hm saved.reverse).symm

def variableRegisters (r : Registers) (value : Bool) : Registers :=
  { r with bit := none, value := value }

/-- An arbitrary unary lookup and complete restoration take at most 2i+2
actual TM2 transitions. The certificate is preserved exactly, the parser
consumes only the index and terminator, and every unrelated stack is retained. -/
def variableRun (base : ∀ k, List (Alphabet k)) (i : ℕ)
    (suffix certificate : Word) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .readIndex, r,
        variableView base (List.replicate i true ++ false :: suffix) certificate []⟩
      (some ⟨some .returnValue, variableRegisters r (certificate[i]?.getD false),
        variableView base suffix certificate []⟩)
      (2 * i + 2) := by
  have scan := indexScanRun base i suffix certificate [] r
  simp only [List.append_nil] at scan
  have restore := restoreVariableRun base suffix (certificate.drop i)
    (certificate.take i).reverse (lookupRegisters r (certificate[i]?.getD false))
  have both := StateTransition.EvalsToInTime.trans (step program) (i+1)
    ((certificate.take i).reverse.length + 1) _ _ _ scan restore
  simp only [List.length_reverse, List.reverse_reverse, List.take_append_drop,
    lookupRegisters] at both
  refine { both with steps_le_m := both.steps_le_m.trans ?_ }
  have ht : (certificate.take i).length ≤ i := by
    simp only [List.length_take]
    exact Nat.min_le_left _ _
  omega

/-- Missing the zero terminator rejects immediately, preserving scratch for
the separately verified cleanup phases. -/
theorem index_missing_terminator_step (base : ∀ k, List (Alphabet k)) (r : Registers)
    (certificate saved : Word) :
    step program ⟨some .readIndex, r, variableView base [] certificate saved⟩ =
      some ⟨some .clearInput, { r with bit := none, value := false },
        variableView base [] certificate saved⟩ := by
  simp [step, program, stepAux, jump, reject, List.head?, List.tail, Option.isSome, Option.getD]
  exact ⟨rfl, rfl⟩

end Complexity.SatTM

#print axioms Complexity.SatTM.index_zero_step
#print axioms Complexity.SatTM.index_empty_certificate_step
#print axioms Complexity.SatTM.indexScanRun
#print axioms Complexity.SatTM.index_missing_terminator_step

#print axioms Complexity.SatTM.restoreVariableRun
#print axioms Complexity.SatTM.variableRun
