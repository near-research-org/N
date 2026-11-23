import ComplexityGeneratorVariableProgram
import ComplexityGeneratorCopyEmit
import SAT

/-! An actual finite-alphabet serializer for the original unary variable
encoding. All phases are real TM2 transitions, with final cleanup and exact
output order. This supplies the address-emission primitive needed by the
full Cook–Levin generator; it does not assume that generator exists. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.VariableGeneratorTM
open Turing.TM2

/-- Every finite stack is shown explicitly in the execution invariant. -/
def tapes (counter scratch buffer output : Word) : Stack → Word
  | .counter => counter
  | .scratch => scratch
  | .buffer => buffer
  | .output => output

def empty : Stack → Word := tapes [] [] [] []

@[simp] theorem copy_view (xs saved output : Word) :
    GeneratorCopyEmit.stackView empty .counter .scratch .buffer xs saved output =
      tapes xs saved output [] := by
  funext k; cases k <;> rfl

@[simp] theorem restore_view (buffer saved counter : Word) :
    TMTransfer.stackView (tapes [] [] buffer []) .scratch .counter saved counter =
      tapes counter saved buffer [] := by
  funext k; cases k <;> rfl

@[simp] theorem reverse_view (buffer output : Word) :
    TMTransfer.stackView empty .buffer .output buffer output = tapes [] [] buffer output := by
  funext k; cases k <;> rfl

@[simp] theorem clear_view (xs buffer : Word) :
    Function.update (tapes [] [] buffer []) .counter xs = tapes xs [] buffer [] := by
  funext k; cases k <;> rfl

@[simp] theorem init_eq (xs : Word) :
    Turing.initList machine xs = ⟨some .start, none, tapes xs [] [] []⟩ := by
  unfold Turing.initList
  congr 1
  funext k; cases k <;> rfl

@[simp] theorem halt_eq (xs : Word) :
    Turing.haltList machine xs = ⟨none, none, tapes [] [] [] xs⟩ := by
  unfold Turing.haltList
  congr 1
  funext k; cases k <;> rfl

/-- Exactly one emitted unary bit per original counter cell. -/
def copyRun (xs : Word) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .copy, none, tapes xs [] [false, false] []⟩
      (some ⟨some .restore, none,
        tapes [] xs.reverse (List.replicate xs.length true ++ [false, false]) []⟩)
      (xs.length + 1) := by
  have raw := GeneratorCopyEmit.copyRun (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .counter .scratch .buffer (by decide) (by decide) (by decide) false
    (Equiv.refl Bool) (fun _ => true) id (fun _ b => b)
    (fun _ _ => rfl) (fun _ _ _ => rfl) .copy .restore program (by rfl)
    empty xs [] [false, false] none
  simpa [List.map_const] using raw

/-- The original counter is restored before the caller continues emitting. -/
def restoreRun (xs buffer : Word) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .restore, none, tapes [] xs.reverse buffer []⟩
      (some ⟨some .suffix, none, tapes xs [] buffer []⟩)
      (xs.length + 1) := by
  have raw := TMTransfer.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .scratch .counter (by decide) false id id (fun _ b => b)
    (fun _ _ => rfl) (fun _ _ _ => rfl) .restore .suffix program (by rfl)
    (tapes [] [] buffer []) xs.reverse [] none
  simpa using raw

/-- The preserved counter is explicitly cleared for the original haltList convention. -/
def clearRun (xs buffer : Word) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clear, none, tapes xs [] buffer []⟩
      (some ⟨some .reverse, none, tapes [] [] buffer []⟩)
      (xs.length + 1) := by
  have raw := TMClear.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .counter id (fun _ b => b) (fun _ _ => rfl) (fun _ _ _ => rfl)
    .clear .reverse program (by rfl) (tapes [] [] buffer []) xs none
  simpa using raw

/-- Reverse the complete emitted buffer once into the genuine output stack. -/
def reverseRun (buffer : Word) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .reverse, none, tapes [] [] buffer []⟩
      (some ⟨some .finish, none, tapes [] [] [] buffer.reverse⟩)
      (buffer.length + 1) := by
  have raw := TMTransfer.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .buffer .output (by decide) false id id (fun _ b => b)
    (fun _ _ => rfl) (fun _ _ _ => rfl) .reverse .finish program (by rfl)
    empty buffer [] none
  simpa using raw

/-- Complete cleaned execution on arbitrary input bits. Their number is the
index; no unbounded value is stored in the finite register. -/
def run (xs : Word) : Turing.TM2OutputsInTime machine xs
    (some (Formula.var xs.length).encode) (4 * xs.length + 10) := by
  let middle := List.replicate xs.length true ++ [false, false]
  let buffer := false :: middle
  have first : StateTransition.EvalsToInTime (step program)
      ⟨some .start, none, tapes xs [] [] []⟩
      (some ⟨some .copy, none, tapes xs [] [false, false] []⟩) 1 := by
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    change step program ⟨some .start, none, tapes xs [] [] []⟩ = _
    convert start_step none (tapes xs [] [] []) using 1
    congr 1
    congr 1
    funext k; cases k <;> rfl
  have copied := copyRun xs
  have restored := restoreRun xs middle
  have suffix : StateTransition.EvalsToInTime (step program)
      ⟨some .suffix, none, tapes xs [] middle []⟩
      (some ⟨some .clear, none, tapes xs [] buffer []⟩) 1 := by
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    change step program ⟨some .suffix, none, tapes xs [] middle []⟩ = _
    convert suffix_step none (tapes xs [] middle []) using 1
    congr 1
    congr 1
    funext k; cases k <;> rfl
  have cleared := clearRun xs buffer
  have reversed := reverseRun buffer
  have finished : StateTransition.EvalsToInTime (step program)
      ⟨some .finish, none, tapes [] [] [] buffer.reverse⟩
      (some ⟨none, none, tapes [] [] [] buffer.reverse⟩) 1 := by
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    exact finish_step _ _
  have h2 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ first copied
  have h3 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ h2 restored
  have h4 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ h3 suffix
  have h5 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ h4 cleared
  have h6 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ h5 reversed
  have h7 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ h6 finished
  have hword : buffer.reverse = (Formula.var xs.length).encode := by
    simp [buffer, middle, Formula.encode, List.reverse_append, List.append_assoc]
  have finalRun : StateTransition.EvalsToInTime (step program)
      ⟨some .start, none, tapes xs [] [] []⟩
      (some ⟨none, none, tapes [] [] [] buffer.reverse⟩) (4 * xs.length + 10) := by
    convert h7 using 1
    simp only [buffer, middle, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil]
    omega
  change StateTransition.EvalsToInTime (step program) (Turing.initList machine xs)
    (some (Turing.haltList machine (Formula.var xs.length).encode)) _
  rw [init_eq, halt_eq]
  simpa only [hword] using finalRun

/-- A genuine finite-alphabet polynomial-time program for this serializer
primitive, using exactly the benchmark's existing machine-based definition. -/
theorem polytime : PolytimeFunction id id (fun xs : Word => (Formula.var xs.length).encode) := by
  classical
  let compiled : Turing.TM2ComputableInPolyTime id id
      (fun xs : Word => (Formula.var xs.length).encode) := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 4 * Polynomial.X + 10
    outputsFun := fun xs => by
      simpa only [id_eq, Equiv.refl, List.map_id_fun,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] using run xs
  }
  exact ⟨compiled, machine_finite_alphabets⟩

end Complexity.VariableGeneratorTM

#print axioms Complexity.VariableGeneratorTM.run
#print axioms Complexity.VariableGeneratorTM.polytime
