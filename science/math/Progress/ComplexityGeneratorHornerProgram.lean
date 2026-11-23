import ComplexityGeneratorMultiply
import ComplexityGeneratorEmit
import ComplexityTMClear

/-!
Concrete finite TM2 program for Horner evaluation of a fixed coefficient list.
The coefficients and stage labels belong to the finite program; no unbounded
arithmetic register or polynomial evaluator appears in any instruction.
Counters are unary Boolean stacks. Every multiplication, transfer and cleanup
phase uses actual stack instructions whose execution is proved separately.
-/
namespace Complexity.HornerGeneratorTM
open Turing.TM2

inductive Stack where
  | accumulator | input | saveAcc | saveInput | product
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.accumulator, .input, .saveAcc, .saveInput, .product}
  complete k := by cases k <;> simp

inductive Phase where
  | outer | inner | restoreInput | restoreAcc | clearAcc | transfer | literal
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.outer, .inner, .restoreInput, .restoreAcc, .clearAcc, .transfer, .literal}
  complete k := by cases k <;> simp

inductive Label (n : ℕ) where
  | stage (i : Fin n) (phase : Phase)
  | clearInput
  | finish
  deriving DecidableEq, Fintype

abbrev Alphabet (_ : Stack) := Bool
abbrev Registers := Option Bool
abbrev Statement (n : ℕ) := Stmt Alphabet (Label n) Registers
abbrev Configuration (n : ℕ) := Cfg Alphabet (Label n) Registers

def position (i : Fin 5) : Stack :=
  if i = 0 then .accumulator else
  if i = 1 then .input else
  if i = 2 then .saveAcc else
  if i = 3 then .saveInput else .product

def layout : GeneratorMultiply.Layout Stack :=
  ⟨position, by decide⟩

/-- Compile-time selection among finitely many stage labels; j is never a
runtime register or stack symbol. -/
def entry (cs : List ℕ) (j : ℕ) : Label cs.length :=
  if hj : j < cs.length then .stage ⟨j, hj⟩ .outer else .clearInput

def main (cs : List ℕ) : Label cs.length := entry cs 0

def nextStage (cs : List ℕ) (i : Fin cs.length) : Label cs.length :=
  entry cs (i.val + 1)

theorem entry_of_lt (cs : List ℕ) (j : ℕ) (hj : j < cs.length) :
    entry cs j = .stage ⟨j, hj⟩ .outer := by simp [entry, hj]

theorem entry_of_ge (cs : List ℕ) (j : ℕ) (hj : cs.length ≤ j) :
    entry cs j = .clearInput := by simp [entry, Nat.not_lt.mpr hj]

theorem nextStage_eq_entry (cs : List ℕ) (i : Fin cs.length) :
    nextStage cs i = entry cs (i.val + 1) := rfl

def program (cs : List ℕ) : Label cs.length → Statement cs.length
  | .stage i .outer => GeneratorMultiply.outerCode layout
      (.stage i .outer) (.stage i .inner) (.stage i .restoreAcc)
  | .stage i .inner => GeneratorMultiply.innerCode layout
      (.stage i .inner) (.stage i .restoreInput)
  | .stage i .restoreInput => GeneratorMultiply.restoreInnerCode layout
      (.stage i .restoreInput) (.stage i .outer)
  | .stage i .restoreAcc => GeneratorMultiply.restoreOuterCode layout
      (.stage i .restoreAcc) (.stage i .clearAcc)
  | .stage i .clearAcc => TMClear.code .accumulator id (fun _ b => b)
      (.stage i .clearAcc) (.stage i .transfer)
  | .stage i .transfer => TMTransfer.code .product .accumulator false id id (fun _ b => b)
      (.stage i .transfer) (.stage i .literal)
  | .stage i .literal => GeneratorEmit.code .accumulator
      (List.replicate cs[i] true) (nextStage cs i)
  | .clearInput => TMClear.code .input id (fun _ b => b) .clearInput .finish
  | .finish => .load (fun _ => none) .halt

def machine (cs : List ℕ) : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .accumulator
  Γ := Alphabet
  Λ := Label cs.length
  main := main cs
  σ := Registers
  initialState := none
  m := program cs

theorem machine_finite_alphabets (cs : List ℕ) (k : (machine cs).K) :
    Finite ((machine cs).Γ k) := by
  change Finite Bool
  infer_instance

theorem outer_phase (cs : List ℕ) (i : Fin cs.length) :
    program cs (.stage i .outer) = GeneratorMultiply.outerCode layout
      (.stage i .outer) (.stage i .inner) (.stage i .restoreAcc) := rfl

theorem inner_phase (cs : List ℕ) (i : Fin cs.length) :
    program cs (.stage i .inner) = GeneratorMultiply.innerCode layout
      (.stage i .inner) (.stage i .restoreInput) := rfl

theorem restoreInput_phase (cs : List ℕ) (i : Fin cs.length) :
    program cs (.stage i .restoreInput) = GeneratorMultiply.restoreInnerCode layout
      (.stage i .restoreInput) (.stage i .outer) := rfl

theorem restoreAcc_phase (cs : List ℕ) (i : Fin cs.length) :
    program cs (.stage i .restoreAcc) = GeneratorMultiply.restoreOuterCode layout
      (.stage i .restoreAcc) (.stage i .clearAcc) := rfl

theorem clearAcc_phase (cs : List ℕ) (i : Fin cs.length) :
    program cs (.stage i .clearAcc) = TMClear.code .accumulator id (fun _ b => b)
      (.stage i .clearAcc) (.stage i .transfer) := rfl

theorem transfer_phase (cs : List ℕ) (i : Fin cs.length) :
    program cs (.stage i .transfer) = TMTransfer.code .product .accumulator false id id (fun _ b => b)
      (.stage i .transfer) (.stage i .literal) := rfl

theorem literal_phase (cs : List ℕ) (i : Fin cs.length) :
    program cs (.stage i .literal) = GeneratorEmit.code .accumulator
      (List.replicate cs[i] true) (nextStage cs i) := rfl

/-- A fixed stage coefficient is emitted by its finite literal instruction.
Its size is a constant of this machine, never a run-time arithmetic oracle. -/
theorem literal_step (cs : List ℕ) (i : Fin cs.length) (r : Registers) (S : Stack → Word) :
    step (program cs) ⟨some (.stage i .literal), r, S⟩ =
      some ⟨some (nextStage cs i), r,
        Function.update S .accumulator (List.replicate cs[i] true ++ S .accumulator)⟩ := by
  simpa using GeneratorEmit.step_code (program cs) (.stage i .literal) (nextStage cs i)
    .accumulator (List.replicate cs[i] true) (literal_phase cs i) r S

theorem finish_step (cs : List ℕ) (r : Registers) (S : Stack → Word) :
    step (program cs) ⟨some .finish, r, S⟩ = some ⟨none, none, S⟩ := rfl

end Complexity.HornerGeneratorTM

#print axioms Complexity.HornerGeneratorTM.layout
#print axioms Complexity.HornerGeneratorTM.entry_of_lt
#print axioms Complexity.HornerGeneratorTM.entry_of_ge
#print axioms Complexity.HornerGeneratorTM.machine_finite_alphabets
#print axioms Complexity.HornerGeneratorTM.literal_step
#print axioms Complexity.HornerGeneratorTM.finish_step
