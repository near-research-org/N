import ComplexityTMTransfer
import ComplexityTMClear

/-!
Concrete finite-alphabet generator of the benchmark's serialized variable
formula. On unary input true^n, it emits false,false,true^n,false. The buffer
is built in reverse and finally transferred to the output. Input and scratch
cleanup are explicit program phases. The complete execution/time proof belongs
to the compositional generator module; these are actual TM2 instructions, not
a generator oracle or a source-level time estimate.
-/
namespace Complexity.VariableGeneratorTM
open Turing.TM2

inductive Stack where
  | counter | scratch | buffer | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.counter, .scratch, .buffer, .output}
  complete k := by cases k <;> simp

inductive Label where
  | start | copy | restore | suffix | clear | reverse | finish
  deriving DecidableEq

instance : Fintype Label where
  elems := {.start, .copy, .restore, .suffix, .clear, .reverse, .finish}
  complete k := by cases k <;> simp

abbrev Alphabet (_ : Stack) := Bool
abbrev Registers := Option Bool
abbrev Statement := Stmt Alphabet Label Registers
abbrev Configuration := Cfg Alphabet Label Registers

/-- One input bit is popped, retained on scratch and represented by a true
unary-index bit on the serialized output buffer. -/
def copyCode : Statement :=
  .pop .counter (fun _ b => b)
    (.branch Option.isSome
      (.push .scratch (fun b => b.getD false)
        (.push .buffer (fun _ => true) (.goto (fun _ => .copy))))
      (.goto (fun _ => .restore)))

def program : Label → Statement
  | .start => .push .buffer (fun _ => false)
      (.push .buffer (fun _ => false) (.goto (fun _ => .copy)))
  | .copy => copyCode
  | .restore => TMTransfer.code .scratch .counter false id id (fun _ b => b) .restore .suffix
  | .suffix => .push .buffer (fun _ => false) (.goto (fun _ => .clear))
  | .clear => TMClear.code .counter id (fun _ b => b) .clear .reverse
  | .reverse => TMTransfer.code .buffer .output false id id (fun _ b => b) .reverse .finish
  | .finish => .load (fun _ => none) .halt

def machine : Turing.FinTM2 where
  K := Stack
  k₀ := .counter
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .start
  σ := Registers
  initialState := none
  m := program

theorem machine_finite_alphabets (k : machine.K) : Finite (machine.Γ k) := by
  change Finite Bool
  infer_instance

theorem restore_phase : program .restore =
    TMTransfer.code .scratch .counter false id id (fun _ b => b) .restore .suffix := rfl

theorem clear_phase : program .clear =
    TMClear.code .counter id (fun _ b => b) .clear .reverse := rfl

theorem reverse_phase : program .reverse =
    TMTransfer.code .buffer .output false id id (fun _ b => b) .reverse .finish := rfl

/-- The two constructor bits are inserted by one actual transition. -/
theorem start_step (r : Registers) (S : Stack → List Bool) :
    step program ⟨some .start, r, S⟩ =
      some ⟨some .copy, r, Function.update S .buffer (false :: false :: S .buffer)⟩ := by
  simp [step, program, stepAux, Function.update_idem]

/-- The unary index terminator is also one actual transition. -/
theorem suffix_step (r : Registers) (S : Stack → List Bool) :
    step program ⟨some .suffix, r, S⟩ =
      some ⟨some .clear, r, Function.update S .buffer (false :: S .buffer)⟩ := rfl

/-- Final halt restores the machine's initial finite state. -/
theorem finish_step (r : Registers) (S : Stack → List Bool) :
    step program ⟨some .finish, r, S⟩ = some ⟨none, none, S⟩ := rfl

end Complexity.VariableGeneratorTM

#print axioms Complexity.VariableGeneratorTM.machine_finite_alphabets
#print axioms Complexity.VariableGeneratorTM.restore_phase
#print axioms Complexity.VariableGeneratorTM.clear_phase
#print axioms Complexity.VariableGeneratorTM.reverse_phase
#print axioms Complexity.VariableGeneratorTM.start_step
#print axioms Complexity.VariableGeneratorTM.suffix_step
#print axioms Complexity.VariableGeneratorTM.finish_step
