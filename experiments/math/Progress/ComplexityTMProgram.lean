import ComplexityMachineSimulation

/-!
A concrete finite-alphabet TM2 program for the existing SAT verifier. It
operates directly on the prefix input, using a finite continuation alphabet;
no Formula, unbounded integer, list, or evaluator is stored in a machine
symbol or finite register. The program definition is executable. Its complete
correctness theorem and simulation witness are proved in ComplexityTMCorrectness;
the uniform running-time theorem is proved in ComplexityTMTime.
-/
namespace Complexity.SatTM

inductive Stack where
  | input | parseRev | parse | certRev | cert | restore | frames | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .parseRev, .parse, .certRev, .cert, .restore, .frames, .output}
  complete k := by cases k <;> simp

inductive Frame where
  | neg | andFirst | orFirst | andSecond (value : Bool) | orSecond (value : Bool)
  deriving DecidableEq, Fintype

def Alphabet : Stack → Type
  | .input => Bool ⊕ Bool
  | .frames => Frame
  | _ => Bool

instance (k : Stack) : Fintype (Alphabet k) := by cases k <;> dsimp [Alphabet] <;> infer_instance

inductive Label where
  | split | revParse | revCert | readFirst | readSecond | readIndex
  | restore | returnValue | finish
  | clearInput | clearParseRev | clearParse | clearCertRev | clearCert
  | clearRestore | clearFrames | writeOutput
  deriving DecidableEq

instance : Fintype Label where
  elems := {.split, .revParse, .revCert, .readFirst, .readSecond, .readIndex, .restore,
    .returnValue, .finish, .clearInput, .clearParseRev, .clearParse, .clearCertRev,
    .clearCert, .clearRestore, .clearFrames, .writeOutput}
  complete k := by cases k <;> simp

structure Registers where
  tag : Option (Bool ⊕ Bool)
  bit : Option Bool
  frame : Option Frame
  first : Bool
  value : Bool
  deriving DecidableEq, Fintype

def initial : Registers := ⟨none, none, none, false, false⟩

abbrev Statement := Turing.TM2.Stmt Alphabet Label Registers
abbrev Configuration := Turing.TM2.Cfg Alphabet Label Registers

open Turing.TM2.Stmt

def jump (l : Label) : Statement := goto (fun _ => l)

def reject : Statement := load (fun r => { r with value := false }) (jump .clearInput)

/-- Reverse-transfer one Boolean stack onto another, one symbol per machine
transition. On exhaustion, reset the pop register and enter the next phase. -/
def reverseLoop (source dest : Stack) (hs : Alphabet source = Bool) (hd : Alphabet dest = Bool)
    (again next : Label) : Statement :=
  pop source (fun r b => { r with bit := b.map (cast hs) })
    (branch (fun r => r.bit.isSome)
      (push dest (fun r => cast hd.symm (r.bit.getD false)) (jump again))
      (jump next))

/-- Cleanup Boolean tapes, charging one transition per pop and a final empty
pop. The last phase writes the result and restores the initial finite state. -/
def clearBool (stack : Stack) (h : Alphabet stack = Bool) (again next : Label) : Statement :=
  pop stack (fun r b => { r with bit := b.map (cast h) })
    (branch (fun r => r.bit.isSome) (jump again) (jump next))

def returnStatement : Statement :=
  pop .frames (fun r f => { r with frame := f })
    (branch (fun r => r.frame.isSome)
      (branch (fun r => r.frame == some .neg)
        (load (fun r => { r with value := !r.value }) (jump .returnValue))
        (branch (fun r => r.frame == some .andFirst)
          (push .frames (fun r => .andSecond r.value) (jump .readFirst))
          (branch (fun r => r.frame == some .orFirst)
            (push .frames (fun r => .orSecond r.value) (jump .readFirst))
            (load (fun r => { r with value := match r.frame with
              | some (.andSecond b) => b && r.value
              | some (.orSecond b) => b || r.value
              | _ => r.value }) (jump .returnValue)))))
      (jump .finish))

def program : Label → Statement
  | .split =>
      pop .input (fun r t => { r with tag := t })
        (branch (fun r => r.tag.isSome)
          (branch (fun r => match r.tag with | some (.inl _) => true | _ => false)
            (push .parseRev (fun r => match r.tag with | some (.inl b) => b | _ => false)
              (jump .split))
            (push .certRev (fun r => match r.tag with | some (.inr b) => b | _ => false)
              (jump .split)))
          (jump .revParse))
  | .revParse => reverseLoop .parseRev .parse rfl rfl .revParse .revCert
  | .revCert => reverseLoop .certRev .cert rfl rfl .revCert .readFirst
  | .readFirst =>
      pop .parse (fun r b => { r with bit := b })
        (branch (fun r => r.bit.isSome)
          (load (fun r => { r with first := r.bit.getD false }) (jump .readSecond)) reject)
  | .readSecond =>
      pop .parse (fun r b => { r with bit := b })
        (branch (fun r => r.bit.isSome)
          (branch (fun r => r.first)
            (branch (fun r => r.bit.getD false)
              (push .frames (fun _ => .orFirst) (jump .readFirst))
              (push .frames (fun _ => .andFirst) (jump .readFirst)))
            (branch (fun r => r.bit.getD false)
              (push .frames (fun _ => .neg) (jump .readFirst))
              (jump .readIndex))) reject)
  | .readIndex =>
      pop .parse (fun r b => { r with bit := b })
        (branch (fun r => r.bit.isSome)
          (branch (fun r => r.bit.getD false)
            (pop .cert (fun r b => { r with bit := b })
              (branch (fun r => r.bit.isSome)
                (push .restore (fun r => r.bit.getD false) (jump .readIndex))
                (jump .readIndex)))
            (peek .cert (fun r b => { r with value := b.getD false }) (jump .restore))) reject)
  | .restore => reverseLoop .restore .cert rfl rfl .restore .returnValue
  | .returnValue => returnStatement
  | .finish =>
      peek .parse (fun r b => { r with bit := b })
        (branch (fun r => r.bit.isSome) reject (jump .clearInput))
  | .clearInput =>
      pop .input (fun r t => { r with tag := t })
        (branch (fun r => r.tag.isSome) (jump .clearInput) (jump .clearParseRev))
  | .clearParseRev => clearBool .parseRev rfl .clearParseRev .clearParse
  | .clearParse => clearBool .parse rfl .clearParse .clearCertRev
  | .clearCertRev => clearBool .certRev rfl .clearCertRev .clearCert
  | .clearCert => clearBool .cert rfl .clearCert .clearRestore
  | .clearRestore => clearBool .restore rfl .clearRestore .clearFrames
  | .clearFrames =>
      pop .frames (fun r f => { r with frame := f })
        (branch (fun r => r.frame.isSome) (jump .clearFrames) (jump .writeOutput))
  | .writeOutput => push .output (fun r => r.value) (load (fun _ => initial) halt)

def machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .split
  σ := Registers
  initialState := initial
  m := program

/-- Every stack alphabet really is finite, including the continuation stack. -/
theorem machine_finite_alphabets (k : machine.K) : Finite (machine.Γ k) := by
  change Finite (Alphabet k)
  cases k <;> dsimp [Alphabet] <;> infer_instance

/-- Actual one-step semantics: the output phase resets finite control while
pushing precisely the computed Boolean onto the output stack. -/
theorem writeOutput_step (r : Registers) (tapes : ∀ k, List (Alphabet k)) :
    Turing.TM2.step program ⟨some .writeOutput, r, tapes⟩ =
      some ⟨none, initial, Function.update tapes .output (r.value :: tapes .output)⟩ := by
  rfl

/-- No register stores an unbounded semantic object: this is the finite state
required by the bundled TM2 model, not an oracle attached to the program. -/
theorem registers_finite : Finite Registers := inferInstance


/-- A tagged input bit is moved to the parse reversal stack in one actual step. -/
theorem split_input_step (r : Registers) (S : ∀ k, List (Alphabet k))
    (b : Bool) (tail : List (Bool ⊕ Bool)) (h : S .input = Sum.inl b :: tail) :
    Turing.TM2.step program ⟨some .split, r, S⟩ =
      some ⟨some .split, { r with tag := some (.inl b) },
        Function.update (Function.update S .input tail) .parseRev (b :: S .parseRev)⟩ := by
  simp [Turing.TM2.step, program, Turing.TM2.stepAux, jump, h]
  rfl

/-- Certificate bits use a different stack; input and certificate are never
silently confused by the machine's representation. -/
theorem split_certificate_step (r : Registers) (S : ∀ k, List (Alphabet k))
    (b : Bool) (tail : List (Bool ⊕ Bool)) (h : S .input = Sum.inr b :: tail) :
    Turing.TM2.step program ⟨some .split, r, S⟩ =
      some ⟨some .split, { r with tag := some (.inr b) },
        Function.update (Function.update S .input tail) .certRev (b :: S .certRev)⟩ := by
  simp [Turing.TM2.step, program, Turing.TM2.stepAux, jump, h]
  rfl

/-- A unary index bit moves one certificate bit to the restoration stack.
The original certificate is recovered by the subsequent reverse-transfer loop. -/
theorem index_cons_step (r : Registers) (S : ∀ k, List (Alphabet k))
    (tail : Word) (b : Bool) (certificate : Word)
    (hp : S .parse = true :: tail) (hc : S .cert = b :: certificate) :
    Turing.TM2.step program ⟨some .readIndex, r, S⟩ =
      some ⟨some .readIndex, { r with bit := some b },
        Function.update (Function.update (Function.update S .parse tail) .cert certificate)
          .restore (b :: S .restore)⟩ := by
  simp [Turing.TM2.step, program, Turing.TM2.stepAux, jump, hp, hc]
  rfl

/-- A bounded executor of the actual machine, retaining the halt configuration.
It is used only for executable regression theorems below. -/
def execute : ℕ → Configuration → Option Configuration
  | 0, _ => none
  | fuel + 1, c =>
      if c.l.isNone then some c
      else (Turing.TM2.step program c).bind (execute fuel)

def auxiliaryEmpty (c : Configuration) : Bool :=
  (c.stk .input).isEmpty && (c.stk .parseRev).isEmpty && (c.stk .parse).isEmpty &&
  (c.stk .certRev).isEmpty && (c.stk .cert).isEmpty && (c.stk .restore).isEmpty &&
  (c.stk .frames).isEmpty

def runObservation (fuel : ℕ) (input : Word × Word) :
    Option (Option Label × Registers × Word × Bool) :=
  (execute fuel (Turing.initList machine (certificateEncoding.encode input))).map
    (fun c => (c.l, c.var, c.stk .output, auxiliaryEmpty c))

/-- Concrete machine execution, including reset finite control and empty scratch. -/
theorem variable_execution :
    runObservation 80 ((Formula.var 0).encode, [true]) =
      some (none, initial, [true], true) := by decide

theorem lookup_restoration_execution :
    runObservation 160 ((Formula.conj (.var 2) (.var 0)).encode, [true, false, true]) =
      some (none, initial, [true], true) := by decide

theorem contradiction_execution :
    runObservation 160 ((Formula.conj (.var 0) (.neg (.var 0))).encode, [true]) =
      some (none, initial, [false], true) := by decide

theorem malformed_execution :
    runObservation 80 ([false, false, true], [true]) =
      some (none, initial, [false], true) := by decide

theorem trailing_input_execution :
    runObservation 80 ((Formula.var 0).encode ++ [true], [true]) =
      some (none, initial, [false], true) := by decide

end Complexity.SatTM

#print axioms Complexity.SatTM.machine_finite_alphabets
#print axioms Complexity.SatTM.writeOutput_step
#print axioms Complexity.SatTM.registers_finite

#print axioms Complexity.SatTM.split_input_step
#print axioms Complexity.SatTM.split_certificate_step
#print axioms Complexity.SatTM.index_cons_step
#print axioms Complexity.SatTM.variable_execution
#print axioms Complexity.SatTM.lookup_restoration_execution
#print axioms Complexity.SatTM.contradiction_execution
#print axioms Complexity.SatTM.malformed_execution
#print axioms Complexity.SatTM.trailing_input_execution
