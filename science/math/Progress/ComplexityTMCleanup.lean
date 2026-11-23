import ComplexityTMProgram
import ComplexityTMClear

set_option backward.isDefEq.respectTransparency false

/-! Actual bounded cleanup runs for each stack of the finite SAT machine. -/
namespace Complexity.SatTM
open Turing.TM2

def clearInputRun (base : ∀ k, List (Alphabet k)) (xs : List (Bool ⊕ Bool)) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clearInput, r, Function.update base .input xs⟩
      (some ⟨some .clearParseRev, { r with tag := none }, Function.update base .input []⟩)
      (xs.length + 1) := by
  exact TMClear.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .input Registers.tag (fun r b => { r with tag := b })
    (fun _ _ => rfl) (fun _ _ _ => rfl) .clearInput .clearParseRev program
    (by rfl) base xs r

def clearParseRevRun (base : ∀ k, List (Alphabet k)) (xs : List (Bool)) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clearParseRev, r, Function.update base .parseRev xs⟩
      (some ⟨some .clearParse, { r with bit := none }, Function.update base .parseRev []⟩)
      (xs.length + 1) := by
  exact TMClear.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .parseRev Registers.bit (fun r b => { r with bit := b })
    (fun _ _ => rfl) (fun _ _ _ => rfl) .clearParseRev .clearParse program
    (by
      dsimp [program, clearBool, TMClear.code, jump]
      congr 1
      funext reg bit
      cases bit <;> rfl) base xs r

def clearParseRun (base : ∀ k, List (Alphabet k)) (xs : List (Bool)) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clearParse, r, Function.update base .parse xs⟩
      (some ⟨some .clearCertRev, { r with bit := none }, Function.update base .parse []⟩)
      (xs.length + 1) := by
  exact TMClear.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .parse Registers.bit (fun r b => { r with bit := b })
    (fun _ _ => rfl) (fun _ _ _ => rfl) .clearParse .clearCertRev program
    (by
      dsimp [program, clearBool, TMClear.code, jump]
      congr 1
      funext reg bit
      cases bit <;> rfl) base xs r

def clearCertRevRun (base : ∀ k, List (Alphabet k)) (xs : List (Bool)) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clearCertRev, r, Function.update base .certRev xs⟩
      (some ⟨some .clearCert, { r with bit := none }, Function.update base .certRev []⟩)
      (xs.length + 1) := by
  exact TMClear.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .certRev Registers.bit (fun r b => { r with bit := b })
    (fun _ _ => rfl) (fun _ _ _ => rfl) .clearCertRev .clearCert program
    (by
      dsimp [program, clearBool, TMClear.code, jump]
      congr 1
      funext reg bit
      cases bit <;> rfl) base xs r

def clearCertRun (base : ∀ k, List (Alphabet k)) (xs : List (Bool)) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clearCert, r, Function.update base .cert xs⟩
      (some ⟨some .clearRestore, { r with bit := none }, Function.update base .cert []⟩)
      (xs.length + 1) := by
  exact TMClear.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .cert Registers.bit (fun r b => { r with bit := b })
    (fun _ _ => rfl) (fun _ _ _ => rfl) .clearCert .clearRestore program
    (by
      dsimp [program, clearBool, TMClear.code, jump]
      congr 1
      funext reg bit
      cases bit <;> rfl) base xs r

def clearRestoreRun (base : ∀ k, List (Alphabet k)) (xs : List (Bool)) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clearRestore, r, Function.update base .restore xs⟩
      (some ⟨some .clearFrames, { r with bit := none }, Function.update base .restore []⟩)
      (xs.length + 1) := by
  exact TMClear.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .restore Registers.bit (fun r b => { r with bit := b })
    (fun _ _ => rfl) (fun _ _ _ => rfl) .clearRestore .clearFrames program
    (by
      dsimp [program, clearBool, TMClear.code, jump]
      congr 1
      funext reg bit
      cases bit <;> rfl) base xs r

def clearFramesRun (base : ∀ k, List (Alphabet k)) (xs : List (Frame)) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clearFrames, r, Function.update base .frames xs⟩
      (some ⟨some .writeOutput, { r with frame := none }, Function.update base .frames []⟩)
      (xs.length + 1) := by
  exact TMClear.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers)
    .frames Registers.frame (fun r b => { r with frame := b })
    (fun _ _ => rfl) (fun _ _ _ => rfl) .clearFrames .writeOutput program
    (by rfl) base xs r

/-- The exact final tape configuration: only the output tape remains. -/
def outputTapes (tapes : ∀ k, List (Alphabet k)) (value : Bool) : ∀ k, List (Alphabet k)
  | .output => value :: tapes .output
  | _ => []

def cleanupBudget (tapes : ∀ k, List (Alphabet k)) : ℕ :=
  (tapes .input).length + (tapes .parseRev).length + (tapes .parse).length +
  (tapes .certRev).length + (tapes .cert).length + (tapes .restore).length +
  (tapes .frames).length + 8

/-- All seven cleanup loops plus the output transition, on arbitrary machine
stacks. The proof reaches the actual output-only halted configuration. -/
def cleanupRun (tapes : ∀ k, List (Alphabet k)) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .clearInput, r, tapes⟩
      (some ⟨none, initial, outputTapes tapes r.value⟩)
      (cleanupBudget tapes) := by
  let s1 := Function.update tapes .input []
  let r1 := { r with tag := none }
  have h1 := clearInputRun tapes (tapes .input) r
  simp only [Function.update_eq_self] at h1
  let s2 := Function.update s1 .parseRev []
  let r2 := { r1 with bit := none }
  have h2 := clearParseRevRun s1 (s1 .parseRev) r1
  simp only [Function.update_eq_self] at h2
  have c2 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ h1 h2
  let s3 := Function.update s2 .parse []
  let r3 := { r2 with bit := none }
  have h3 := clearParseRun s2 (s2 .parse) r2
  simp only [Function.update_eq_self] at h3
  have c3 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ c2 h3
  let s4 := Function.update s3 .certRev []
  let r4 := { r3 with bit := none }
  have h4 := clearCertRevRun s3 (s3 .certRev) r3
  simp only [Function.update_eq_self] at h4
  have c4 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ c3 h4
  let s5 := Function.update s4 .cert []
  let r5 := { r4 with bit := none }
  have h5 := clearCertRun s4 (s4 .cert) r4
  simp only [Function.update_eq_self] at h5
  have c5 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ c4 h5
  let s6 := Function.update s5 .restore []
  let r6 := { r5 with bit := none }
  have h6 := clearRestoreRun s5 (s5 .restore) r5
  simp only [Function.update_eq_self] at h6
  have c6 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ c5 h6
  let s7 := Function.update s6 .frames []
  let r7 := { r6 with frame := none }
  have h7 := clearFramesRun s6 (s6 .frames) r6
  simp only [Function.update_eq_self] at h7
  have c7 := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ c6 h7
  have hw : StateTransition.EvalsToInTime (step program)
      ⟨some .writeOutput, r7, s7⟩
      (some ⟨none, initial, Function.update s7 .output (r7.value :: s7 .output)⟩) 1 := by
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    simpa [flip] using writeOutput_step r7 s7
  have all := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ c7 hw
  convert all using 1
  all_goals simp [outputTapes, cleanupBudget, s1, s2, s3, s4, s5, s6, s7,
    r1, r2, r3, r4, r5, r6, r7, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  all_goals first | (funext k; cases k <;> rfl) | omega

end Complexity.SatTM

#print axioms Complexity.SatTM.clearInputRun
#print axioms Complexity.SatTM.clearParseRevRun
#print axioms Complexity.SatTM.clearParseRun
#print axioms Complexity.SatTM.clearCertRevRun
#print axioms Complexity.SatTM.clearCertRun
#print axioms Complexity.SatTM.clearRestoreRun
#print axioms Complexity.SatTM.clearFramesRun

#print axioms Complexity.SatTM.cleanupRun
