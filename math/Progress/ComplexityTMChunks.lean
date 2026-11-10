import ComplexityTMProgram
import ComplexityTMTransfer
import ComplexityTMClear

set_option backward.isDefEq.respectTransparency false

/-! Bounded executions of the concrete SAT machine, instantiating the generic
TM2 proofs. These are actual machine transitions, not source-language counts. -/
namespace Complexity.SatTM

open Turing.TM2

def putBit (r : Registers) (b : Option Bool) : Registers := { r with bit := b }

def reverseParseRun (base : ∀ k, List (Alphabet k)) (xs ys : List Bool) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .revParse, r, TMTransfer.stackView base .parseRev .parse xs ys⟩
      (some ⟨some .revCert, putBit r none,
        TMTransfer.stackView base .parseRev .parse [] (xs.reverse ++ ys)⟩)
      (xs.length + 1) := by
  have h := TMTransfer.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers) .parseRev .parse (by decide) false id
    Registers.bit putBit (fun _ _ => rfl) (fun _ _ _ => rfl)
    .revParse .revCert program
    (by
      dsimp [program, reverseLoop, TMTransfer.code, jump, putBit]
      congr 1
      funext reg bit
      cases bit <;> rfl) base xs ys r
  convert h using 1 <;> simp [Alphabet]

def reverseCertRun (base : ∀ k, List (Alphabet k)) (xs ys : List Bool) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .revCert, r, TMTransfer.stackView base .certRev .cert xs ys⟩
      (some ⟨some .readFirst, putBit r none,
        TMTransfer.stackView base .certRev .cert [] (xs.reverse ++ ys)⟩)
      (xs.length + 1) := by
  have h := TMTransfer.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers) .certRev .cert (by decide) false id
    Registers.bit putBit (fun _ _ => rfl) (fun _ _ _ => rfl)
    .revCert .readFirst program
    (by
      dsimp [program, reverseLoop, TMTransfer.code, jump, putBit]
      congr 1
      funext reg bit
      cases bit <;> rfl) base xs ys r
  convert h using 1 <;> simp [Alphabet]

/-- Restoring the reversed scanned prefix gives back the original certificate
prefix. This exact chunk preserves the result register set by the lookup. -/
def restoreRun (base : ∀ k, List (Alphabet k)) (xs ys : List Bool) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .restore, r, TMTransfer.stackView base .restore .cert xs ys⟩
      (some ⟨some .returnValue, putBit r none,
        TMTransfer.stackView base .restore .cert [] (xs.reverse ++ ys)⟩)
      (xs.length + 1) := by
  have h := TMTransfer.run (K := Stack) (Γ := Alphabet) (Λ := Label) (σ := Registers) .restore .cert (by decide) false id
    Registers.bit putBit (fun _ _ => rfl) (fun _ _ _ => rfl)
    .restore .returnValue program
    (by
      dsimp [program, reverseLoop, TMTransfer.code, jump, putBit]
      congr 1
      funext reg bit
      cases bit <;> rfl) base xs ys r
  convert h using 1 <;> simp [Alphabet]

end Complexity.SatTM

#print axioms Complexity.SatTM.reverseParseRun
#print axioms Complexity.SatTM.reverseCertRun
#print axioms Complexity.SatTM.restoreRun
