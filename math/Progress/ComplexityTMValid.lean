import ComplexityTMInitialization
import ComplexityTMFormula
import ComplexityTMCleanup
import ComplexityTMCandidate
import ComplexityTMMalformed

set_option maxHeartbeats 400000

/-! Full actual-machine correctness on every well-formed input, with arbitrary
certificates. ComplexityTMMalformed proves the complementary malformed-input case. -/
namespace Complexity.SatTM
open Turing.TM2

@[simp] theorem empty_formulaView (word certificate : Word) :
    formulaView emptyTapes word certificate [] = readyTapes word certificate := by
  funext k; cases k <;> rfl

def finishRegisters (r : Registers) : Registers := { r with frame := none, bit := none }

/-- Empty continuation and exhausted input enter the actual cleanup phase. -/
def finishRun (certificate : Word) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .returnValue, r, readyTapes [] certificate⟩
      (some ⟨some .clearInput, finishRegisters r, readyTapes [] certificate⟩) 2 := by
  let r1 := { r with frame := none }
  have hs1 : step program ⟨some .returnValue, r, readyTapes [] certificate⟩ =
      some ⟨some .finish, r1, readyTapes [] certificate⟩ := by
    change some (⟨some .finish, r1, Function.update (readyTapes [] certificate) .frames []⟩ : Configuration) = _
    congr 1
    congr 1
    funext k
    cases k <;> rfl
  have h1 : StateTransition.EvalsToInTime (step program)
      ⟨some .returnValue, r, readyTapes [] certificate⟩
      (some ⟨some .finish, r1, readyTapes [] certificate⟩) 1 := by
    exact ⟨⟨1, by simpa [flip] using hs1⟩, le_rfl⟩
  have h2 : StateTransition.EvalsToInTime (step program)
      ⟨some .finish, r1, readyTapes [] certificate⟩
      (some ⟨some .clearInput, finishRegisters r, readyTapes [] certificate⟩) 1 := by
    exact ⟨⟨1, rfl⟩, le_rfl⟩
  exact StateTransition.EvalsToInTime.trans (step program) 1 1 _ _ _ h1 h2

def widenRun {a : Configuration} {b : Option Configuration} {m n : ℕ}
    (h : StateTransition.EvalsToInTime (step program) a b m) (hmn : m ≤ n) :
    StateTransition.EvalsToInTime (step program) a b n :=
  { h with steps_le_m := h.steps_le_m.trans hmn }

theorem output_configuration (certificate : Word) (value : Bool) :
    (⟨none, initial, outputTapes (readyTapes [] certificate) value⟩ : Configuration) =
      Turing.haltList machine (Computability.encodeBool value) := by
  change (⟨none, initial, outputTapes (readyTapes [] certificate) value⟩ : Configuration) =
    ⟨none, initial, _⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Every encoded formula executes to its correct Boolean answer with all
scratch cleared. This includes false assignments and too-short certificates. -/
noncomputable def validRun (f : Formula) (certificate : Word) :
    Turing.TM2OutputsInTime machine (certificateEncoding.encode (f.encode, certificate))
      (some (Computability.encodeBool (f.evalCertificate certificate)))
      (160 * (certificateEncoding.encode (f.encode, certificate)).length + 17) := by
  have start := initializationRun f.encode certificate
  have body := formulaRun_linear f emptyTapes [] certificate [] initial
  simp only [List.append_nil, empty_formulaView] at body
  have finish := finishRun certificate (evalRegisters f initial certificate)
  have clean := cleanupRun (readyTapes [] certificate)
    (finishRegisters (evalRegisters f initial certificate))
  have a := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ start body
  have b := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ a finish
  have all := StateTransition.EvalsToInTime.trans (step program) _ _ _ _ _ b clean
  have output_eq :
      (⟨none, initial, outputTapes (readyTapes [] certificate)
        (finishRegisters (evalRegisters f initial certificate)).value⟩ : Configuration) =
      Turing.haltList machine (Computability.encodeBool (f.evalCertificate certificate)) := by
    rw [show (finishRegisters (evalRegisters f initial certificate)).value =
      f.evalCertificate certificate from evalRegisters_value f initial certificate]
    exact output_configuration certificate (f.evalCertificate certificate)
  have bound : all.steps ≤ 160 * (certificateEncoding.encode (f.encode, certificate)).length + 17 := by
    have h := execution_steps_le_potential all.toEvalsTo
    simpa only [initial_potential] using h
  have bounded : StateTransition.EvalsToInTime (step program)
      (Turing.initList machine (certificateEncoding.encode (f.encode, certificate)))
      (some ⟨none, initial, outputTapes (readyTapes [] certificate)
        (finishRegisters (evalRegisters f initial certificate)).value⟩)
      (160 * (certificateEncoding.encode (f.encode, certificate)).length + 17) :=
    { all with steps_le_m := bound }
  rw [output_eq] at bounded
  exact bounded

/-- This closes the fixed-machine correctness obligation for every word the
verified parser identifies as a formula. -/
theorem correct_when_decoded {word : Word} {f : Formula}
    (h : decodeFormula word = some f) (certificate : Word) :
    Nonempty (Turing.TM2OutputsInTime machine (certificateEncoding.encode (word, certificate))
      (some (Computability.encodeBool (satVerifier (word, certificate))))
      (160 * (certificateEncoding.encode (word, certificate)).length + 17)) := by
  have hf := (decodeFormula_eq_some_iff word f).mp h
  subst word
  simpa [satVerifier, decodeFormula_encode] using Nonempty.intro (validRun f certificate)

end Complexity.SatTM

#print axioms Complexity.SatTM.finishRun
#print axioms Complexity.SatTM.validRun
#print axioms Complexity.SatTM.correct_when_decoded
