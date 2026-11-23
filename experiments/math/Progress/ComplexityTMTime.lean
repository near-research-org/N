import ComplexityTMProgram

/-! Universal running-time bound for the actual finite SAT TM2. A potential
on machine configurations decreases on EVERY active transition, including
malformed inputs. This proves halting time, independently of semantic SAT
correctness; no source-language counter is substituted for machine steps. -/
set_option backward.isDefEq.respectTransparency false
namespace Complexity.SatTM

open Turing.TM2

def frameWeight : Frame → ℕ
  | .neg => 1
  | .andFirst | .orFirst => 2
  | .andSecond _ | .orSecond _ => 1

def tapeWeight (S : ∀ k, List (Alphabet k)) : ℕ :=
  5 * (S .input).length + 4 * (S .parseRev).length + 3 * (S .parse).length +
  2 * (S .certRev).length + (S .cert).length + 2 * (S .restore).length +
  ((S .frames).map frameWeight).sum

def labelRank : Option Label → ℕ
  | none => 0
  | some .split => 17
  | some .revParse => 16
  | some .revCert => 15
  | some .readFirst => 14
  | some .readSecond => 13
  | some .readIndex => 12
  | some .restore => 11
  | some .returnValue => 10
  | some .finish => 9
  | some .clearInput => 8
  | some .clearParseRev => 7
  | some .clearParse => 6
  | some .clearCertRev => 5
  | some .clearCert => 4
  | some .clearRestore => 3
  | some .clearFrames => 2
  | some .writeOutput => 1

def potential (c : Configuration) : ℕ := 32 * tapeWeight c.stk + labelRank c.l

/-- A genuine TM2 transition strictly decreases the potential from any active
configuration. The continuation stack is weighted so that replacing a first
operand frame by its saved-value frame releases one unit of work. -/
theorem active_step_decreases (l : Label) (r : Registers) (S : ∀ k, List (Alphabet k)) :
    potential (stepAux (program l) r S) < potential ⟨some l, r, S⟩ := by
  cases l with
  | split =>
      cases h : S .input with
      | nil => simp [potential, tapeWeight, labelRank, program, stepAux, jump, h] <;> omega
      | cons a tail =>
          cases a <;> simp [potential, tapeWeight, labelRank, program, stepAux, jump, h] <;> omega
  | revParse =>
      cases h : S .parseRev <;>
        simp [potential, tapeWeight, labelRank, program, reverseLoop, stepAux, jump, h] <;> omega
  | revCert =>
      cases h : S .certRev <;>
        simp [potential, tapeWeight, labelRank, program, reverseLoop, stepAux, jump, h] <;> omega
  | readFirst =>
      cases h : S .parse <;>
        simp [potential, tapeWeight, labelRank, program, reject, stepAux, jump, h] <;> omega
  | readSecond =>
      cases h : S .parse with
      | nil => simp [potential, tapeWeight, labelRank, program, reject, stepAux, jump, h] <;> omega
      | cons b tail =>
          cases hf : r.first <;> cases b <;>
            simp [potential, tapeWeight, frameWeight, labelRank, program, reject, stepAux, jump, h, hf] <;> omega
  | readIndex =>
      cases h : S .parse with
      | nil => simp [potential, tapeWeight, labelRank, program, reject, stepAux, jump, h] <;> omega
      | cons b tail =>
          cases b with
          | false => simp [potential, tapeWeight, labelRank, program, reject, stepAux, jump, h] <;> omega
          | true =>
              cases hc : S .cert <;>
                simp [potential, tapeWeight, labelRank, program, reject, stepAux, jump, h, hc] <;> omega
  | restore =>
      cases h : S .restore <;>
        simp [potential, tapeWeight, labelRank, program, reverseLoop, stepAux, jump, h] <;> omega
  | returnValue =>
      cases h : S .frames with
      | nil => simp [potential, tapeWeight, labelRank, program, returnStatement, stepAux, jump, h] <;> omega
      | cons f tail =>
          cases f <;>
            simp [potential, tapeWeight, frameWeight, labelRank, program, returnStatement, stepAux, jump, h] <;> omega
  | finish =>
      cases h : S .parse <;>
        simp [potential, tapeWeight, labelRank, program, reject, stepAux, jump, h] <;> omega
  | clearInput =>
      cases h : S .input <;>
        simp [potential, tapeWeight, labelRank, program, stepAux, jump, h] <;> omega
  | clearParseRev =>
      cases h : S .parseRev <;>
        simp [potential, tapeWeight, labelRank, program, clearBool, stepAux, jump, h] <;> omega
  | clearParse =>
      cases h : S .parse <;>
        simp [potential, tapeWeight, labelRank, program, clearBool, stepAux, jump, h] <;> omega
  | clearCertRev =>
      cases h : S .certRev <;>
        simp [potential, tapeWeight, labelRank, program, clearBool, stepAux, jump, h] <;> omega
  | clearCert =>
      cases h : S .cert <;>
        simp [potential, tapeWeight, labelRank, program, clearBool, stepAux, jump, h] <;> omega
  | clearRestore =>
      cases h : S .restore <;>
        simp [potential, tapeWeight, labelRank, program, clearBool, stepAux, jump, h] <;> omega
  | clearFrames =>
      cases h : S .frames with
      | nil => simp [potential, tapeWeight, labelRank, program, stepAux, jump, h] <;> omega
      | cons f tail =>
          cases f <;> simp [potential, tapeWeight, frameWeight, labelRank, program, stepAux, jump, h] <;> omega
  | writeOutput =>
      simp [potential, tapeWeight, labelRank, program, stepAux]

/-- A witnessed halted configuration reached within the initial potential. -/
structure HaltRun (start : Configuration) where
  result : Configuration
  halted : result.l = none
  execution : StateTransition.EvalsToInTime (step program) start (some result) (potential start)

/-- Construct a bounded run by following the actual transition function. The
well-founded measure is the proved decreasing machine-state potential. -/
def haltRun : (c : Configuration) → HaltRun c
  | ⟨none, r, S⟩ =>
      ⟨⟨none, r, S⟩, rfl, ⟨⟨0, rfl⟩, Nat.zero_le _⟩⟩
  | ⟨some l, r, S⟩ => by
      let c : Configuration := ⟨some l, r, S⟩
      let d := stepAux (program l) r S
      have hd : potential d < potential c := active_step_decreases l r S
      let rest := haltRun d
      have first : StateTransition.EvalsToInTime (step program) c (some d) 1 :=
        ⟨⟨1, rfl⟩, le_rfl⟩
      have both := StateTransition.EvalsToInTime.trans (step program) 1 (potential d)
        c d rest.result first rest.execution
      refine ⟨rest.result, rest.halted, { both with steps_le_m := ?_ }⟩
      change both.steps ≤ potential c
      exact both.steps_le_m.trans (by omega)
termination_by c => potential c

/-- Exact initial potential in the benchmark's tagged-pair encoding. -/
theorem initial_potential (input : Word × Word) :
    potential (Turing.initList machine (certificateEncoding.encode input)) =
      160 * (certificateEncoding.encode input).length + 17 := by
  simp [potential, tapeWeight, labelRank, Turing.initList, machine]
  omega

/-- Every encoded input, including malformed formula words and arbitrary
certificates, reaches a halted configuration within a linear number of actual
TM2 transitions. The identity of its Boolean answer is a separate theorem. -/
theorem machine_halts_within (input : Word × Word) :
    ∃ result : Configuration, result.l = none ∧
      Nonempty (StateTransition.EvalsToInTime (step program)
        (Turing.initList machine (certificateEncoding.encode input)) (some result)
        (160 * (certificateEncoding.encode input).length + 17)) := by
  let h := haltRun (Turing.initList machine (certificateEncoding.encode input))
  refine ⟨h.result, h.halted, ⟨?_⟩⟩
  simpa only [initial_potential] using h.execution

end Complexity.SatTM

#print axioms Complexity.SatTM.active_step_decreases

#print axioms Complexity.SatTM.haltRun
#print axioms Complexity.SatTM.initial_potential
#print axioms Complexity.SatTM.machine_halts_within
