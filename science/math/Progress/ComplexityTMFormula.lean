import ComplexityTMVariable

set_option backward.isDefEq.respectTransparency false

/-! Actual finite-machine evaluation of every encoded propositional formula.
Continuation frames are preserved, so executions compose recursively. -/
namespace Complexity.SatTM
open Turing.TM2

def formulaView (base : ∀ k, List (Alphabet k)) (input certificate : Word)
    (frames : List Frame) : ∀ k, List (Alphabet k) :=
  variableView (Function.update base .frames frames) input certificate []

@[simp] theorem formulaView_parse (base : ∀ k, List (Alphabet k)) (input certificate : Word)
    (frames : List Frame) : formulaView base input certificate frames .parse = input := rfl
@[simp] theorem formulaView_frames (base : ∀ k, List (Alphabet k)) (input certificate : Word)
    (frames : List Frame) : formulaView base input certificate frames .frames = frames := rfl

@[simp] theorem formulaView_update_parse (base : ∀ k, List (Alphabet k))
    (input certificate : Word) (frames : List Frame) (input' : Word) :
    Function.update (formulaView base input certificate frames) .parse input' =
      formulaView base input' certificate frames := by
  funext k; cases k <;> rfl

@[simp] theorem formulaView_update_frames (base : ∀ k, List (Alphabet k))
    (input certificate : Word) (frames frames' : List Frame) :
    Function.update (formulaView base input certificate frames) .frames frames' =
      formulaView base input certificate frames' := by
  funext k; cases k <;> rfl

def headerRegisters (r : Registers) (a b : Bool) : Registers :=
  { r with first := a, bit := some b }

def headerLabel : Bool → Bool → Label
  | false, false => .readIndex
  | _, _ => .readFirst

def headerFrames : Bool → Bool → List Frame → List Frame
  | false, false, fs => fs
  | false, true, fs => .neg :: fs
  | true, false, fs => .andFirst :: fs
  | true, true, fs => .orFirst :: fs

/-- Two actual machine transitions consume a constructor's two-bit prefix. -/
def headerRun (base : ∀ k, List (Alphabet k)) (a b : Bool)
    (suffix certificate : Word) (frames : List Frame) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .readFirst, r, formulaView base (a :: b :: suffix) certificate frames⟩
      (some ⟨some (headerLabel a b), headerRegisters r a b,
        formulaView base suffix certificate (headerFrames a b frames)⟩) 2 := by
  refine ⟨⟨2, ?_⟩, le_rfl⟩
  cases a <;> cases b <;>
    simp [Function.iterate_succ_apply, flip, step, program, stepAux, jump,
      headerLabel, headerFrames, headerRegisters]
  all_goals rfl

def negateRegisters (r : Registers) : Registers :=
  { r with frame := some .neg, value := !r.value }

def negReturnRun (base : ∀ k, List (Alphabet k))
    (suffix certificate : Word) (frames : List Frame) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .returnValue, r, formulaView base suffix certificate (.neg :: frames)⟩
      (some ⟨some .returnValue, negateRegisters r,
        formulaView base suffix certificate frames⟩) 1 := by
  refine ⟨⟨1, ?_⟩, le_rfl⟩
  simp [flip, step, program, returnStatement, stepAux, jump, negateRegisters]

def firstRegisters (r : Registers) (disjunction : Bool) : Registers :=
  { r with frame := some (if disjunction then .orFirst else .andFirst) }

def secondFrame (disjunction value : Bool) : Frame :=
  if disjunction then .orSecond value else .andSecond value

def firstReturnRun (base : ∀ k, List (Alphabet k)) (disjunction : Bool)
    (suffix certificate : Word) (frames : List Frame) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .returnValue, r, formulaView base suffix certificate
        ((if disjunction then .orFirst else .andFirst) :: frames)⟩
      (some ⟨some .readFirst, firstRegisters r disjunction,
        formulaView base suffix certificate (secondFrame disjunction r.value :: frames)⟩) 1 := by
  refine ⟨⟨1, ?_⟩, le_rfl⟩
  cases disjunction <;>
    simp [flip, step, program, returnStatement, stepAux, jump, firstRegisters, secondFrame]
  all_goals rfl

def secondRegisters (r : Registers) (disjunction leftValue : Bool) : Registers :=
  { r with frame := some (secondFrame disjunction leftValue), value := if disjunction then leftValue || r.value else leftValue && r.value }

def secondReturnRun (base : ∀ k, List (Alphabet k)) (disjunction leftValue : Bool)
    (suffix certificate : Word) (frames : List Frame) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .returnValue, r,
        formulaView base suffix certificate (secondFrame disjunction leftValue :: frames)⟩
      (some ⟨some .returnValue, secondRegisters r disjunction leftValue,
        formulaView base suffix certificate frames⟩) 1 := by
  refine ⟨⟨1, ?_⟩, le_rfl⟩
  cases disjunction <;> cases leftValue <;>
    simp [flip, step, program, returnStatement, stepAux, jump, secondRegisters, secondFrame]
  all_goals rfl

/-- Register effects of evaluating a formula, including its finite continuations. -/
def evalRegisters : Formula → Registers → Word → Registers
  | .var i, r, cert => variableRegisters (headerRegisters r false false) (cert[i]?.getD false)
  | .neg p, r, cert => negateRegisters (evalRegisters p (headerRegisters r false true) cert)
  | .conj p q, r, cert =>
      let left := evalRegisters p (headerRegisters r true false) cert
      secondRegisters (evalRegisters q (firstRegisters left false) cert) false left.value
  | .disj p q, r, cert =>
      let left := evalRegisters p (headerRegisters r true true) cert
      secondRegisters (evalRegisters q (firstRegisters left true) cert) true left.value

/-- Actual transition budget, including constructor reads and continuation steps. -/
def evalBudget : Formula → ℕ
  | .var i => 2 * i + 4
  | .neg p => evalBudget p + 3
  | .conj p q => evalBudget p + evalBudget q + 4
  | .disj p q => evalBudget p + evalBudget q + 4

theorem evalRegisters_value (f : Formula) (r : Registers) (certificate : Word) :
    (evalRegisters f r certificate).value = f.evalCertificate certificate := by
  induction f generalizing r with
  | var i => rfl
  | neg p ih =>
      change Bool.not (evalRegisters p (headerRegisters r false true) certificate).value = Bool.not (p.evalCertificate certificate)
      rw [ih]
  | conj p q ihp ihq =>
      simp only [evalRegisters, secondRegisters, Bool.false_eq_true, ↓reduceIte]
      rw [ihq, ihp]
      rfl
  | disj p q ihp ihq =>
      simp only [evalRegisters, secondRegisters, ↓reduceIte]
      rw [ihq, ihp]
      rfl

/-- Arbitrary encoded formulas execute correctly under arbitrary existing
continuations. Only the formula's prefix is consumed; the certificate and all
other stacks are preserved. -/
noncomputable def formulaRun (f : Formula) (base : ∀ k, List (Alphabet k))
    (suffix certificate : Word) (frames : List Frame) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .readFirst, r, formulaView base (f.encode ++ suffix) certificate frames⟩
      (some ⟨some .returnValue, evalRegisters f r certificate,
        formulaView base suffix certificate frames⟩)
      (evalBudget f) := by
  induction f generalizing suffix frames r with
  | var i =>
      have head := headerRun base false false (List.replicate i true ++ false :: suffix)
        certificate frames r
      have body := variableRun (Function.update base .frames frames) i suffix certificate
        (headerRegisters r false false)
      have both := StateTransition.EvalsToInTime.trans (step program) 2 (2*i+2) _ _ _ head body
      simpa [Formula.encode, formulaView, headerFrames, headerLabel, evalRegisters,
        evalBudget, List.append_assoc, Nat.add_assoc] using both
  | neg p ih =>
      have head := headerRun base false true (p.encode ++ suffix) certificate frames r
      have body := ih suffix (.neg :: frames) (headerRegisters r false true)
      have ret := negReturnRun base suffix certificate frames
        (evalRegisters p (headerRegisters r false true) certificate)
      have first := StateTransition.EvalsToInTime.trans (step program) 2 (evalBudget p) _ _ _ head body
      have both := StateTransition.EvalsToInTime.trans (step program) _ 1 _ _ _ first ret
      convert both using 1 <;>
        simp [Formula.encode, headerFrames, headerLabel, evalRegisters, evalBudget,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega
  | conj p q ihp ihq =>
      let left := evalRegisters p (headerRegisters r true false) certificate
      have head := headerRun base true false (p.encode ++ (q.encode ++ suffix)) certificate frames r
      have pRun := ihp (q.encode ++ suffix) (.andFirst :: frames) (headerRegisters r true false)
      have pRet := firstReturnRun base false (q.encode ++ suffix) certificate frames left
      have qRun := ihq suffix (.andSecond left.value :: frames) (firstRegisters left false)
      have qRet := secondReturnRun base false left.value suffix certificate frames
        (evalRegisters q (firstRegisters left false) certificate)
      have h1 := StateTransition.EvalsToInTime.trans (step program) 2 (evalBudget p) _ _ _ head pRun
      have h2 := StateTransition.EvalsToInTime.trans (step program) _ 1 _ _ _ h1 pRet
      have h3 := StateTransition.EvalsToInTime.trans (step program) _ (evalBudget q) _ _ _ h2 qRun
      have both := StateTransition.EvalsToInTime.trans (step program) _ 1 _ _ _ h3 qRet
      convert both using 1 <;>
        simp [Formula.encode, headerFrames, headerLabel, secondFrame, evalRegisters, evalBudget,
          left, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega
  | disj p q ihp ihq =>
      let left := evalRegisters p (headerRegisters r true true) certificate
      have head := headerRun base true true (p.encode ++ (q.encode ++ suffix)) certificate frames r
      have pRun := ihp (q.encode ++ suffix) (.orFirst :: frames) (headerRegisters r true true)
      have pRet := firstReturnRun base true (q.encode ++ suffix) certificate frames left
      have qRun := ihq suffix (.orSecond left.value :: frames) (firstRegisters left true)
      have qRet := secondReturnRun base true left.value suffix certificate frames
        (evalRegisters q (firstRegisters left true) certificate)
      have h1 := StateTransition.EvalsToInTime.trans (step program) 2 (evalBudget p) _ _ _ head pRun
      have h2 := StateTransition.EvalsToInTime.trans (step program) _ 1 _ _ _ h1 pRet
      have h3 := StateTransition.EvalsToInTime.trans (step program) _ (evalBudget q) _ _ _ h2 qRun
      have both := StateTransition.EvalsToInTime.trans (step program) _ 1 _ _ _ h3 qRet
      convert both using 1 <;>
        simp [Formula.encode, headerFrames, headerLabel, secondFrame, evalRegisters, evalBudget,
          left, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega

theorem evalBudget_le_encoded_length (f : Formula) : evalBudget f ≤ 2 * f.encode.length := by
  induction f with
  | var i => simp [evalBudget, Formula.encode]; omega
  | neg p ih => simp only [evalBudget, Formula.encode, List.length_append,
      List.length_cons, List.length_nil]; omega
  | conj p q ihp ihq => simp only [evalBudget, Formula.encode, List.length_append,
      List.length_cons, List.length_nil]; omega
  | disj p q ihp ihq => simp only [evalBudget, Formula.encode, List.length_append,
      List.length_cons, List.length_nil]; omega

/-- The verified concrete machine evaluates any encoded formula in at most
twice its bit length, independently of the certificate length and suffix. -/
noncomputable def formulaRun_linear (f : Formula) (base : ∀ k, List (Alphabet k))
    (suffix certificate : Word) (frames : List Frame) (r : Registers) :
    StateTransition.EvalsToInTime (step program)
      ⟨some .readFirst, r, formulaView base (f.encode ++ suffix) certificate frames⟩
      (some ⟨some .returnValue, evalRegisters f r certificate,
        formulaView base suffix certificate frames⟩)
      (2 * f.encode.length) := by
  have h := formulaRun f base suffix certificate frames r
  exact { h with steps_le_m := h.steps_le_m.trans (evalBudget_le_encoded_length f) }

end Complexity.SatTM

#print axioms Complexity.SatTM.headerRun
#print axioms Complexity.SatTM.negReturnRun
#print axioms Complexity.SatTM.firstReturnRun
#print axioms Complexity.SatTM.secondReturnRun

#print axioms Complexity.SatTM.evalRegisters_value
#print axioms Complexity.SatTM.formulaRun
#print axioms Complexity.SatTM.evalBudget_le_encoded_length

#print axioms Complexity.SatTM.formulaRun_linear
