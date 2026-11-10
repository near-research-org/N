import ComplexityTMFormula
import ComplexityTMInitialization
import ComplexityTMCleanup
import ComplexityTMTime

set_option backward.isDefEq.respectTransparency false

/-! Actual-machine rejection of malformed prefix syntax, using the proved
parser and exact executions of valid subformulas. -/
namespace Complexity.SatTM
open Turing.TM2

/-- A reached rejection state, retaining the original output tape for cleanup. -/
def RejectsTo (start : Configuration) (output : Word) : Prop :=
  ∃ finish : Configuration, finish.l = some .clearInput ∧ finish.var.value = false ∧
    finish.stk .output = output ∧
    Nonempty (StateTransition.EvalsTo (step program) start (some finish))

theorem RejectsTo.prepend {start middle : Configuration} {output : Word}
    (h : StateTransition.EvalsTo (step program) start (some middle))
    (rest : RejectsTo middle output) : RejectsTo start output := by
  obtain ⟨finish, hl, hv, ho, ⟨run⟩⟩ := rest
  exact ⟨finish, hl, hv, ho, ⟨StateTransition.EvalsTo.trans (step program) _ _ _ h run⟩⟩

@[simp] theorem formulaView_output (base : ∀ k, List (Alphabet k))
    (word certificate : Word) (frames : List Frame) :
    formulaView base word certificate frames .output = base .output := rfl

@[simp] theorem variableView_output (base : ∀ k, List (Alphabet k))
    (word certificate saved : Word) : variableView base word certificate saved .output = base .output := rfl

theorem empty_formula_rejects (base : ∀ k, List (Alphabet k))
    (certificate : Word) (frames : List Frame) (r : Registers) :
    RejectsTo ⟨some .readFirst, r, formulaView base [] certificate frames⟩ (base .output) := by
  refine ⟨⟨some .clearInput, { r with bit := none, value := false },
    formulaView base [] certificate frames⟩, rfl, rfl, rfl, ⟨⟨1, ?_⟩⟩⟩
  simp [flip, step, program, stepAux, reject, jump]

theorem one_bit_formula_rejects (base : ∀ k, List (Alphabet k)) (a : Bool)
    (certificate : Word) (frames : List Frame) (r : Registers) :
    RejectsTo ⟨some .readFirst, r, formulaView base [a] certificate frames⟩ (base .output) := by
  refine ⟨⟨some .clearInput, { r with first := a, bit := none, value := false },
    formulaView base [] certificate frames⟩, rfl, rfl, rfl, ⟨⟨2, ?_⟩⟩⟩
  cases a <;> simp [Function.iterate_succ_apply, flip, step, program, stepAux, reject, jump]
  all_goals rfl

/-- Every failed unary parse consists entirely of true bits, without a terminator. -/
theorem parseUnary_none_shape (word : Word) (h : parseUnary word = none) :
    word = List.replicate word.length true := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
      cases a with
      | false => simp [parseUnary] at h
      | true =>
          have ht : parseUnary tail = none := by
            cases hp : parseUnary tail with
            | none => rfl
            | some pair => rcases pair with ⟨i, rest⟩; simp [parseUnary, hp] at h
          simpa [List.replicate_succ] using congrArg (List.cons true) (ih ht)

/-- All arbitrary-length unterminated unary indices reach rejection, including
indices longer than the certificate. -/
theorem unterminated_index_rejects (base : ∀ k, List (Alphabet k)) (i : ℕ)
    (certificate saved : Word) (r : Registers) :
    RejectsTo ⟨some .readIndex, r, variableView base (List.replicate i true) certificate saved⟩
      (base .output) := by
  induction i generalizing certificate saved r with
  | zero =>
      refine ⟨⟨some .clearInput, { r with bit := none, value := false },
        variableView base [] certificate saved⟩, rfl, rfl, rfl, ⟨⟨1, ?_⟩⟩⟩
      simpa [flip] using index_missing_terminator_step base r certificate saved
  | succ i ih =>
      cases certificate with
      | nil =>
          have first : StateTransition.EvalsTo (step program)
              ⟨some .readIndex, r, variableView base (List.replicate (i+1) true) [] saved⟩
              (some ⟨some .readIndex, { r with bit := none },
                variableView base (List.replicate i true) [] saved⟩) := by
            refine ⟨1, ?_⟩
            simpa [flip, List.replicate_succ] using
              index_empty_certificate_step base r (List.replicate i true) saved
          exact RejectsTo.prepend first (ih [] saved { r with bit := none })
      | cons bit certificate =>
          have first : StateTransition.EvalsTo (step program)
              ⟨some .readIndex, r, variableView base (List.replicate (i+1) true) (bit :: certificate) saved⟩
              (some ⟨some .readIndex, { r with bit := some bit },
                variableView base (List.replicate i true) certificate (bit :: saved)⟩) := by
            refine ⟨1, ?_⟩
            simpa [flip, List.replicate_succ] using
              index_saved_step base r (List.replicate i true) certificate saved bit
          exact RejectsTo.prepend first (ih certificate (bit :: saved) { r with bit := some bit })

/-- With enough parser fuel, every failure is an actual machine rejection.
A successfully parsed left operand is evaluated by the proved formula run;
its malformed right operand is then handled by induction. -/
theorem parser_failure_rejects (fuel : ℕ) (word : Word)
    (hlen : word.length ≤ fuel) (hbad : parseFormula fuel word = none)
    (base : ∀ k, List (Alphabet k)) (certificate : Word) (frames : List Frame) (r : Registers) :
    RejectsTo ⟨some .readFirst, r, formulaView base word certificate frames⟩ (base .output) := by
  induction fuel generalizing word frames r with
  | zero =>
      have hw : word = [] := List.length_eq_zero_iff.mp (by omega)
      subst word
      exact empty_formula_rejects base certificate frames r
  | succ fuel ih =>
      cases word with
      | nil => exact empty_formula_rejects base certificate frames r
      | cons a tail =>
          cases tail with
          | nil => exact one_bit_formula_rejects base a certificate frames r
          | cons b tail =>
              have htlen : tail.length ≤ fuel := by
                simp only [List.length_cons] at hlen
                omega
              cases a <;> cases b
              · cases hu : parseUnary tail with
                | none =>
                    have shape := parseUnary_none_shape tail hu
                    have head := headerRun base false false tail certificate frames r
                    have body : RejectsTo
                        ⟨some .readIndex, headerRegisters r false false,
                          formulaView base tail certificate frames⟩ (base .output) := by
                      rw [shape]
                      simpa [formulaView] using unterminated_index_rejects
                        (Function.update base .frames frames) tail.length certificate []
                        (headerRegisters r false false)
                    exact RejectsTo.prepend head.toEvalsTo body
                | some pair => rcases pair with ⟨i, rest⟩; simp [parseFormula, hu] at hbad
              · have hp : parseFormula fuel tail = none := by
                  cases h : parseFormula fuel tail with
                  | none => rfl
                  | some pair => rcases pair with ⟨p, rest⟩; simp [parseFormula, h] at hbad
                have head := headerRun base false true tail certificate frames r
                exact RejectsTo.prepend head.toEvalsTo
                  (ih tail htlen hp (.neg :: frames) (headerRegisters r false true))
              · cases hp : parseFormula fuel tail with
                | none =>
                    have head := headerRun base true false tail certificate frames r
                    exact RejectsTo.prepend head.toEvalsTo
                      (ih tail htlen hp (.andFirst :: frames) (headerRegisters r true false))
                | some pair =>
                    rcases pair with ⟨p, rest⟩
                    have he := parseFormula_sound fuel tail rest p hp
                    have hrestlen : rest.length ≤ fuel := by
                      have hh := congrArg List.length he
                      simp only [List.length_append] at hh
                      omega
                    have hq : parseFormula fuel rest = none := by
                      cases h : parseFormula fuel rest with
                      | none => rfl
                      | some pair => rcases pair with ⟨q, rest'⟩; simp [parseFormula, hp, h] at hbad
                    let left := evalRegisters p (headerRegisters r true false) certificate
                    have head := headerRun base true false tail certificate frames r
                    have leftRun := formulaRun p base rest certificate (.andFirst :: frames)
                      (headerRegisters r true false)
                    rw [← he] at leftRun
                    have leftReturn := firstReturnRun base false rest certificate frames left
                    have rightReject := ih rest hrestlen hq (.andSecond left.value :: frames)
                      (firstRegisters left false)
                    exact RejectsTo.prepend head.toEvalsTo
                      (RejectsTo.prepend leftRun.toEvalsTo
                        (RejectsTo.prepend leftReturn.toEvalsTo rightReject))
              · cases hp : parseFormula fuel tail with
                | none =>
                    have head := headerRun base true true tail certificate frames r
                    exact RejectsTo.prepend head.toEvalsTo
                      (ih tail htlen hp (.orFirst :: frames) (headerRegisters r true true))
                | some pair =>
                    rcases pair with ⟨p, rest⟩
                    have he := parseFormula_sound fuel tail rest p hp
                    have hrestlen : rest.length ≤ fuel := by
                      have hh := congrArg List.length he
                      simp only [List.length_append] at hh
                      omega
                    have hq : parseFormula fuel rest = none := by
                      cases h : parseFormula fuel rest with
                      | none => rfl
                      | some pair => rcases pair with ⟨q, rest'⟩; simp [parseFormula, hp, h] at hbad
                    let left := evalRegisters p (headerRegisters r true true) certificate
                    have head := headerRun base true true tail certificate frames r
                    have leftRun := formulaRun p base rest certificate (.orFirst :: frames)
                      (headerRegisters r true true)
                    rw [← he] at leftRun
                    have leftReturn := firstReturnRun base true rest certificate frames left
                    have rightReject := ih rest hrestlen hq (.orSecond left.value :: frames)
                      (firstRegisters left true)
                    exact RejectsTo.prepend head.toEvalsTo
                      (RejectsTo.prepend leftRun.toEvalsTo
                        (RejectsTo.prepend leftReturn.toEvalsTo rightReject))

/-- A complete formula followed by any nonempty suffix is rejected. -/
theorem trailing_formula_rejects (base : ∀ k, List (Alphabet k)) (suffix certificate : Word)
    (hn : suffix ≠ []) (r : Registers) :
    RejectsTo ⟨some .returnValue, r, formulaView base suffix certificate []⟩ (base .output) := by
  cases suffix with
  | nil => contradiction
  | cons b tail =>
      refine ⟨⟨some .clearInput, { r with frame := none, bit := some b, value := false },
        formulaView base (b :: tail) certificate []⟩, rfl, rfl, rfl, ⟨⟨2, ?_⟩⟩⟩
      simp [Function.iterate_succ_apply, flip, step, program, returnStatement, stepAux, reject, jump]

/-- The verified decoder's entire failure case is rejected by the concrete
machine, including both incomplete formulas and trailing extra input. -/
theorem decoder_failure_rejects (word : Word) (h : decodeFormula word = none)
    (certificate : Word) :
    RejectsTo ⟨some .readFirst, initial, readyTapes word certificate⟩ [] := by
  have view (w : Word) : formulaView emptyTapes w certificate [] = readyTapes w certificate := by
    funext k; cases k <;> rfl
  cases hp : parseFormula word.length word with
  | none =>
      have bad := parser_failure_rejects word.length word le_rfl hp emptyTapes certificate [] initial
      simpa only [view, emptyTapes] using bad
  | some pair =>
      rcases pair with ⟨f, suffix⟩
      have hn : suffix ≠ [] := by
        intro he; subst suffix
        simp [decodeFormula, hp] at h
      have he := parseFormula_sound word.length word suffix f hp
      have body := formulaRun f emptyTapes suffix certificate [] initial
      rw [← he] at body
      have tail := trailing_formula_rejects emptyTapes suffix certificate hn
        (evalRegisters f initial certificate)
      have bad := RejectsTo.prepend body.toEvalsTo tail
      simpa only [view, emptyTapes] using bad

private theorem bind_step_none_iterate (n : ℕ) :
    (flip Option.bind (step program))^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Function.iterate_succ_apply, flip] using ih

/-- Any witnessed execution ending at a configuration uses at most the initial
potential. This upgrades semantic executions to the already proved global
machine bound without assuming a simulation or a cost oracle. -/
theorem execution_steps_le_potential {start finish : Configuration}
    (run : StateTransition.EvalsTo (step program) start (some finish)) :
    run.steps ≤ potential start := by
  have bound : ∀ n (a b : Configuration),
      (flip Option.bind (step program))^[n] (some a) = some b → n ≤ potential a := by
    intro n
    induction n with
    | zero => intro a b h; exact Nat.zero_le _
    | succ n ih =>
        intro a b h
        rcases a with ⟨l, r, tapes⟩
        rw [Function.iterate_succ_apply] at h
        cases l with
        | none => simp [flip, step, bind_step_none_iterate] at h
        | some l =>
            change (flip Option.bind (step program))^[n]
              (some (stepAux (program l) r tapes)) = some b at h
            have hr := ih _ _ h
            have hd := active_step_decreases l r tapes
            omega
  exact bound run.steps start finish run.evals_in_steps

/-- Every malformed input executes to the exact output-only false halt state,
within the same linear machine-step budget used for valid inputs. -/
noncomputable def malformedRun (word certificate : Word) (h : decodeFormula word = none) :
    Turing.TM2OutputsInTime machine (certificateEncoding.encode (word, certificate))
      (some (Computability.encodeBool false))
      (160 * (certificateEncoding.encode (word, certificate)).length + 17) := by
  have start := initializationRun word certificate
  let bad := Classical.choose (decoder_failure_rejects word h certificate)
  have props := Classical.choose_spec (decoder_failure_rejects word h certificate)
  have hl : bad.l = some .clearInput := props.1
  have hv : bad.var.value = false := props.2.1
  have ho : bad.stk .output = [] := props.2.2.1
  let body := Classical.choice props.2.2.2
  have front := StateTransition.EvalsTo.trans (step program) _ _ _ start.toEvalsTo body
  have clean := cleanupRun bad.stk bad.var
  have bad_eq : bad = ⟨some .clearInput, bad.var, bad.stk⟩ := by
    calc
      bad = ⟨bad.l, bad.var, bad.stk⟩ := rfl
      _ = ⟨some .clearInput, bad.var, bad.stk⟩ := by rw [hl]
  rw [← bad_eq] at clean
  have all := StateTransition.EvalsTo.trans (step program) _ _ _ front clean.toEvalsTo
  have bound : all.steps ≤ 160 * (certificateEncoding.encode (word, certificate)).length + 17 := by
    have hh := execution_steps_le_potential all
    simpa only [initial_potential] using hh
  have bounded : StateTransition.EvalsToInTime (step program)
      (Turing.initList machine (certificateEncoding.encode (word, certificate)))
      (some ⟨none, initial, outputTapes bad.stk bad.var.value⟩)
      (160 * (certificateEncoding.encode (word, certificate)).length + 17) :=
    { all with steps_le_m := bound }
  have output_eq : (⟨none, initial, outputTapes bad.stk bad.var.value⟩ : Configuration) =
      Turing.haltList machine (Computability.encodeBool false) := by
    congr 1
    funext k
    cases k <;> simp [outputTapes, Turing.haltList, machine, Computability.encodeBool, hv, ho]
  rw [output_eq] at bounded
  exact bounded

theorem correct_when_malformed (word certificate : Word) (h : decodeFormula word = none) :
    Nonempty (Turing.TM2OutputsInTime machine (certificateEncoding.encode (word, certificate))
      (some (Computability.encodeBool (satVerifier (word, certificate))))
      (160 * (certificateEncoding.encode (word, certificate)).length + 17)) := by
  simpa [satVerifier, h] using Nonempty.intro (malformedRun word certificate h)

end Complexity.SatTM

#print axioms Complexity.SatTM.parseUnary_none_shape
#print axioms Complexity.SatTM.unterminated_index_rejects

#print axioms Complexity.SatTM.parser_failure_rejects

#print axioms Complexity.SatTM.decoder_failure_rejects
#print axioms Complexity.SatTM.execution_steps_le_potential
#print axioms Complexity.SatTM.malformedRun
#print axioms Complexity.SatTM.correct_when_malformed
