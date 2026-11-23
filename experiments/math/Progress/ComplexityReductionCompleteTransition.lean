import ComplexityReductionComplete
import ComplexityReductionFormulaTransition

/-! Constructed scratch witnesses close the reverse direction of the actual
label-dispatched TM2 macrostep compiler. The storage and height requirements
are bounded by constants computed from the fixed finite program. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
open Turing.TM2
noncomputable section

/-- The actual live statement supplies its explicit primitive execution
witness; terminal padding needs no intermediate configuration. -/
def transitionWitness (tm : Turing.FinTM2) (c : tm.Cfg) : List tm.Cfg :=
  match c.l with
  | none => []
  | some l => statementWitness (tm.m l) c

/-- The finite program's maximum allocation covers every transition. -/
theorem transitionWitness_length (tm : Turing.FinTM2) (c : tm.Cfg) :
    (transitionWitness tm c).length ≤ machineSlots tm := by
  cases hl : c.l with
  | none => simp [transitionWitness, hl]
  | some l =>
      simpa only [transitionWitness, hl, statementWitness_length] using
        statementSlots_le_machineSlots tm l

/-- Every actual primitive witness, including unused branch scratch, fits
within the source height plus the fixed program's maximum push count. -/
theorem transitionWitness_height (tm : Turing.FinTM2) (c d : tm.Cfg)
    (hd : d ∈ transitionWitness tm c) (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length + machinePushes tm := by
  cases hl : c.l with
  | none => simp [transitionWitness, hl] at hd
  | some l =>
      have hm : d ∈ statementWitness (tm.m l) c := by
        simpa only [transitionWitness, hl] using hd
      exact (statementWitness_height (tm.m l) c d hm k).trans
        (Nat.add_le_add_left (pushes_le_machinePushes tm l) _)

theorem transitionWitness_bounded (tm : Turing.FinTM2) (c : tm.Cfg) (H : ℕ)
    (hbound : ∀ k, (c.stk k).length + machinePushes tm ≤ H)
    (d : tm.Cfg) (hd : d ∈ transitionWitness tm c) (k : tm.K) :
    (d.stk k).length ≤ H :=
  (transitionWitness_height tm c d hd k).trans (hbound k)

/-- Every genuine macrostep satisfies its formula after the explicitly
constructed scratch configurations have been put in their reserved slots. -/
theorem transitionFormula_complete {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (a : ℕ → Bool) (cfg : ℕ → tm.Cfg)
    (encodes : ∀ i, EncodesConfig v (vars i) a (cfg i))
    (bounded : ∀ i k, ((cfg i).stk k).length ≤ H)
    (old out base : ℕ)
    (scratch : Stores cfg base (transitionWitness tm (cfg old)))
    (result : cfg out = paddedStep tm (cfg old)) :
    (transitionFormula v vars old out base).eval a = true := by
  cases hl : (cfg old).l with
  | none =>
      apply (transitionFormula_halted_iff v vars a cfg encodes bounded old out base hl).mpr
      exact result.trans (paddedStep_label_none tm _ hl)
  | some l =>
      rw [transitionFormula, eval_selectedFormula a _ _ _ (encodes old).2.1]
      simp only [Equiv.symm_apply_apply, hl]
      apply statementFormula_complete v vars a cfg encodes bounded (tm.m l) old out base
      · simpa only [transitionWitness, hl] using scratch
      · exact result.trans (paddedStep_label_some tm _ l hl)

/-- With concrete execution scratch stored, the macrostep formula has both
semantic directions for the original machine, including terminal padding. -/
theorem transitionFormula_iff_execution {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (a : ℕ → Bool) (cfg : ℕ → tm.Cfg)
    (encodes : ∀ i, EncodesConfig v (vars i) a (cfg i))
    (bounded : ∀ i k, ((cfg i).stk k).length ≤ H)
    (old out base : ℕ)
    (scratch : Stores cfg base (transitionWitness tm (cfg old))) :
    (transitionFormula v vars old out base).eval a = true ↔
      cfg out = paddedStep tm (cfg old) :=
  ⟨transitionFormula_sound v vars a cfg encodes bounded old out base,
    transitionFormula_complete v vars a cfg encodes bounded old out base scratch⟩

end
end Complexity.Reduction

#print axioms Complexity.Reduction.transitionWitness_length
#print axioms Complexity.Reduction.transitionWitness_height
#print axioms Complexity.Reduction.transitionFormula_complete
#print axioms Complexity.Reduction.transitionFormula_iff_execution
