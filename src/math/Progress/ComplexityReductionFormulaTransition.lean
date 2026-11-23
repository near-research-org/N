import ComplexityReductionStatement
import ComplexityReductionTableau

/-! The Boolean macrostep dispatches on the actual finite TM2 label. A halted
configuration is copied exactly, matching the fixed-horizon padded semantics;
a live label selects the concrete compiled statement from the program. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
open Turing.TM2
noncomputable section

/-- Fixed scratch allocation for one transition of the original machine. -/
def machineSlots (tm : Turing.FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => statementSlots (tm.m l))

theorem statementSlots_le_machineSlots (tm : Turing.FinTM2) (l : tm.Λ) :
    statementSlots (tm.m l) ≤ machineSlots tm := by
  letI := tm.ΛFin
  exact Finset.le_sup (f := fun l : tm.Λ => statementSlots (tm.m l)) (Finset.mem_univ l)

/-- Actual label dispatch, including the exact already-halted case. -/
def transitionFormula {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (old out base : ℕ) : Formula :=
  selectedFormula (vars old).label (fun i =>
    match v.label.symm i with
    | none => terminalPrimitive v (vars old) (vars out) (fun _ => none)
    | some l => statementFormula v vars (tm.m l) old out base)

theorem paddedStep_label_none (tm : Turing.FinTM2) (c : tm.Cfg)
    (hl : c.l = none) : paddedStep tm c = c := by
  rcases c with ⟨label, state, tapes⟩
  change label = none at hl
  subst label
  rfl

theorem paddedStep_label_some (tm : Turing.FinTM2) (c : tm.Cfg) (l : tm.Λ)
    (hl : c.l = some l) : paddedStep tm c = stepAux (tm.m l) c.var c.stk := by
  rcases c with ⟨label, state, tapes⟩
  change label = some l at hl
  subst label
  rfl

private theorem cfg_eq_of_fields {tm : Turing.FinTM2} (c d : tm.Cfg)
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : c.stk = d.stk) : c = d := by
  cases c
  cases d
  cases hl
  cases hv
  cases hs
  rfl

/-- On an already halted input, the formula accepts exactly an unchanged
configuration, rather than another state with only the same output tape. -/
theorem transitionFormula_halted_iff {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (a : ℕ → Bool) (cfg : ℕ → tm.Cfg)
    (encodes : ∀ i, EncodesConfig v (vars i) a (cfg i))
    (bounded : ∀ i k, ((cfg i).stk k).length ≤ H)
    (old out base : ℕ) (halted : (cfg old).l = none) :
    (transitionFormula v vars old out base).eval a = true ↔ cfg out = cfg old := by
  rw [transitionFormula, eval_selectedFormula a _ _ _ (encodes old).2.1]
  simp only [Equiv.symm_apply_apply, halted]
  rw [eval_terminalPrimitive v _ _ (fun _ => none) a _ _
    (encodes old) (encodes out) (bounded old) (bounded out)]
  constructor
  · rintro ⟨hv, hs, hl⟩
    exact cfg_eq_of_fields _ _ (hl.trans halted.symm) hv hs
  · intro h
    rw [h]
    exact ⟨rfl, rfl, halted⟩

/-- Every satisfying macrostep formula is the original machine's genuine
transition, with only terminal padding added. Scratch configurations are
explicitly encoded and bounded, as required by the primitive formulas. -/
theorem transitionFormula_sound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (a : ℕ → Bool) (cfg : ℕ → tm.Cfg)
    (encodes : ∀ i, EncodesConfig v (vars i) a (cfg i))
    (bounded : ∀ i k, ((cfg i).stk k).length ≤ H)
    (old out base : ℕ)
    (holds : (transitionFormula v vars old out base).eval a = true) :
    cfg out = paddedStep tm (cfg old) := by
  cases hl : (cfg old).l with
  | none =>
      rw [paddedStep_label_none tm _ hl]
      exact (transitionFormula_halted_iff v vars a cfg encodes bounded old out base hl).mp holds
  | some l =>
      rw [transitionFormula, eval_selectedFormula a _ _ _ (encodes old).2.1] at holds
      simp only [Equiv.symm_apply_apply, hl] at holds
      rw [paddedStep_label_some tm _ l hl]
      exact statementFormula_sound v vars a cfg encodes bounded (tm.m l) old out base holds

end
end Complexity.Reduction

#print axioms Complexity.Reduction.statementSlots_le_machineSlots
#print axioms Complexity.Reduction.transitionFormula_halted_iff
#print axioms Complexity.Reduction.transitionFormula_sound
