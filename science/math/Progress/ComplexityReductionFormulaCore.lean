import ComplexityReductionCompleteTransition
import ComplexityReductionCompleteAssignments
import ComplexityReductionCompleteTableauStorage

/-! A single concrete Boolean formula for every allocated configuration and
all successive transitions of a bounded TM2 tableau. Finite row validity
constructs the actual configurations used by macrostep soundness. Initial
and terminal constraints are deliberately separate formulas. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
noncomputable section

/-- Total configuration-slot addressing. All allocated indices retain their
ordinary value; the modulo only extends the finite family to all naturals. -/
def coreSlot (tm : Turing.FinTM2) (T n : ℕ) :
    Fin (tableauSlotCount T (machineSlots tm)) :=
  ⟨n % tableauSlotCount T (machineSlots tm),
    Nat.mod_lt _ (tableauSlotCount_pos T (machineSlots tm))⟩

@[simp] theorem coreSlot_val (tm : Turing.FinTM2) (T n : ℕ) :
    (coreSlot tm T n).val = n % tableauSlotCount T (machineSlots tm) := rfl

theorem coreSlot_of_lt (tm : Turing.FinTM2) (T n : ℕ)
    (hn : n < tableauSlotCount T (machineSlots tm)) :
    coreSlot tm T n = ⟨n, hn⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hn

/-- Concrete mixed-radix addresses for every configuration slot. All field
widths come from the fixed machine's vocabulary. -/
def coreVars {tm : Turing.FinTM2} (v : Vocabulary tm) (H T n : ℕ) : ConfigVars v H :=
  packedConfigVars v H (vocabularyWidth v)
    (registers_le_vocabularyWidth v) (labels_le_vocabularyWidth v)
    (symbols_le_vocabularyWidth v) (coreSlot tm T n)

/-- Allocated finite rows use exactly their original packed field addresses. -/
theorem coreVars_at {tm : Turing.FinTM2} (v : Vocabulary tm) (H T : ℕ)
    (row : Fin (tableauSlotCount T (machineSlots tm))) :
    coreVars v H T row.val = packedConfigVars v H (vocabularyWidth v)
      (registers_le_vocabularyWidth v) (labels_le_vocabularyWidth v)
      (symbols_le_vocabularyWidth v) row := by
  unfold coreVars
  rw [coreSlot_of_lt tm T row.val row.isLt]

/-- Constrain every main/scratch configuration and every actual macrostep. -/
def coreFormula {tm : Turing.FinTM2} (v : Vocabulary tm) (H T : ℕ) : Formula :=
  .conj
    (allFin (fun row : Fin (tableauSlotCount T (machineSlots tm)) =>
      configValidity v (packedConfigVars v H (vocabularyWidth v)
        (registers_le_vocabularyWidth v) (labels_le_vocabularyWidth v)
        (symbols_le_vocabularyWidth v) row)))
    (allFin (fun t : Fin T => transitionFormula v (coreVars v H T)
      t.val (t.val + 1) ((T + 1) + t.val * machineSlots tm)))

/-- Every variable is within the explicit finite rectangle; its size is a
polynomial in height and time for the fixed verifier. -/
theorem coreVars_bound {tm : Turing.FinTM2} (v : Vocabulary tm) (H T n : ℕ) :
    ConfigVarsBound (coreVars v H T n)
      (tableauSlotCount T (machineSlots tm) * (2 + v.tapes * H) * vocabularyWidth v) :=
  packedConfigVars_bound v H (vocabularyWidth v)
    (registers_le_vocabularyWidth v) (labels_le_vocabularyWidth v)
    (symbols_le_vocabularyWidth v) (coreSlot tm T n)

/-- Arbitrary satisfying bits decode to actual bounded TM2 configurations
whose successive main rows are genuine padded machine transitions. There is
no assumed configuration encoding or transition-table relation. -/
theorem coreFormula_sound {tm : Turing.FinTM2} (v : Vocabulary tm) (H T : ℕ)
    (a : ℕ → Bool) (holds : (coreFormula v H T).eval a = true) :
    ∃ cfg : ℕ → tm.Cfg,
      (∀ i, EncodesConfig v (coreVars v H T i) a (cfg i)) ∧
      (∀ i k, ((cfg i).stk k).length ≤ H) ∧
      (∀ t : Fin T, cfg (t.val + 1) = paddedStep tm (cfg t.val)) := by
  classical
  simp only [coreFormula, Formula.eval, Bool.and_eq_true, eval_allFin] at holds
  have valid : ∀ row : Fin (tableauSlotCount T (machineSlots tm)),
      ∃ c : tm.Cfg,
        EncodesConfig v (packedConfigVars v H (vocabularyWidth v)
          (registers_le_vocabularyWidth v) (labels_le_vocabularyWidth v)
          (symbols_le_vocabularyWidth v) row) a c ∧
        ∀ k, (c.stk k).length ≤ H := by
    intro row
    exact (eval_configValidity v _ a).mp (holds.1 row)
  choose cfgFin henc hbounded using valid
  let cfg : ℕ → tm.Cfg := fun i => cfgFin (coreSlot tm T i)
  have encodes : ∀ i, EncodesConfig v (coreVars v H T i) a (cfg i) := by
    intro i
    exact henc (coreSlot tm T i)
  have bounded : ∀ i k, ((cfg i).stk k).length ≤ H := by
    intro i k
    exact hbounded (coreSlot tm T i) k
  refine ⟨cfg, encodes, bounded, ?_⟩
  intro t
  exact transitionFormula_sound v (coreVars v H T) a cfg encodes bounded
    t.val (t.val + 1) ((T + 1) + t.val * machineSlots tm) (holds.2 t)

end
end Complexity.Reduction

#print axioms Complexity.Reduction.coreSlot_of_lt
#print axioms Complexity.Reduction.coreVars_bound
#print axioms Complexity.Reduction.coreFormula_sound
