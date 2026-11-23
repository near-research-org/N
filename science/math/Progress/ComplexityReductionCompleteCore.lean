import ComplexityReductionFormulaCore
import ComplexityReductionCompleteTransition

/-! A complete bounded TM2 run fills one finite Boolean assignment across
all primary rows and disjoint transition scratch blocks. Every local formula
is then satisfied by the original machine's actual execution. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
noncomputable section

/-- Each transition's scratch is computed from its actual source row. -/
def coreWitness {tm : Turing.FinTM2} {time : ℕ}
    (rows : Fin (time + 1) → tm.Cfg) (t : Fin time) : List tm.Cfg :=
  transitionWitness tm (rows t.castSucc)

/-- Primary and intermediate configurations in the same finite slot layout
used by the global formula, extended periodically outside allocated slots. -/
def coreConfigurations {tm : Turing.FinTM2} {time : ℕ}
    (rows : Fin (time + 1) → tm.Cfg) (n : ℕ) : tm.Cfg :=
  tableauStore rows (coreWitness rows) (machineSlots tm)
    (n % tableauSlotCount time (machineSlots tm))

@[simp] theorem coreConfigurations_row {tm : Turing.FinTM2} {time : ℕ}
    (rows : Fin (time + 1) → tm.Cfg) (row : Fin (time + 1)) :
    coreConfigurations rows row.val = rows row :=
  tableauStore_mod_row rows (coreWitness rows) (machineSlots tm) row

/-- Every actual transition witness is stored without collision. -/
theorem coreConfigurations_stores {tm : Turing.FinTM2} {time : ℕ}
    (rows : Fin (time + 1) → tm.Cfg) (t : Fin time) :
    Stores (coreConfigurations rows) (tableauScratchBase (machineSlots tm) t)
      (transitionWitness tm (coreConfigurations rows t.val)) := by
  have hr := coreConfigurations_row rows t.castSucc
  change coreConfigurations rows t.val = rows t.castSucc at hr
  rw [hr]
  exact tableauStore_mod_stores rows (coreWitness rows) (machineSlots tm)
    (fun t => transitionWitness_length tm (rows t.castSucc)) t

/-- Explicit Boolean bits for every finite field of every allocated slot. -/
def coreAssignment {tm : Turing.FinTM2} (v : Vocabulary tm) (H : ℕ) {time : ℕ}
    (rows : Fin (time + 1) → tm.Cfg) : ℕ → Bool :=
  configAssignment v H (vocabularyWidth v) (registers_le_vocabularyWidth v)
    (labels_le_vocabularyWidth v) (symbols_le_vocabularyWidth v)
    (fun slot : Fin (tableauSlotCount time (machineSlots tm)) =>
      tableauStore rows (coreWitness rows) (machineSlots tm) slot.val)

theorem coreAssignment_encodes {tm : Turing.FinTM2} (v : Vocabulary tm) (H : ℕ) {time : ℕ}
    (rows : Fin (time + 1) → tm.Cfg) (n : ℕ) :
    EncodesConfig v (coreVars v H time n) (coreAssignment v H rows)
      (coreConfigurations rows n) := by
  exact configAssignment_encodes v H (vocabularyWidth v) (registers_le_vocabularyWidth v)
    (labels_le_vocabularyWidth v) (symbols_le_vocabularyWidth v)
    (fun slot : Fin (tableauSlotCount time (machineSlots tm)) =>
      tableauStore rows (coreWitness rows) (machineSlots tm) slot.val) (coreSlot tm time n)

/-- One additional fixed-program push allowance covers every primitive
scratch state, including unselected syntactic branch witnesses. -/
theorem coreStored_bounded {tm : Turing.FinTM2} {time : ℕ}
    (rows : Fin (time + 1) → tm.Cfg) (H : ℕ)
    (height : ∀ row k, ((rows row).stk k).length + machinePushes tm ≤ H)
    (n : ℕ) (k : tm.K) :
    ((tableauStore rows (coreWitness rows) (machineSlots tm) n).stk k).length ≤ H := by
  apply tableauStore_property rows (coreWitness rows) (machineSlots tm)
    (fun c : tm.Cfg => (c.stk k).length ≤ H)
  · intro row
    exact (Nat.le_add_right _ _).trans (height row k)
  · intro t c hc
    exact transitionWitness_bounded tm (rows t.castSucc) H (height t.castSucc) c hc k

/-- All validity gates and all transition gates hold under the one explicit
assignment constructed from a real fixed-horizon padded computation. -/
theorem coreAssignment_satisfies {tm : Turing.FinTM2} (v : Vocabulary tm) (H : ℕ) {time : ℕ}
    (rows : Fin (time + 1) → tm.Cfg)
    (next : ∀ t : Fin time, rows t.succ = paddedStep tm (rows t.castSucc))
    (height : ∀ row k, ((rows row).stk k).length + machinePushes tm ≤ H) :
    (coreFormula v H time).eval (coreAssignment v H rows) = true := by
  simp only [coreFormula, Formula.eval, Bool.and_eq_true]
  constructor
  · exact configAssignment_valid v H (vocabularyWidth v) (registers_le_vocabularyWidth v)
      (labels_le_vocabularyWidth v) (symbols_le_vocabularyWidth v)
      (fun slot : Fin (tableauSlotCount time (machineSlots tm)) =>
        tableauStore rows (coreWitness rows) (machineSlots tm) slot.val)
      (fun slot k => coreStored_bounded rows H height slot.val k)
  · rw [eval_allFin]
    intro t
    apply transitionFormula_complete v (coreVars v H time) (coreAssignment v H rows)
      (coreConfigurations rows) (coreAssignment_encodes v H rows)
      (fun n k => coreStored_bounded rows H height
        (n % tableauSlotCount time (machineSlots tm)) k)
      t.val (t.val + 1) (tableauScratchBase (machineSlots tm) t)
      (coreConfigurations_stores rows t)
    have hsource := coreConfigurations_row rows t.castSucc
    have htarget := coreConfigurations_row rows t.succ
    change coreConfigurations rows t.val = rows t.castSucc at hsource
    change coreConfigurations rows (t.val + 1) = rows t.succ at htarget
    rw [hsource, htarget]
    exact next t

/-- Actual bounded rows are simultaneously represented by a satisfying
assignment to the complete finite computation formula. No representation or
assignment witness is assumed by this theorem. -/
theorem coreFormula_complete {tm : Turing.FinTM2}
    (v : Vocabulary tm) (H time : ℕ) (rows : Fin (time + 1) → tm.Cfg)
    (next : ∀ t : Fin time, rows t.succ = paddedStep tm (rows t.castSucc))
    (height : ∀ row k, ((rows row).stk k).length + machinePushes tm ≤ H) :
    ∃ a : ℕ → Bool, (coreFormula v H time).eval a = true ∧
      ∀ i : Fin (time + 1), EncodesConfig v (coreVars v H time i.val) a (rows i) := by
  refine ⟨coreAssignment v H rows, coreAssignment_satisfies v H rows next height, ?_⟩
  intro i
  simpa only [coreConfigurations_row] using coreAssignment_encodes v H rows i.val

end
end Complexity.Reduction

#print axioms Complexity.Reduction.coreConfigurations_stores
#print axioms Complexity.Reduction.coreAssignment_encodes
#print axioms Complexity.Reduction.coreAssignment_satisfies
#print axioms Complexity.Reduction.coreFormula_complete
