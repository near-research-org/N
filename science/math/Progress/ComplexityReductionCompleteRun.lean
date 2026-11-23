import ComplexityReductionComplete
import ComplexityReductionCompleteAssignments

/-! Every actual bounded macrostatement execution supplies one concrete SAT
assignment for its input, output and all scratch configurations. Fresh packed
addresses supply the representation, rather than an encoding hypothesis. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
open Turing.TM2
noncomputable section

/-- Two endpoint slots followed by precisely the recursive scratch slots. -/
def statementRunRows {tm : Turing.FinTM2} (q : Stmt tm.Γ tm.Λ tm.σ) : ℕ :=
  2 + statementSlots q

theorem statementRunRows_pos {tm : Turing.FinTM2} (q : Stmt tm.Γ tm.Λ tm.σ) :
    0 < statementRunRows q := by simp [statementRunRows]

/-- A total slot map. Modulo only repeats allocated rows outside the actual
scratch interval; every endpoint and scratch address retains its own row. -/
def statementRunRow {tm : Turing.FinTM2} (q : Stmt tm.Γ tm.Λ tm.σ) (i : ℕ) :
    Fin (statementRunRows q) := ⟨i % statementRunRows q, Nat.mod_lt _ (statementRunRows_pos q)⟩

/-- Fresh propositional field addresses for the compiler's total slot map. -/
def statementRunVars {tm : Turing.FinTM2} (v : Vocabulary tm) (H : ℕ)
    (q : Stmt tm.Γ tm.Λ tm.σ) (i : ℕ) : ConfigVars v H :=
  packedConfigVars v H (vocabularyWidth v) (registers_le_vocabularyWidth v)
    (labels_le_vocabularyWidth v) (symbols_le_vocabularyWidth v) (statementRunRow q i)

/-- Concrete endpoints and computed scratch values, using the same slot map. -/
def statementRunConfigurations {tm : Turing.FinTM2} (q : Stmt tm.Γ tm.Λ tm.σ)
    (start finish : tm.Cfg) (i : ℕ) : tm.Cfg :=
  storedConfigurations start finish (statementWitness q start) (i % statementRunRows q)

@[simp] theorem statementRunConfigurations_start {tm : Turing.FinTM2}
    (q : Stmt tm.Γ tm.Λ tm.σ) (start finish : tm.Cfg) :
    statementRunConfigurations q start finish 0 = start := by
  simp [statementRunConfigurations]

@[simp] theorem statementRunConfigurations_finish {tm : Turing.FinTM2}
    (q : Stmt tm.Γ tm.Λ tm.σ) (start finish : tm.Cfg) :
    statementRunConfigurations q start finish 1 = finish := by
  have h : 1 < statementRunRows q := by simp [statementRunRows]; omega
  simp [statementRunConfigurations, Nat.mod_eq_of_lt h]

/-- The modulo extension never changes any allocated scratch entry. -/
theorem statementRunConfigurations_stores {tm : Turing.FinTM2}
    (q : Stmt tm.Γ tm.Λ tm.σ) (start finish : tm.Cfg) :
    Stores (statementRunConfigurations q start finish) 2 (statementWitness q start) := by
  intro i hi
  have h : 2 + i < statementRunRows q := by
    rw [statementWitness_length] at hi
    simp only [statementRunRows]
    omega
  simp only [statementRunConfigurations, Nat.mod_eq_of_lt h]
  exact storedConfigurations_stores start finish (statementWitness q start) i hi

/-- The finite assignment is explicitly obtained by packing the actual list
of configurations and their register, label and stack-cell values. -/
def statementRunAssignment {tm : Turing.FinTM2} (v : Vocabulary tm) (H : ℕ)
    (q : Stmt tm.Γ tm.Λ tm.σ) (start finish : tm.Cfg) : ℕ → Bool :=
  configAssignment v H (vocabularyWidth v) (registers_le_vocabularyWidth v)
    (labels_le_vocabularyWidth v) (symbols_le_vocabularyWidth v)
    (fun row : Fin (statementRunRows q) =>
      storedConfigurations start finish (statementWitness q start) row.val)

theorem statementRunAssignment_encodes {tm : Turing.FinTM2} (v : Vocabulary tm) (H : ℕ)
    (q : Stmt tm.Γ tm.Λ tm.σ) (start finish : tm.Cfg) (i : ℕ) :
    EncodesConfig v (statementRunVars v H q i) (statementRunAssignment v H q start finish)
      (statementRunConfigurations q start finish i) := by
  exact configAssignment_encodes v H (vocabularyWidth v) (registers_le_vocabularyWidth v)
    (labels_le_vocabularyWidth v) (symbols_le_vocabularyWidth v)
    (fun row : Fin (statementRunRows q) =>
      storedConfigurations start finish (statementWitness q start) row.val) (statementRunRow q i)

/-- Bounds for the actual endpoints and every allocated scratch configuration. -/
theorem statementRun_stored_bounded {tm : Turing.FinTM2}
    (q : Stmt tm.Γ tm.Λ tm.σ) (start finish : tm.Cfg) (H : ℕ)
    (result : finish = stepAux q start.var start.stk)
    (height : ∀ k, (start.stk k).length + pushes q ≤ H) (i : ℕ) (k : tm.K) :
    ((storedConfigurations start finish (statementWitness q start) i).stk k).length ≤ H := by
  apply storedConfigurations_property start finish (statementWitness q start)
    (fun c : tm.Cfg => (c.stk k).length ≤ H)
  · exact (Nat.le_add_right _ _).trans (height k)
  · rw [result]
    exact (stepAux_stack_length q start.var start.stk k).trans (height k)
  · intro c hc
    exact statementWitness_bounded q start H height c hc k

/-- One finite Formula validates every represented row and enforces the
complete actual macrostatement between endpoint slots zero and one. -/
def statementRunFormula {tm : Turing.FinTM2} (v : Vocabulary tm) (H : ℕ)
    (q : Stmt tm.Γ tm.Λ tm.σ) : Formula :=
  .conj (allFin (fun row : Fin (statementRunRows q) =>
      configValidity v (packedConfigVars v H (vocabularyWidth v)
        (registers_le_vocabularyWidth v) (labels_le_vocabularyWidth v)
        (symbols_le_vocabularyWidth v) row)))
    (statementFormula v (statementRunVars v H q) q 0 1 2)

/-- Every actual execution with adequate cell allocation satisfies the
whole finite formula under the explicitly constructed Boolean assignment. -/
theorem statementRunAssignment_satisfies {tm : Turing.FinTM2}
    (v : Vocabulary tm) (H : ℕ) (q : Stmt tm.Γ tm.Λ tm.σ) (start finish : tm.Cfg)
    (result : finish = stepAux q start.var start.stk)
    (height : ∀ k, (start.stk k).length + pushes q ≤ H) :
    (statementRunFormula v H q).eval (statementRunAssignment v H q start finish) = true := by
  simp only [statementRunFormula, Formula.eval, Bool.and_eq_true]
  constructor
  · exact configAssignment_valid v H (vocabularyWidth v) (registers_le_vocabularyWidth v)
      (labels_le_vocabularyWidth v) (symbols_le_vocabularyWidth v)
      (fun row : Fin (statementRunRows q) =>
        storedConfigurations start finish (statementWitness q start) row.val)
      (fun row k => statementRun_stored_bounded q start finish H result height row.val k)
  · apply statementFormula_complete v (statementRunVars v H q)
      (statementRunAssignment v H q start finish) (statementRunConfigurations q start finish)
      (statementRunAssignment_encodes v H q start finish)
      (fun i k => statementRun_stored_bounded q start finish H result height
        (i % statementRunRows q) k) q 0 1 2
    · simpa only [statementRunConfigurations_start] using
        statementRunConfigurations_stores q start finish
    · simpa only [statementRunConfigurations_start, statementRunConfigurations_finish] using result

/-- The same satisfying assignment represents the requested actual input and
output, ready to conjoin exact endpoint constraints. -/
theorem statementRun_exists_assignment {tm : Turing.FinTM2}
    (v : Vocabulary tm) (H : ℕ) (q : Stmt tm.Γ tm.Λ tm.σ) (start finish : tm.Cfg)
    (result : finish = stepAux q start.var start.stk)
    (height : ∀ k, (start.stk k).length + pushes q ≤ H) :
    ∃ a : ℕ → Bool, (statementRunFormula v H q).eval a = true ∧
      EncodesConfig v (statementRunVars v H q 0) a start ∧
      EncodesConfig v (statementRunVars v H q 1) a finish := by
  refine ⟨statementRunAssignment v H q start finish,
    statementRunAssignment_satisfies v H q start finish result height, ?_, ?_⟩
  · simpa only [statementRunConfigurations_start] using
      statementRunAssignment_encodes v H q start finish 0
  · simpa only [statementRunConfigurations_finish] using
      statementRunAssignment_encodes v H q start finish 1

theorem statementRunFormula_satisfiable {tm : Turing.FinTM2}
    (v : Vocabulary tm) (H : ℕ) (q : Stmt tm.Γ tm.Λ tm.σ) (start : tm.Cfg)
    (height : ∀ k, (start.stk k).length + pushes q ≤ H) :
    (statementRunFormula v H q).Satisfiable := by
  obtain ⟨a, ha, _⟩ := statementRun_exists_assignment v H q start
    (stepAux q start.var start.stk) rfl height
  exact ⟨a, ha⟩

end
end Complexity.Reduction

#print axioms Complexity.Reduction.statementRunConfigurations_stores
#print axioms Complexity.Reduction.statementRunAssignment_encodes
#print axioms Complexity.Reduction.statementRunAssignment_satisfies
#print axioms Complexity.Reduction.statementRun_exists_assignment
#print axioms Complexity.Reduction.statementRunFormula_satisfiable
