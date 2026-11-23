import ComplexityReductionConfigurations
import ComplexityReductionPacking
import ComplexityReductionPrimitiveBounds

/-! Explicit Boolean assignments for finite families of genuine TM2 states.
Each register, label and stack cell occupies its own mixed-radix field. The
alphabet width is fixed by the verifier, not by the input or its run. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
noncomputable section

/-- A single fixed width accommodates every finite field alphabet of the
verifier. This constant does not grow with the input or tableau. -/
def vocabularyWidth {tm : Turing.FinTM2} (v : Vocabulary tm) : ℕ :=
  max v.registers (max v.labels
    (Finset.univ.sup (fun j : Fin v.tapes => v.symbols (v.tape.symm j))))

theorem registers_le_vocabularyWidth {tm : Turing.FinTM2} (v : Vocabulary tm) :
    v.registers ≤ vocabularyWidth v := le_max_left _ _

theorem labels_le_vocabularyWidth {tm : Turing.FinTM2} (v : Vocabulary tm) :
    v.labels ≤ vocabularyWidth v := (le_max_left _ _).trans (le_max_right _ _)

theorem symbols_le_vocabularyWidth {tm : Turing.FinTM2} (v : Vocabulary tm) (k : tm.K) :
    v.symbols k ≤ vocabularyWidth v := by
  have h := Finset.le_sup (f := fun j : Fin v.tapes => v.symbols (v.tape.symm j))
    (Finset.mem_univ (v.tape k))
  rw [v.tape.symm_apply_apply k] at h
  exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Concrete propositional addresses for all fields of one configuration. -/
def packedConfigVars {tm : Turing.FinTM2} (v : Vocabulary tm) (H M : ℕ)
    (hregister : v.registers ≤ M) (hlabel : v.labels ≤ M)
    (hsymbol : ∀ k, v.symbols k ≤ M) {rows : ℕ} (row : Fin rows) : ConfigVars v H where
  register s := fieldIndex row (stateField v.tapes H) (Fin.castLE hregister s)
  label s := fieldIndex row (labelField v.tapes H) (Fin.castLE hlabel s)
  tape k i s := fieldIndex row (stackField (v.tape k) i) (Fin.castLE (hsymbol k) s)

/-- Fill every allocated finite field from an actual configuration. -/
def configurationFields {tm : Turing.FinTM2} (v : Vocabulary tm) (H M : ℕ)
    (hregister : v.registers ≤ M) (hlabel : v.labels ≤ M)
    (hsymbol : ∀ k, v.symbols k ≤ M) (c : tm.Cfg) :
    Fin (fieldCount v.tapes H) → Fin M :=
  Fin.addCases
    (fun control : Fin 2 => if control.val = 0 then Fin.castLE hlabel (v.label c.l)
      else Fin.castLE hregister (v.register c.var))
    (fun position : Fin (v.tapes * H) =>
      let coordinates := finProdFinEquiv.symm position
      let k := v.tape.symm coordinates.1
      Fin.castLE (hsymbol k) (v.symbol k (cell (c.stk k) coordinates.2.val)))

@[simp] theorem configurationFields_label {tm : Turing.FinTM2} (v : Vocabulary tm)
    (H M : ℕ) (hr : v.registers ≤ M) (hl : v.labels ≤ M)
    (hs : ∀ k, v.symbols k ≤ M) (c : tm.Cfg) :
    configurationFields v H M hr hl hs c (labelField v.tapes H) =
      Fin.castLE hl (v.label c.l) := by
  change configurationFields v H M hr hl hs c (Fin.castAdd (v.tapes * H) (0 : Fin 2)) = _
  simp only [configurationFields, Fin.addCases_left]
  rfl

@[simp] theorem configurationFields_register {tm : Turing.FinTM2} (v : Vocabulary tm)
    (H M : ℕ) (hr : v.registers ≤ M) (hl : v.labels ≤ M)
    (hs : ∀ k, v.symbols k ≤ M) (c : tm.Cfg) :
    configurationFields v H M hr hl hs c (stateField v.tapes H) =
      Fin.castLE hr (v.register c.var) := by
  change configurationFields v H M hr hl hs c (Fin.castAdd (v.tapes * H) (1 : Fin 2)) = _
  simp only [configurationFields, Fin.addCases_left]
  rfl

@[simp] theorem configurationFields_cell {tm : Turing.FinTM2} (v : Vocabulary tm)
    (H M : ℕ) (hr : v.registers ≤ M) (hl : v.labels ≤ M)
    (hs : ∀ k, v.symbols k ≤ M) (c : tm.Cfg) (k : tm.K) (i : Fin H) :
    configurationFields v H M hr hl hs c (stackField (v.tape k) i) =
      Fin.castLE (hs k) (v.symbol k (cell (c.stk k) i.val)) := by
  simp only [configurationFields, stackField, Fin.addCases_right, Equiv.symm_apply_apply]
  have hp : finProdFinEquiv.symm (finProdFinEquiv (v.tape k, i)) = (v.tape k, i) :=
    Equiv.symm_apply_apply _ _
  rw [hp]
  dsimp only [Prod.fst, Prod.snd]
  rw [v.tape.symm_apply_apply k]

/-- A total natural-number Boolean assignment, constructively filled from the
finite configurations. All unallocated variables are false. -/
def configAssignment {tm : Turing.FinTM2} (v : Vocabulary tm) (H M : ℕ)
    (hr : v.registers ≤ M) (hl : v.labels ≤ M)
    (hs : ∀ k, v.symbols k ≤ M) {rows : ℕ} (cfg : Fin rows → tm.Cfg) : ℕ → Bool :=
  packSymbols (fun row => configurationFields v H M hr hl hs (cfg row))

/-- Fresh mixed-radix addresses make every actual configuration representable
simultaneously. This does not assume a previously existing encoding. -/
theorem configAssignment_encodes {tm : Turing.FinTM2} (v : Vocabulary tm)
    (H M : ℕ) (hr : v.registers ≤ M) (hl : v.labels ≤ M)
    (hs : ∀ k, v.symbols k ≤ M) {rows : ℕ} (cfg : Fin rows → tm.Cfg) (row : Fin rows) :
    EncodesConfig v (packedConfigVars v H M hr hl hs row)
      (configAssignment v H M hr hl hs cfg) (cfg row) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simp [configAssignment, packSymbols, packedConfigVars, packAssignment_at,
      Fin.castLE_inj, eq_comm]
  · intro s
    simp [configAssignment, packSymbols, packedConfigVars, packAssignment_at,
      Fin.castLE_inj, eq_comm]
  · intro k i s
    simp only [configAssignment, packSymbols, packedConfigVars, packAssignment_at,
      configurationFields_cell, Fin.castLE_inj]
    congr 1
    exact propext (v.symbol k |>.apply_eq_iff_eq_symm_apply)

/-- Every address of every configuration field lies in the explicitly
allocated polynomial-size rectangle. -/
theorem packedConfigVars_bound {tm : Turing.FinTM2} (v : Vocabulary tm)
    (H M : ℕ) (hr : v.registers ≤ M) (hl : v.labels ≤ M)
    (hs : ∀ k, v.symbols k ≤ M) {rows : ℕ} (row : Fin rows) :
    ConfigVarsBound (packedConfigVars v H M hr hl hs row)
      (rows * (2 + v.tapes * H) * M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact Nat.le_of_lt (fieldIndex_lt row (stateField v.tapes H) (Fin.castLE hr s))
  · intro s
    exact Nat.le_of_lt (fieldIndex_lt row (labelField v.tapes H) (Fin.castLE hl s))
  · intro k i s
    exact Nat.le_of_lt (fieldIndex_lt row (stackField (v.tape k) i) (Fin.castLE (hs k) s))

/-- The concrete assignment satisfies every full configuration validity gate
when its actual stack lists fit the allocated height. -/
theorem configAssignment_valid {tm : Turing.FinTM2} (v : Vocabulary tm)
    (H M : ℕ) (hr : v.registers ≤ M) (hl : v.labels ≤ M)
    (hs : ∀ k, v.symbols k ≤ M) {rows : ℕ} (cfg : Fin rows → tm.Cfg)
    (bounded : ∀ row k, ((cfg row).stk k).length ≤ H) :
    (allFin (fun row : Fin rows => configValidity v (packedConfigVars v H M hr hl hs row))).eval
      (configAssignment v H M hr hl hs cfg) = true := by
  rw [eval_allFin]
  intro row
  exact (eval_configValidity v _ _).mpr
    ⟨cfg row, configAssignment_encodes v H M hr hl hs cfg row, bounded row⟩

end
end Complexity.Reduction

#print axioms Complexity.Reduction.configAssignment_encodes
#print axioms Complexity.Reduction.packedConfigVars_bound
#print axioms Complexity.Reduction.configAssignment_valid

#print axioms Complexity.Reduction.symbols_le_vocabularyWidth
