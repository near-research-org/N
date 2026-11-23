import ComplexityReductionStackGates

/-! Explicit dense variable numbering, with an actual satisfying assignment
for every row of symbols. This prevents a cell representation lemma from
silently assuming that independently specified cells share a variable. -/
namespace Complexity.Reduction

variable {α : Type*} [DecidableEq α] {M : ℕ}

def cellIndex (i : ℕ) (s : Fin M) : ℕ := i * M + s.val

theorem cellIndex_lt {H : ℕ} (i : Fin H) (s : Fin M) :
    cellIndex i.val s < H * M := by
  have hi := i.isLt
  have hs := s.isLt
  have hh : (i.val + 1) * M ≤ H * M := Nat.mul_le_mul_right M (by omega)
  unfold cellIndex
  nlinarith

theorem cellIndex_div (i : ℕ) (s : Fin M) : cellIndex i s / M = i := by
  have hm : 0 < M := (Nat.zero_le s.val).trans_lt s.isLt
  simpa [cellIndex, Nat.mul_comm, Nat.div_eq_of_lt s.isLt] using Nat.mul_add_div hm i s.val

theorem cellIndex_mod (i : ℕ) (s : Fin M) : cellIndex i s % M = s.val := by
  simp [cellIndex, Nat.add_mod, Nat.mod_eq_of_lt s.isLt]

theorem cellIndex_injective {i j : ℕ} {s t : Fin M}
    (h : cellIndex i s = cellIndex j t) : i = j ∧ s = t := by
  constructor
  · simpa only [cellIndex_div] using congrArg (fun n => n / M) h
  · apply Fin.ext
    simpa only [cellIndex_mod] using congrArg (fun n => n % M) h

/-- This assignment reads an explicit row number and symbol number, so it
exists for all arrays without any choice of independent propositional bits. -/
def cellsAssignment (e : Option α ≃ Fin M) (f : ℕ → Option α) (v : ℕ) : Bool :=
  decide ((e (f (v / M))).val = v % M)

theorem cellsAssignment_at (e : Option α ≃ Fin M) (f : ℕ → Option α)
    (i : ℕ) (s : Fin M) :
    cellsAssignment e f (cellIndex i s) = decide (f i = e.symm s) := by
  simp only [cellsAssignment, cellIndex_div, cellIndex_mod]
  congr 1
  exact propext (Iff.trans Fin.ext_iff.symm (e.apply_eq_iff_eq_symm_apply))

/-- A bounded segment of the global assignment represents any chosen stack. -/
theorem cellsAssignment_encodes {H : ℕ} (e : Option α ≃ Fin M) (xs : List α) :
    EncodesCells e (fun i : Fin H => cellIndex i.val)
      (cellsAssignment e (fun i => cell xs i)) xs := by
  intro i s
  exact cellsAssignment_at e _ i.val s

/-- Consecutive rows occupy disjoint blocks of H*M variables. -/
def rowCellIndex (H row : ℕ) (i : Fin H) (s : Fin M) : ℕ :=
  cellIndex (row * H + i.val) s

theorem rowCellIndex_lt (H row : ℕ) (i : Fin H) (s : Fin M) :
    rowCellIndex H row i s < (row + 1) * H * M := by
  exact cellIndex_lt (⟨row * H + i.val, by have hi := i.isLt; nlinarith⟩ : Fin ((row+1)*H)) s

end Complexity.Reduction

#print axioms Complexity.Reduction.cellIndex_injective
#print axioms Complexity.Reduction.cellsAssignment_at
#print axioms Complexity.Reduction.cellsAssignment_encodes
#print axioms Complexity.Reduction.rowCellIndex_lt
