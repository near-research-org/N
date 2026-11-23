import SAT

/-! Finite local cell constraints for the actual TM2 list stacks. The final
cell guard on push is essential: otherwise a bounded array silently discards
an overflowing bottom symbol and is not equivalent to the machine operation. -/
namespace Complexity.Reduction

variable {α : Type*}

def cell (xs : List α) (i : ℕ) : Option α := xs[i]?

/-- Equality within the bounded window determines the entire bounded list. -/
theorem bounded_cells_eq {H : ℕ} {xs ys : List α}
    (hx : xs.length ≤ H) (hy : ys.length ≤ H)
    (h : ∀ i, i < H → cell xs i = cell ys i) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < H
  · exact h i hi
  · have hx' : xs.length ≤ i := by omega
    have hy' : ys.length ≤ i := by omega
    simp [List.getElem?_eq_none_iff.mpr hx', List.getElem?_eq_none_iff.mpr hy']

def CopyCells (H : ℕ) (xs ys : List α) : Prop :=
  ∀ i, i < H → cell ys i = cell xs i

theorem copyCells_iff {H : ℕ} {xs ys : List α}
    (hx : xs.length ≤ H) (hy : ys.length ≤ H) : CopyCells H xs ys ↔ ys = xs := by
  constructor
  · exact bounded_cells_eq hy hx
  · rintro rfl; intro i hi; rfl

/-- Push is a one-cell shift with a prescribed new head and a capacity guard. -/
def PushCells (H : ℕ) (a : α) (xs ys : List α) : Prop :=
  0 < H ∧ cell ys 0 = some a ∧
    (∀ i, i + 1 < H → cell ys (i + 1) = cell xs i) ∧ cell xs (H - 1) = none

theorem pushCells_iff {H : ℕ} {a : α} {xs ys : List α}
    (hx : xs.length ≤ H) (hy : ys.length ≤ H) : PushCells H a xs ys ↔ ys = a :: xs := by
  constructor
  · rintro ⟨hH, hhead, hshift, hlast⟩
    have hcapacity : xs.length ≤ H - 1 := List.getElem?_eq_none_iff.mp hlast
    have hcons : (a :: xs).length ≤ H := by simp only [List.length_cons]; omega
    apply bounded_cells_eq hy hcons
    intro i hi
    cases i with
    | zero => exact hhead
    | succ i => simpa only [cell, List.getElem?_cons_succ] using hshift i hi
  · rintro rfl
    have hH : 0 < H := by simp only [List.length_cons] at hy; omega
    refine ⟨hH, rfl, ?_, ?_⟩
    · intro i hi; simp [cell]
    · apply List.getElem?_eq_none_iff.mpr
      simp only [List.length_cons] at hy
      omega

/-- Pop shifts cells left, using the boundary value none outside the window. -/
def PopCells (H : ℕ) (xs ys : List α) : Prop :=
  ∀ i, i < H → cell ys i = if i + 1 < H then cell xs (i + 1) else none

theorem boundary_cell {H : ℕ} {xs : List α} (hx : xs.length ≤ H)
    (i : ℕ) (hi : H ≤ i) : cell xs i = none :=
  List.getElem?_eq_none_iff.mpr (hx.trans hi)

theorem popCells_iff {H : ℕ} {xs ys : List α}
    (hx : xs.length ≤ H) (hy : ys.length ≤ H) : PopCells H xs ys ↔ ys = xs.tail := by
  have htail : xs.tail.length ≤ H := by simp only [List.length_tail]; omega
  constructor
  · intro h
    apply bounded_cells_eq hy htail
    intro i hi
    have hh := h i hi
    simp only [cell, List.getElem?_tail]
    by_cases hb : i + 1 < H
    · simpa [hb, cell] using hh
    · have hn : cell xs (i + 1) = none := boundary_cell hx (i + 1) (by omega)
      have hh' : cell ys i = none := by simpa only [if_neg hb] using hh
      exact hh'.trans hn.symm
  · rintro rfl
    intro i hi
    simp only [cell, List.getElem?_tail]
    by_cases hb : i + 1 < H
    · simp [hb, cell]
    · have hn := boundary_cell hx (i + 1) (by omega)
      simpa [hb, cell] using hn

/-- The local stack representation is exact even at zero capacity: only the
empty list fits, and a push cannot be silently accepted. -/
theorem zero_capacity_no_push (a : α) (xs ys : List α) : ¬ PushCells 0 a xs ys := by
  simp [PushCells]

end Complexity.Reduction

#print axioms Complexity.Reduction.bounded_cells_eq
#print axioms Complexity.Reduction.copyCells_iff
#print axioms Complexity.Reduction.pushCells_iff
#print axioms Complexity.Reduction.popCells_iff
#print axioms Complexity.Reduction.zero_capacity_no_push
