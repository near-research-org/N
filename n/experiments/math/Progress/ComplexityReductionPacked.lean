import ComplexityReductionCells

/-! A finite stack row is a genuine bounded list exactly when its empty cells
form a suffix. The decoder below is executable and does not assume a tableau
compiler or enumerate whole configurations. -/
namespace Complexity.Reduction

variable {α : Type*}

/-- Once a row contains an empty cell, every later cell must be empty. -/
def PackedCells {H : ℕ} (f : Fin H → Option α) : Prop :=
  ∀ i j, i.val ≤ j.val → f i = none → f j = none

/-- A local row-shape condition: an empty cell forces its immediate successor
empty. There are at most H such checks, with no comparison of whole rows. -/
def AdjacentPackedCells {H : ℕ} (f : Fin H → Option α) : Prop :=
  ∀ (i : Fin H) (hi : i.val + 1 < H), f i = none → f ⟨i.val + 1, hi⟩ = none

/-- The linear collection of adjacent checks is exactly the packed condition. -/
theorem adjacentPackedCells_iff {H : ℕ} (f : Fin H → Option α) :
    AdjacentPackedCells f ↔ PackedCells f := by
  constructor
  · intro hadj i j hij hi
    have hprop : ∀ k, i.val ≤ k → ∀ hk : k < H, f ⟨k, hk⟩ = none := by
      intro k hik
      induction hik with
      | refl => intro hk; simpa using hi
      | @step k hik ih =>
        intro hk
        exact hadj ⟨k, by omega⟩ hk (ih (by omega))
    exact hprop j.val hij j.isLt
  · intro hf i hi hempty
    exact hf i ⟨i.val + 1, hi⟩ (Nat.le_succ i.val) hempty

/-- Decode the occupied prefix of a finite row into an actual list stack. -/
def decodeCells : {H : ℕ} → (Fin H → Option α) → List α
  | 0, _ => []
  | H + 1, f =>
      match f 0 with
      | none => []
      | some a => a :: decodeCells (fun i : Fin H => f i.succ)

/-- Every decoded row fits inside its declared capacity. -/
theorem decodeCells_length {H : ℕ} (f : Fin H → Option α) :
    (decodeCells f).length ≤ H := by
  induction H with
  | zero => simp [decodeCells]
  | succ H ih =>
    cases h : f 0 with
    | none => simp [decodeCells, h]
    | some a =>
      simp only [decodeCells, h, List.length_cons]
      exact Nat.succ_le_succ (ih (fun i : Fin H => f i.succ))

/-- The suffix of a packed row is packed. -/
theorem packedCells_tail {H : ℕ} {f : Fin (H + 1) → Option α}
    (hf : PackedCells f) : PackedCells (fun i : Fin H => f i.succ) := by
  intro i j hij hi
  exact hf i.succ j.succ (by simpa using Nat.succ_le_succ hij) hi

/-- Decoding a packed row preserves every cell, including empty cells. -/
theorem cell_decodeCells {H : ℕ} (f : Fin H → Option α) (hf : PackedCells f)
    (i : Fin H) : cell (decodeCells f) i.val = f i := by
  induction H with
  | zero => exact Fin.elim0 i
  | succ H ih =>
    have ht := packedCells_tail hf
    refine Fin.cases ?_ (fun j => ?_) i
    · cases h : f 0 <;> simp [decodeCells, h, cell]
    · cases h : f 0 with
      | none =>
        have hj : f j.succ = none := hf 0 j.succ (Nat.zero_le _) h
        simp [decodeCells, h, cell, hj]
      | some a =>
        simpa only [decodeCells, h, cell, List.getElem?_cons_succ, Fin.val_succ] using
          ih (fun k : Fin H => f k.succ) ht j

/-- The cells of every actual list satisfy the packed shape condition. -/
theorem packedCells_list (H : ℕ) (xs : List α) :
    PackedCells (fun i : Fin H => cell xs i.val) := by
  intro i j hij hi
  exact List.getElem?_eq_none_iff.mpr
    ((List.getElem?_eq_none_iff.mp hi).trans hij)

/-- Encoding and decoding an actual bounded stack gives the original stack. -/
theorem decodeCells_list {H : ℕ} (xs : List α) (hx : xs.length ≤ H) :
    decodeCells (fun i : Fin H => cell xs i.val) = xs := by
  apply bounded_cells_eq (decodeCells_length _) hx
  intro i hi
  exact cell_decodeCells _ (packedCells_list H xs) ⟨i, hi⟩

/-- Packed rows, and only those rows, encode bounded actual list stacks. -/
theorem packedCells_iff_exists_list {H : ℕ} (f : Fin H → Option α) :
    PackedCells f ↔ ∃ xs : List α, xs.length ≤ H ∧ ∀ i : Fin H, cell xs i.val = f i := by
  constructor
  · intro hf
    exact ⟨decodeCells f, decodeCells_length f, cell_decodeCells f hf⟩
  · rintro ⟨xs, _, hx⟩ i j hij hi
    have hi' : cell xs i.val = none := (hx i).trans hi
    exact (hx j).symm.trans (packedCells_list H xs i j hij hi')

/-- No two bounded actual lists can represent the same finite cell row. -/
theorem packedCells_unique_list {H : ℕ} {f : Fin H → Option α}
    {xs ys : List α} (hx : xs.length ≤ H) (hy : ys.length ≤ H)
    (hxs : ∀ i : Fin H, cell xs i.val = f i)
    (hys : ∀ i : Fin H, cell ys i.val = f i) : xs = ys := by
  apply bounded_cells_eq hx hy
  intro i hi
  exact (hxs ⟨i, hi⟩).trans (hys ⟨i, hi⟩).symm

end Complexity.Reduction

#print axioms Complexity.Reduction.decodeCells_length
#print axioms Complexity.Reduction.cell_decodeCells
#print axioms Complexity.Reduction.decodeCells_list
#print axioms Complexity.Reduction.packedCells_iff_exists_list
#print axioms Complexity.Reduction.packedCells_unique_list

#print axioms Complexity.Reduction.adjacentPackedCells_iff
