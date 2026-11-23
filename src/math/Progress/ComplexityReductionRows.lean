import ComplexityReductionPacked
import ComplexityReductionStackGates
import ComplexityReductionFiniteGates

/-! A concrete SAT formula recognizes precisely the rows representing bounded
actual TM2 list stacks. Soundness decodes arbitrary satisfying assignments;
it does not presume that the assignment already represents a list. -/
namespace Complexity.Reduction

variable {α : Type*} [DecidableEq α] {M H : ℕ}

/-- Adjacent empty-cell implications enforce the packed shape with H gates. -/
def rowShapeGate (e : Option α ≃ Fin M) (indices : Fin H → Fin M → ℕ) : Formula :=
  allFin (fun i => if hi : i.val + 1 < H then
    implies (isSymbol e (indices i) none) (isSymbol e (indices ⟨i.val + 1, hi⟩) none)
    else top)

/-- Exactly one alphabet symbol per cell and no occupied cells after an empty cell. -/
def rowValidityGate (e : Option α ≃ Fin M) (indices : Fin H → Fin M → ℕ) : Formula :=
  .conj (allFin (fun i => oneHot (List.ofFn (indices i)))) (rowShapeGate e indices)

/-- One-hot symbol bits uniquely determine the finite cell values. -/
theorem oneHotCells_iff_exists_values (e : Option α ≃ Fin M)
    (indices : Fin H → Fin M → ℕ) (a : ℕ → Bool) :
    (∀ i, ∃! s : Fin M, a (indices i s) = true) ↔
      ∃ f : Fin H → Option α, ∀ i s, a (indices i s) = decide (f i = e.symm s) := by
  classical
  constructor
  · intro h
    choose pick hpick huniq using h
    refine ⟨fun i => e.symm (pick i), ?_⟩
    intro i s
    apply Bool.eq_iff_iff.mpr
    change (a (indices i s) = true ↔ decide (e.symm (pick i) = e.symm s) = true)
    rw [decide_eq_true_eq]
    constructor
    · intro hs
      rw [huniq i s hs]
    · intro hs
      have he : pick i = s := e.symm.injective hs
      simpa [he] using hpick i
  · rintro ⟨f, hf⟩ i
    refine ⟨e (f i), ?_, ?_⟩
    · simp [hf]
    · intro s hs
      have he : f i = e.symm s := by simpa [hf] using hs
      exact (e.symm.injective (by simpa using he)).symm

theorem eval_rowShapeGate (e : Option α ≃ Fin M)
    (indices : Fin H → Fin M → ℕ) (a : ℕ → Bool) (f : Fin H → Option α)
    (hf : ∀ i s, a (indices i s) = decide (f i = e.symm s)) :
    (rowShapeGate e indices).eval a = true ↔ PackedCells f := by
  rw [← adjacentPackedCells_iff]
  simp only [rowShapeGate, eval_allFin]
  constructor
  · intro h i hi
    simpa [hi, eval_implies, isSymbol, Formula.eval, hf] using h i
  · intro h i
    by_cases hi : i.val + 1 < H
    · simpa [hi, eval_implies, isSymbol, Formula.eval, hf] using h i hi
    · simp [hi]

/-- A satisfying assignment to a valid row encodes an actual bounded list,
and every encoding of such a list satisfies the formula. -/
theorem eval_rowValidityGate (e : Option α ≃ Fin M)
    (indices : Fin H → Fin M → ℕ) (a : ℕ → Bool) :
    (rowValidityGate e indices).eval a = true ↔
      ∃ xs : List α, xs.length ≤ H ∧ EncodesCells e indices a xs := by
  simp only [rowValidityGate, Formula.eval, Bool.and_eq_true, eval_allFin,
    eval_oneHot_ofFn]
  constructor
  · rintro ⟨hone, hshape⟩
    obtain ⟨f, hf⟩ := (oneHotCells_iff_exists_values e indices a).mp hone
    have hp := (eval_rowShapeGate e indices a f hf).mp hshape
    refine ⟨decodeCells f, decodeCells_length f, ?_⟩
    intro i s
    rw [hf i s, cell_decodeCells f hp i]
  · rintro ⟨xs, hx, henc⟩
    refine ⟨?_, ?_⟩
    · exact (oneHotCells_iff_exists_values e indices a).mpr
        ⟨fun i => cell xs i.val, henc⟩
    · exact (eval_rowShapeGate e indices a _ henc).mpr (packedCells_list H xs)

/-- The literal prefix encoding includes unary variable indices in its bound. -/
theorem rowShapeGate_encoded_bound (e : Option α ≃ Fin M)
    (indices : Fin H → Fin M → ℕ) (V : ℕ) (hv : ∀ i s, indices i s ≤ V) :
    (rowShapeGate e indices).encode.length ≤ H * (2 * V + 12) + 10 := by
  apply allFin_encoded_bound _ (2 * V + 10)
  intro i
  split
  next hi =>
    rw [implies_encoded_length]
    have h₁ := isSymbol_encoded_bound e (indices i) none V (hv i)
    have h₂ := isSymbol_encoded_bound e (indices ⟨i.val + 1, hi⟩) none V (hv _)
    omega
  next hi => simp

theorem rowValidityGate_encoded_bound (e : Option α ≃ Fin M)
    (indices : Fin H → Fin M → ℕ) (V : ℕ) (hv : ∀ i s, indices i s ≤ V) :
    (rowValidityGate e indices).encode.length ≤
      H * ((M + 1)^2 * (V + 15) + 2 * V + 14) + 22 := by
  have hone : (allFin (fun i => oneHot (List.ofFn (indices i)))).encode.length ≤
      H * ((M + 1)^2 * (V + 15) + 2) + 10 := by
    apply allFin_encoded_bound
    intro i
    simpa using oneHot_encoded_bound (List.ofFn (indices i)) V (by simpa using hv i)
  have hshape := rowShapeGate_encoded_bound e indices V hv
  simp only [rowValidityGate, Formula.encode, List.length_append,
    List.length_cons, List.length_nil]
  nlinarith

end Complexity.Reduction

#print axioms Complexity.Reduction.eval_rowValidityGate
#print axioms Complexity.Reduction.rowValidityGate_encoded_bound
