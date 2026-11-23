import ComplexityReductionFormulaInputEndpoint
import ComplexityReductionNP

/-! Local input-cell formulas reserve a fixed tagged input prefix and a bounded
suffix of arbitrary certificate bits. The formula does not list certificates. -/
set_option backward.isDefEq.respectTransparency false
namespace Complexity.Reduction
noncomputable section

/-- One cell of the initial input stack. Only the certificate cells have a
choice, and that choice is a finite symbol choice at each position. -/
def inputCellFormula {α : Type} {M : ℕ} (e : Option α ≃ Fin M)
    (left right : Bool → α) (x : Word) (B : ℕ) (p : Fin M → ℕ) (i : ℕ) : Formula := by
  classical
  exact if hi : i < x.length then isSymbol e p (some (left x[i]))
  else if i < x.length + B then
    .disj (isSymbol e p none)
      (.disj (isSymbol e p (some (right false))) (isSymbol e p (some (right true))))
  else isSymbol e p none

def inputStackFormula {α : Type} {M H : ℕ} (e : Option α ≃ Fin M)
    (left right : Bool → α) (x : Word) (B : ℕ) (p : Fin H → Fin M → ℕ) : Formula :=
  allFin (fun i => inputCellFormula e left right x B (p i) i.val)

theorem eval_inputCellFormula {α : Type} [DecidableEq α] {M : ℕ}
    (e : Option α ≃ Fin M) (left right : Bool → α) (x : Word) (B : ℕ)
    (p : Fin M → ℕ) (i : ℕ) (a : ℕ → Bool) (symbol : Option α)
    (hp : ∀ s, a (p s) = decide (symbol = e.symm s)) :
    (inputCellFormula e left right x B p i).eval a = true ↔
      if hi : i < x.length then symbol = some (left x[i])
      else if i < x.length + B then symbol = none ∨ ∃ b : Bool, symbol = some (right b)
      else symbol = none := by
  unfold inputCellFormula
  split
  · exact eval_isSymbol e a p symbol _ hp
  · split
    · simp only [Formula.eval, Bool.or_eq_true, eval_isSymbol e a p symbol _ hp]
      constructor
      · rintro (hn | hf | ht)
        · exact Or.inl hn
        · exact Or.inr ⟨false, hf⟩
        · exact Or.inr ⟨true, ht⟩
      · rintro (hn | ⟨b, hb⟩)
        · exact Or.inl hn
        · cases b
          · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr hb)
    · exact eval_isSymbol e a p symbol _ hp

def emptyStackFormula {α : Type} {M H : ℕ} (e : Option α ≃ Fin M)
    (p : Fin H → Fin M → ℕ) : Formula := by
  classical
  exact allFin (fun i => isSymbol e (p i) none)

theorem eval_emptyStackFormula {α : Type} [DecidableEq α] {M H : ℕ}
    (e : Option α ≃ Fin M) (p : Fin H → Fin M → ℕ) (a : ℕ → Bool)
    (xs : List α) (hp : EncodesCells e p a xs) (hx : xs.length ≤ H) :
    (emptyStackFormula e p).eval a = true ↔ xs = [] := by
  simp only [emptyStackFormula, eval_allFin, eval_isSymbol e a _ _ _ (hp _)]
  constructor
  · intro h
    apply bounded_cells_eq hx (List.length_nil ▸ Nat.zero_le H)
    intro i hi
    exact h ⟨i, hi⟩
  · rintro rfl
    simp [cell]

/-- There are at most three symbol literals per cell. -/
theorem inputCellFormula_encoded_bound {α : Type} {M : ℕ}
    (e : Option α ≃ Fin M) (left right : Bool → α) (x : Word) (B : ℕ)
    (p : Fin M → ℕ) (i V : ℕ) (hp : ∀ s, p s ≤ V) :
    (inputCellFormula e left right x B p i).encode.length ≤ 3 * V + 13 := by
  classical
  unfold inputCellFormula
  split
  · rename_i hi
    have h := isSymbol_encoded_bound e p (some (left x[i])) V hp
    omega
  · split
    · have hn := isSymbol_encoded_bound e p none V hp
      have hf := isSymbol_encoded_bound e p (some (right false)) V hp
      have ht := isSymbol_encoded_bound e p (some (right true)) V hp
      simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil]
      omega
    · have h := isSymbol_encoded_bound e p none V hp
      omega

theorem inputStackFormula_encoded_bound {α : Type} {M H : ℕ}
    (e : Option α ≃ Fin M) (left right : Bool → α) (x : Word) (B : ℕ)
    (p : Fin H → Fin M → ℕ) (V : ℕ) (hp : ∀ i s, p i s ≤ V) :
    (inputStackFormula e left right x B p).encode.length ≤ H * (3 * V + 15) + 10 := by
  exact allFin_encoded_bound _ _ (fun i => inputCellFormula_encoded_bound e left right x B
    (p i) i.val V (hp i))

theorem emptyStackFormula_encoded_bound {α : Type} {M H : ℕ}
    (e : Option α ≃ Fin M) (p : Fin H → Fin M → ℕ) (V : ℕ)
    (hp : ∀ i s, p i s ≤ V) :
    (emptyStackFormula e p).encode.length ≤ H * (V + 5) + 10 := by
  classical
  exact allFin_encoded_bound _ _ (fun i => isSymbol_encoded_bound e (p i) none V (hp i))

end
end Complexity.Reduction

#print axioms Complexity.Reduction.eval_inputCellFormula
#print axioms Complexity.Reduction.eval_emptyStackFormula
#print axioms Complexity.Reduction.inputStackFormula_encoded_bound
