import ComplexityReductionCells
import ComplexityReductionBoolean

/-! Concrete local Boolean formulas for the list-stack instructions of TM2.
The alphabet equivalence is fixed with the machine. The number of constraints
is linear in stack capacity; the bounds below measure the actual SAT encoding. -/
namespace Complexity.Reduction

variable {α : Type*} [DecidableEq α] {M : ℕ}

/-- A row's propositional variables specify its cell's unique alphabet value. -/
def EncodesCells {H : ℕ} (e : Option α ≃ Fin M) (indices : Fin H → Fin M → ℕ)
    (a : ℕ → Bool) (xs : List α) : Prop :=
  ∀ i s, a (indices i s) = decide (cell xs i.val = e.symm s)

/-- Compare two cells by equating each of their finite alphabet indicators. -/
def symbolEq (left right : Fin M → ℕ) : Formula :=
  allFin (fun s => iffOf (.var (left s)) (.var (right s)))

theorem eval_symbolEq (e : Option α ≃ Fin M) (a : ℕ → Bool)
    (left right : Fin M → ℕ) (x y : Option α)
    (hl : ∀ s, a (left s) = decide (x = e.symm s))
    (hr : ∀ s, a (right s) = decide (y = e.symm s)) :
    (symbolEq left right).eval a = true ↔ x = y := by
  simp only [symbolEq, eval_allFin, eval_iffOf, Formula.eval]
  constructor
  · intro h
    have hh := h (e x)
    simp [hl, hr] at hh
    exact hh.symm
  · intro h s
    rw [hl, hr, h]

def isSymbol (e : Option α ≃ Fin M) (indices : Fin M → ℕ) (x : Option α) : Formula :=
  .var (indices (e x))

theorem eval_isSymbol (e : Option α ≃ Fin M) (a : ℕ → Bool)
    (indices : Fin M → ℕ) (x y : Option α)
    (h : ∀ s, a (indices s) = decide (x = e.symm s)) :
    (isSymbol e indices y).eval a = true ↔ x = y := by
  simp [isSymbol, Formula.eval, h]

def copyGate {H : ℕ} (old new : Fin H → Fin M → ℕ) : Formula :=
  allFin (fun i => symbolEq (new i) (old i))

theorem eval_copyGate {H : ℕ} (e : Option α ≃ Fin M) (a : ℕ → Bool)
    (old new : Fin H → Fin M → ℕ) (xs ys : List α)
    (hx : xs.length ≤ H) (hy : ys.length ≤ H)
    (ho : EncodesCells e old a xs) (hn : EncodesCells e new a ys) :
    (copyGate old new).eval a = true ↔ ys = xs := by
  rw [← copyCells_iff hx hy]
  simp only [copyGate, eval_allFin, eval_symbolEq e a _ _ _ _ (hn _) (ho _)]
  constructor
  · intro h i hi; exact h ⟨i, hi⟩
  · intro h i; exact h i.val i.isLt

/-- The last conjunct prevents overflow; dropping it would encode truncation. -/
def pushGate (e : Option α ≃ Fin M) (x : α) :
    {H : ℕ} → (Fin H → Fin M → ℕ) → (Fin H → Fin M → ℕ) → Formula
  | 0, _, _ => bottom
  | H + 1, old, new =>
    .conj (isSymbol e (new 0) (some x))
      (.conj (allFin (fun i : Fin H => symbolEq (new i.succ) (old i.castSucc)))
        (isSymbol e (old (Fin.last H)) none))

theorem eval_pushGate {H : ℕ} (e : Option α ≃ Fin M) (a : ℕ → Bool)
    (old new : Fin H → Fin M → ℕ) (x : α) (xs ys : List α)
    (hx : xs.length ≤ H) (hy : ys.length ≤ H)
    (ho : EncodesCells e old a xs) (hn : EncodesCells e new a ys) :
    (pushGate e x old new).eval a = true ↔ ys = x :: xs := by
  rw [← pushCells_iff hx hy]
  cases H with
  | zero => simp [pushGate, PushCells]
  | succ H =>
    simp only [pushGate, Formula.eval, Bool.and_eq_true, eval_allFin,
      eval_isSymbol e a _ _ _ (hn 0), eval_isSymbol e a _ _ _ (ho (Fin.last H)),
      eval_symbolEq e a _ _ _ _ (hn _) (ho _)]
    simp only [PushCells, Nat.zero_lt_succ, true_and, Nat.add_sub_cancel, Fin.val_zero,
      Fin.val_last, Fin.val_succ, Fin.val_castSucc]
    constructor
    · rintro ⟨hhead, hshift, hlast⟩
      exact ⟨hhead, fun i hi => hshift ⟨i, by omega⟩, hlast⟩
    · rintro ⟨hhead, hshift, hlast⟩
      exact ⟨hhead, fun i => hshift i.val (by omega), hlast⟩

/-- Pop shifts all occupied cells left and supplies a literal empty boundary. -/
def popGate (e : Option α ≃ Fin M) :
    {H : ℕ} → (Fin H → Fin M → ℕ) → (Fin H → Fin M → ℕ) → Formula
  | 0, _, _ => top
  | H + 1, old, new =>
    .conj (allFin (fun i : Fin H => symbolEq (new i.castSucc) (old i.succ)))
      (isSymbol e (new (Fin.last H)) none)

theorem eval_popGate {H : ℕ} (e : Option α ≃ Fin M) (a : ℕ → Bool)
    (old new : Fin H → Fin M → ℕ) (xs ys : List α)
    (hx : xs.length ≤ H) (hy : ys.length ≤ H)
    (ho : EncodesCells e old a xs) (hn : EncodesCells e new a ys) :
    (popGate e old new).eval a = true ↔ ys = xs.tail := by
  rw [← popCells_iff hx hy]
  cases H with
  | zero => simp [popGate, PopCells]
  | succ H =>
    simp only [popGate, Formula.eval, Bool.and_eq_true, eval_allFin,
      eval_isSymbol e a _ _ _ (hn (Fin.last H)),
      eval_symbolEq e a _ _ _ _ (hn _) (ho _), Fin.val_castSucc, Fin.val_succ, Fin.val_last]
    constructor
    · rintro ⟨hshift, hlast⟩ i hi
      by_cases hb : i < H
      · simpa [PopCells, show i + 1 < H + 1 by omega] using hshift ⟨i, hb⟩
      · have he : i = H := by omega
        subst i
        simpa using hlast
    · intro h
      refine ⟨?_, ?_⟩
      · intro i
        simpa [show i.val + 1 < H + 1 by omega] using h i.val (by omega)
      · simpa using h H (by omega)

/-- Unary variable names are included in this bound. -/
theorem symbolEq_encoded_bound (left right : Fin M → ℕ) (V : ℕ)
    (hl : ∀ s, left s ≤ V) (hr : ∀ s, right s ≤ V) :
    (symbolEq left right).encode.length ≤ M * (4 * V + 24) + 10 := by
  apply allFin_encoded_bound _ (4 * V + 22)
  intro s
  rw [iffOf_encoded_length]
  have hls := hl s
  have hrs := hr s
  simp [Formula.encode]
  omega

theorem isSymbol_encoded_bound (e : Option α ≃ Fin M) (indices : Fin M → ℕ)
    (x : Option α) (V : ℕ) (h : ∀ s, indices s ≤ V) :
    (isSymbol e indices x).encode.length ≤ V + 3 := by
  have hh := h (e x)
  simp [isSymbol, Formula.encode]
  omega

theorem copyGate_encoded_bound {H : ℕ} (old new : Fin H → Fin M → ℕ) (V : ℕ)
    (ho : ∀ i s, old i s ≤ V) (hn : ∀ i s, new i s ≤ V) :
    (copyGate old new).encode.length ≤ H * (M * (4 * V + 24) + 12) + 10 := by
  exact allFin_encoded_bound _ _ (fun i => symbolEq_encoded_bound _ _ V (hn i) (ho i))

theorem conj_encoded_length (p q : Formula) :
    (Formula.conj p q).encode.length = p.encode.length + q.encode.length + 2 := by
  simp [Formula.encode]

theorem pushGate_encoded_bound {H : ℕ} (e : Option α ≃ Fin M) (x : α)
    (old new : Fin H → Fin M → ℕ) (V : ℕ)
    (ho : ∀ i s, old i s ≤ V) (hn : ∀ i s, new i s ≤ V) :
    (pushGate e x old new).encode.length ≤ H * (M * (4 * V + 24) + 12) + 2 * V + 24 := by
  cases H with
  | zero => simp [pushGate]
  | succ H =>
    have hh := isSymbol_encoded_bound e (new 0) (some x) V (hn 0)
    have ht := isSymbol_encoded_bound e (old (Fin.last H)) none V (ho (Fin.last H))
    have hs := allFin_encoded_bound
      (fun i : Fin H => symbolEq (new i.succ) (old i.castSucc))
      (M * (4 * V + 24) + 10)
      (fun i => symbolEq_encoded_bound _ _ V (hn i.succ) (ho i.castSucc))
    simp only [pushGate, conj_encoded_length]
    nlinarith

theorem popGate_encoded_bound {H : ℕ} (e : Option α ≃ Fin M)
    (old new : Fin H → Fin M → ℕ) (V : ℕ)
    (ho : ∀ i s, old i s ≤ V) (hn : ∀ i s, new i s ≤ V) :
    (popGate e old new).encode.length ≤ H * (M * (4 * V + 24) + 12) + V + 20 := by
  cases H with
  | zero => simp [popGate]
  | succ H =>
    have ht := isSymbol_encoded_bound e (new (Fin.last H)) none V (hn (Fin.last H))
    have hs := allFin_encoded_bound
      (fun i : Fin H => symbolEq (new i.castSucc) (old i.succ))
      (M * (4 * V + 24) + 10)
      (fun i => symbolEq_encoded_bound _ _ V (hn i.castSucc) (ho i.succ))
    simp only [popGate, conj_encoded_length]
    nlinarith

end Complexity.Reduction

#print axioms Complexity.Reduction.eval_copyGate
#print axioms Complexity.Reduction.eval_pushGate
#print axioms Complexity.Reduction.eval_popGate
#print axioms Complexity.Reduction.copyGate_encoded_bound

#print axioms Complexity.Reduction.pushGate_encoded_bound
#print axioms Complexity.Reduction.popGate_encoded_bound
