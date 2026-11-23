import ComplexityReductionFiniteGates
import Mathlib.Logic.Equiv.Fin.Basic

/-! Concrete polynomial variable allocation for computation tableaux. Each
row reserves two fields for finite control and one field for every stack
cell. Each finite field uses one Boolean variable per possible symbol. No
bounded configuration is enumerated as a single state. -/
namespace Complexity.Reduction

/-- Mixed-radix packing of a rectangular array into one interval. -/
def addressEquiv (rows fields symbols : ℕ) :
    (Fin rows × Fin fields) × Fin symbols ≃ Fin (rows * fields * symbols) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- The variable address of one finite-valued field's indicator bit. -/
def fieldIndex {rows fields symbols : ℕ} (r : Fin rows) (f : Fin fields)
    (a : Fin symbols) : ℕ := (addressEquiv rows fields symbols ((r, f), a)).val

theorem fieldIndex_eq {rows fields symbols : ℕ} (r : Fin rows) (f : Fin fields)
    (a : Fin symbols) : fieldIndex r f a = a.val + symbols * (f.val + fields * r.val) := rfl

/-- The actual unary variable index is bounded by the number of allocated
indicator bits, a product of the three rectangular dimensions. -/
theorem fieldIndex_lt {rows fields symbols : ℕ} (r : Fin rows) (f : Fin fields)
    (a : Fin symbols) : fieldIndex r f a < rows * fields * symbols :=
  (addressEquiv rows fields symbols ((r, f), a)).isLt

theorem fieldIndex_eq_iff {rows fields symbols : ℕ}
    (r r' : Fin rows) (f f' : Fin fields) (a a' : Fin symbols) :
    fieldIndex r f a = fieldIndex r' f' a' ↔ r = r' ∧ f = f' ∧ a = a' := by
  constructor
  · intro h
    have hh : ((r, f), a) = ((r', f'), a') :=
      (addressEquiv rows fields symbols).injective (Fin.ext h)
    simpa only [Prod.mk.injEq, and_assoc] using hh
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- All row fields: label, finite local state, then the bounded stack cells. -/
def fieldCount (stackCount height : ℕ) : ℕ := 2 + stackCount * height

def labelField (stackCount height : ℕ) : Fin (fieldCount stackCount height) := ⟨0, by simp [fieldCount]⟩
def stateField (stackCount height : ℕ) : Fin (fieldCount stackCount height) := ⟨1, by unfold fieldCount; omega⟩

def stackField {stackCount height : ℕ} (s : Fin stackCount) (i : Fin height) :
    Fin (fieldCount stackCount height) := Fin.natAdd 2 (finProdFinEquiv (s, i))

theorem stackField_eq {stackCount height : ℕ} (s : Fin stackCount) (i : Fin height) :
    (stackField s i).val = 2 + (i.val + height * s.val) := rfl

theorem stackField_injective {stackCount height : ℕ} (s s' : Fin stackCount) (i i' : Fin height) :
    stackField s i = stackField s' i' ↔ s = s' ∧ i = i' := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    have he : finProdFinEquiv (s, i) = finProdFinEquiv (s', i') :=
      Fin.ext (Nat.add_left_cancel hv)
    simpa using finProdFinEquiv.injective he
  · rintro ⟨rfl, rfl⟩; rfl

theorem stackField_ne_label {stackCount height : ℕ} (s : Fin stackCount) (i : Fin height) :
    stackField s i ≠ labelField stackCount height := by
  intro h
  have hh := congrArg Fin.val h
  change 2 + _ = 0 at hh
  omega

theorem stackField_ne_state {stackCount height : ℕ} (s : Fin stackCount) (i : Fin height) :
    stackField s i ≠ stateField stackCount height := by
  intro h
  have hh := congrArg Fin.val h
  change 2 + _ = 1 at hh
  omega

theorem labelField_ne_state (stackCount height : ℕ) :
    labelField stackCount height ≠ stateField stackCount height := by
  intro h
  have hh := congrArg Fin.val h
  contradiction

/-- Concrete address for a stack cell's symbol-indicator bit. -/
def stackIndex {rows stackCount height symbols : ℕ} (r : Fin rows)
    (s : Fin stackCount) (i : Fin height) (a : Fin symbols) : ℕ :=
  fieldIndex r (stackField s i) a

theorem stackIndex_lt {rows stackCount height symbols : ℕ} (r : Fin rows)
    (s : Fin stackCount) (i : Fin height) (a : Fin symbols) :
    stackIndex r s i a < rows * (2 + stackCount * height) * symbols :=
  fieldIndex_lt r (stackField s i) a

theorem stackIndex_eq_iff {rows stackCount height symbols : ℕ} (r r' : Fin rows)
    (s s' : Fin stackCount) (i i' : Fin height) (a a' : Fin symbols) :
    stackIndex r s i a = stackIndex r' s' i' a' ↔
      r = r' ∧ s = s' ∧ i = i' ∧ a = a' := by
  simp only [stackIndex, fieldIndex_eq_iff, stackField_injective, and_assoc]

/-- Extend any finite rectangle of indicator bits to the full SAT assignment.
All unallocated natural-number variables are false. -/
def packAssignment {rows fields symbols : ℕ}
    (bits : Fin rows → Fin fields → Fin symbols → Bool) (n : ℕ) : Bool :=
  if hn : n < rows * fields * symbols then
    let position := (addressEquiv rows fields symbols).symm ⟨n, hn⟩
    bits position.1.1 position.1.2 position.2
  else false

@[simp] theorem packAssignment_at {rows fields symbols : ℕ}
    (bits : Fin rows → Fin fields → Fin symbols → Bool)
    (r : Fin rows) (f : Fin fields) (a : Fin symbols) :
    packAssignment bits (fieldIndex r f a) = bits r f a := by
  simp only [packAssignment, fieldIndex_lt, dite_true]
  have h : (⟨fieldIndex r f a, fieldIndex_lt r f a⟩ : Fin (rows * fields * symbols)) =
      addressEquiv rows fields symbols ((r, f), a) := rfl
  rw [h, Equiv.symm_apply_apply]

/-- Canonical one-hot assignment for arbitrary finite field values. -/
def packSymbols {rows fields symbols : ℕ}
    (value : Fin rows → Fin fields → Fin symbols) : ℕ → Bool :=
  packAssignment (fun r f a => decide (value r f = a))

@[simp] theorem packSymbols_at {rows fields symbols : ℕ}
    (value : Fin rows → Fin fields → Fin symbols)
    (r : Fin rows) (f : Fin fields) (a : Fin symbols) :
    packSymbols value (fieldIndex r f a) = true ↔ value r f = a := by
  simp [packSymbols]

/-- Every concrete field has exactly one true bit; the reverse direction
identifies its unique represented value. -/
theorem packSymbols_unique {rows fields symbols : ℕ}
    (value : Fin rows → Fin fields → Fin symbols) (r : Fin rows) (f : Fin fields) :
    ∃! a : Fin symbols, packSymbols value (fieldIndex r f a) = true := by
  refine ⟨value r f, by simp, ?_⟩
  intro a ha
  exact (packSymbols_at value r f a).mp ha |>.symm

/-- Validity of all finite row fields as one-hot signals. -/
def fieldValidity (rows fields symbols : ℕ) : Formula :=
  allFin (fun r : Fin rows => allFin (fun f : Fin fields =>
    oneHot (List.ofFn (fun a : Fin symbols => fieldIndex r f a))))

/-- Any satisfying assignment decodes to a unique value in every row field;
conversely the decoded values completely specify all allocated bits. -/
theorem fieldValidity_iff_decodes (rows fields symbols : ℕ) (assignment : ℕ → Bool) :
    (fieldValidity rows fields symbols).eval assignment = true ↔
      ∃ value : Fin rows → Fin fields → Fin symbols,
        ∀ r f, Selects assignment (fieldIndex r f) (value r f) := by
  classical
  simp only [fieldValidity, eval_allFin, eval_oneHot_iff_selects]
  constructor
  · intro h
    choose value hv using h
    exact ⟨value, hv⟩
  · rintro ⟨value, hv⟩ r f
    exact ⟨value r f, hv r f⟩

theorem packSymbols_selects {rows fields symbols : ℕ}
    (value : Fin rows → Fin fields → Fin symbols) (r : Fin rows) (f : Fin fields) :
    Selects (packSymbols value) (fieldIndex r f) (value r f) := by
  intro a
  simp only [packSymbols, packAssignment_at]
  simp only [eq_comm]

/-- All rows of any specified finite field contents have a concrete satisfying
assignment; independence follows from the proved address inversion. -/
theorem fieldValidity_satisfied {rows fields symbols : ℕ}
    (value : Fin rows → Fin fields → Fin symbols) :
    (fieldValidity rows fields symbols).eval (packSymbols value) = true := by
  exact (fieldValidity_iff_decodes rows fields symbols _).mpr
    ⟨value, packSymbols_selects value⟩

/-- This counts actual serialized syntax, including every repeated unary
variable reference. For fixed symbol width it is polynomial in rows/fields. -/
theorem fieldValidity_encoded_bound (rows fields symbols : ℕ) :
    (fieldValidity rows fields symbols).encode.length ≤
      rows * (fields * ((symbols + 1)^2 *
        (rows * fields * symbols + 15) + 2) + 12) + 10 := by
  apply allFin_encoded_bound
  intro r
  have h := allFin_encoded_bound
    (fun f : Fin fields => oneHot (List.ofFn (fun a : Fin symbols => fieldIndex r f a)))
    ((symbols + 1)^2 * (rows * fields * symbols + 15)) (by
      intro f
      have h' := oneHot_encoded_bound
        (List.ofFn (fun a : Fin symbols => fieldIndex r f a))
        (rows * fields * symbols) (by
          intro i hi
          obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hi
          exact Nat.le_of_lt (fieldIndex_lt r f a))
      simpa only [List.length_ofFn] using h')
  convert h using 1 <;> ring

/-- Exact polynomial bit allocation for time and cell-height polynomials;
stack count and symbol width belong to the fixed machine. -/
noncomputable def allocationPolynomial (time height : Polynomial ℕ) (stackCount symbols : ℕ) : Polynomial ℕ :=
  (time + 1) * (2 + Polynomial.C stackCount * height) * Polynomial.C symbols

theorem allocationPolynomial_eval (time height : Polynomial ℕ) (stackCount symbols n : ℕ) :
    (allocationPolynomial time height stackCount symbols).eval n =
      (time.eval n + 1) * (2 + stackCount * height.eval n) * symbols := by
  simp [allocationPolynomial]

/-- The syntax's unary-index representation also stays within a polynomial
bound: a single variable costs its address plus exactly three bits. -/
theorem stackVariable_encoded_bound {rows stackCount height symbols : ℕ} (r : Fin rows)
    (s : Fin stackCount) (i : Fin height) (a : Fin symbols) :
    (Formula.var (stackIndex r s i a)).encode.length ≤
      rows * (2 + stackCount * height) * symbols + 2 := by
  have hi := stackIndex_lt r s i a
  simp [Formula.encode]
  omega

end Complexity.Reduction

#print axioms Complexity.Reduction.fieldIndex_eq_iff
#print axioms Complexity.Reduction.stackIndex_eq_iff
#print axioms Complexity.Reduction.packAssignment_at
#print axioms Complexity.Reduction.packSymbols_unique
#print axioms Complexity.Reduction.fieldValidity_iff_decodes
#print axioms Complexity.Reduction.fieldValidity_satisfied
#print axioms Complexity.Reduction.fieldValidity_encoded_bound
#print axioms Complexity.Reduction.allocationPolynomial_eval
#print axioms Complexity.Reduction.stackVariable_encoded_bound
