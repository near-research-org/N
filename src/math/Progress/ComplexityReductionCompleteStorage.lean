import Definitions

/-! Explicit finite scratch storage for the recursive statement compiler. -/
namespace Complexity.Reduction

/-- A list occupies consecutive configuration slots without identifying any. -/
def Stores {α : Type*} (cfg : ℕ → α) (base : ℕ) (xs : List α) : Prop :=
  ∀ i (hi : i < xs.length), cfg (base + i) = xs[i]

theorem stores_nil {α : Type*} (cfg : ℕ → α) (base : ℕ) : Stores cfg base [] := by
  intro i hi
  simp at hi

theorem stores_cons_iff {α : Type*} (cfg : ℕ → α) (base : ℕ) (x : α) (xs : List α) :
    Stores cfg base (x :: xs) ↔ cfg base = x ∧ Stores cfg (base + 1) xs := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hh := h 0 (by simp)
      change cfg (base + 0) = x at hh
      simpa using hh
    · intro i hi
      have hh := h (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hh
  · rintro ⟨hhead, htail⟩ i hi
    cases i with
    | zero => simpa using hhead
    | succ i =>
        have hh := htail i (by simpa using hi)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hh

theorem stores_append_iff {α : Type*} (cfg : ℕ → α) (base : ℕ) (xs ys : List α) :
    Stores cfg base (xs ++ ys) ↔ Stores cfg base xs ∧ Stores cfg (base + xs.length) ys := by
  induction xs generalizing base with
  | nil => simp [stores_nil]
  | cons x xs ih =>
      simp only [List.cons_append, stores_cons_iff, ih, List.length_cons]
      have hbase : base + (xs.length + 1) = base + 1 + xs.length := by omega
      rw [hbase]
      exact and_assoc.symm

/-- Input and output have slots zero and one; all scratch entries follow. -/
def storedConfigurations {α : Type*} (start finish : α) (scratch : List α) : ℕ → α
  | 0 => start
  | 1 => finish
  | n + 2 => scratch[n]?.getD start

@[simp] theorem storedConfigurations_start {α : Type*} (start finish : α) (scratch : List α) :
    storedConfigurations start finish scratch 0 = start := rfl

@[simp] theorem storedConfigurations_finish {α : Type*} (start finish : α) (scratch : List α) :
    storedConfigurations start finish scratch 1 = finish := rfl

theorem storedConfigurations_stores {α : Type*} (start finish : α) (scratch : List α) :
    Stores (storedConfigurations start finish scratch) 2 scratch := by
  intro i hi
  rw [Nat.add_comm 2 i]
  simp [storedConfigurations, List.getElem?_eq_getElem hi]

/-- Every allocated or unused slot preserves any property shared by input,
output, and the concrete scratch list. -/
theorem storedConfigurations_property {α : Type*} (start finish : α) (scratch : List α)
    (P : α → Prop) (hs : P start) (hf : P finish) (hw : ∀ c ∈ scratch, P c) (i : ℕ) :
    P (storedConfigurations start finish scratch i) := by
  cases i with
  | zero => exact hs
  | succ i =>
      cases i with
      | zero => exact hf
      | succ i =>
          change P (scratch[i]?.getD start)
          cases h : scratch[i]? with
          | none => exact hs
          | some c =>
              exact hw c (List.mem_of_getElem? h)

end Complexity.Reduction

#print axioms Complexity.Reduction.storedConfigurations_stores
#print axioms Complexity.Reduction.storedConfigurations_property
