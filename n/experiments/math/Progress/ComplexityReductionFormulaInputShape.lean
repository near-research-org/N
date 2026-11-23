import ComplexityReductionCells

/-! Local bounded-cell constraints for a fixed input followed by an arbitrary
bounded certificate. The alphabet maps may be the original verifier's exact
input-alphabet translation; no certificate enumeration is performed. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction

variable {α : Type*}

/-- Each bounded position is either a fixed input symbol, a certificate
symbol or an empty cell. Cells after the certificate bound must be empty. -/
def InputCells (left right : Bool → α) (x : List Bool) (B H : ℕ)
    (xs : List α) : Prop :=
  ∀ i, i < H →
    if h : i < x.length then cell xs i = some (left x[i])
    else if i < x.length + B then
      cell xs i = none ∨ ∃ b : Bool, cell xs i = some (right b)
    else cell xs i = none

/-- A convenient unbounded statement of the same prefix and suffix rules. -/
def PrefixCertificateCells (left right : Bool → α) (x : List Bool) (B : ℕ)
    (xs : List α) : Prop :=
  xs.length ≤ x.length + B ∧
    (∀ i, ∀ hi : i < x.length, cell xs i = some (left x[i])) ∧
    ∀ i, x.length ≤ i → cell xs i = none ∨ ∃ b : Bool, cell xs i = some (right b)

private theorem rightCells_iff (right : Bool → α) (xs : List α) :
    (∀ i, cell xs i = none ∨ ∃ b : Bool, cell xs i = some (right b)) ↔
      ∃ w : List Bool, xs = w.map right := by
  induction xs with
  | nil =>
      constructor
      · intro _; exact ⟨[], rfl⟩
      · intro _ i; exact Or.inl rfl
  | cons y ys ih =>
      constructor
      · intro h
        have hh := h 0
        simp only [cell, List.getElem?_cons_zero, Option.some_ne_none, false_or,
          Option.some.injEq] at hh
        obtain ⟨b, rfl⟩ := hh
        have ht : ∀ i, cell ys i = none ∨ ∃ b : Bool, cell ys i = some (right b) := by
          intro i
          simpa only [cell, List.getElem?_cons_succ] using h (i + 1)
        obtain ⟨w, rfl⟩ := ih.mp ht
        exact ⟨b :: w, rfl⟩
      · rintro ⟨w, hw⟩ i
        have he := congrArg (fun l : List α => l[i]?) hw
        rw [List.getElem?_map] at he
        cases hi : w[i]? with
        | none => exact Or.inl (by simpa only [hi, Option.map_none, cell] using he)
        | some b => exact Or.inr ⟨b, by simpa only [hi, Option.map_some, cell] using he⟩

theorem prefixCertificateCells_iff (left right : Bool → α) (x : List Bool)
    (B : ℕ) (xs : List α) :
    PrefixCertificateCells left right x B xs ↔
      ∃ w : List Bool, w.length ≤ B ∧ xs = x.map left ++ w.map right := by
  induction x generalizing xs with
  | nil =>
      constructor
      · rintro ⟨hlen, _, hright⟩
        obtain ⟨w, rfl⟩ := (rightCells_iff right xs).mp (fun i => hright i (Nat.zero_le i))
        exact ⟨w, by simpa using hlen, by simp⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨by simpa using hw, ?_, ?_⟩
        · intro i hi; simp at hi
        · intro i _
          simpa using ((rightCells_iff right (w.map right)).mpr ⟨w, rfl⟩) i
  | cons a x ih =>
      constructor
      · rintro ⟨hlen, hprefix, hright⟩
        cases xs with
        | nil =>
            have hh := hprefix 0 (by simp)
            simp [cell] at hh
        | cons y ys =>
            have hh := hprefix 0 (by simp)
            simp only [cell, List.getElem?_cons_zero, List.getElem_cons_zero,
              Option.some.injEq] at hh
            subst y
            have ht : PrefixCertificateCells left right x B ys := by
              refine ⟨?_, ?_, ?_⟩
              · simp only [List.length_cons] at hlen
                omega
              · intro i hi
                have hi' : i + 1 < (a :: x).length := by simp only [List.length_cons]; omega
                have he : (a :: x)[i + 1] = x[i] := rfl
                have hh := hprefix (i + 1) hi'
                rw [he] at hh
                exact hh
              · intro i hi
                simpa only [cell, List.getElem?_cons_succ] using
                  hright (i + 1) (by simp only [List.length_cons]; omega)
            obtain ⟨w, hw, he⟩ := (ih ys).mp ht
            exact ⟨w, hw, by simp [he]⟩
      · rintro ⟨w, hw, rfl⟩
        have ht := (ih (x.map left ++ w.map right)).mpr ⟨w, hw, rfl⟩
        rcases ht with ⟨hlen, hprefix, hright⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_map, List.length_cons] at hlen ⊢
          omega
        · intro i hi
          cases i with
          | zero => rfl
          | succ i =>
              simpa only [List.map_cons, List.cons_append, cell, List.getElem?_cons_succ,
                List.getElem_cons_succ] using hprefix i (by simpa using hi)
        · intro i hi
          cases i with
          | zero => simp at hi
          | succ i =>
              simpa only [List.map_cons, List.cons_append, cell, List.getElem?_cons_succ] using
                hright i (by simpa using hi)

/-- The finite window loses neither the prefix nor a certificate boundary:
its local constraints are equivalent to the full original list statement. -/
theorem inputCells_iff_prefix (left right : Bool → α) (x : List Bool) (B H : ℕ)
    (xs : List α) (hx : xs.length ≤ H) (hH : x.length + B ≤ H) :
    InputCells left right x B H xs ↔ PrefixCertificateCells left right x B xs := by
  constructor
  · intro h
    have hlen : xs.length ≤ x.length + B := by
      by_cases hlt : x.length + B < H
      · have hb := h (x.length + B) hlt
        have hn : ¬ x.length + B < x.length := by omega
        simp only [hn, dite_false, lt_self_iff_false, if_false] at hb
        exact List.getElem?_eq_none_iff.mp hb
      · omega
    refine ⟨hlen, ?_, ?_⟩
    · intro i hi
      have hh := h i (by omega)
      simpa only [hi, dite_true] using hh
    · intro i hi
      by_cases hilt : i < H
      · have hh := h i hilt
        have hin : ¬ i < x.length := by omega
        simp only [hin, dite_false] at hh
        by_cases hib : i < x.length + B
        · simpa only [hib, if_true] using hh
        · exact Or.inl (by simpa only [hib, if_false] using hh)
      · exact Or.inl (List.getElem?_eq_none_iff.mpr (by omega))
  · rintro ⟨hlen, hprefix, hright⟩ i hi
    by_cases hip : i < x.length
    · simp only [hip, dite_true]
      exact hprefix i hip
    · simp only [hip, dite_false]
      by_cases hib : i < x.length + B
      · simp only [hib, if_true]
        exact hright i (by omega)
      · simp only [hib, if_false]
        exact List.getElem?_eq_none_iff.mpr (by omega)

/-- Local input formulas therefore quantify certificate bits, rather than
enumerating exponentially many certificates. -/
theorem inputCells_iff (left right : Bool → α) (x : List Bool) (B H : ℕ)
    (xs : List α) (hx : xs.length ≤ H) (hH : x.length + B ≤ H) :
    InputCells left right x B H xs ↔
      ∃ w : List Bool, w.length ≤ B ∧ xs = x.map left ++ w.map right := by
  rw [inputCells_iff_prefix left right x B H xs hx hH,
    prefixCertificateCells_iff]

end Complexity.Reduction

#print axioms Complexity.Reduction.inputCells_iff
