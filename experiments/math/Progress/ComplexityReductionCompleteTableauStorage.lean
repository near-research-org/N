import ComplexityReductionCompleteStorage

/-! A concrete disjoint allocation for all primary tableau rows and every
transition's intermediate configurations. Division by the fixed scratch width
locates its transition; no transition can overwrite an original row. -/
namespace Complexity.Reduction

/-- Primary rows followed by one fixed-width scratch block per transition. -/
def tableauSlotCount (time scratchWidth : ℕ) : ℕ := time + 1 + time * scratchWidth

/-- The start of one transition's private scratch block. -/
def tableauScratchBase {time : ℕ} (scratchWidth : ℕ) (t : Fin time) : ℕ :=
  time + 1 + t.val * scratchWidth

/-- Explicit total storage. Unused cells default to that transition's old row;
locations beyond all scratch blocks default to the initial row. -/
def tableauStore {α : Type*} {time : ℕ} (rows : Fin (time + 1) → α)
    (witness : Fin time → List α) (scratchWidth : ℕ) (n : ℕ) : α :=
  if hrow : n < time + 1 then rows ⟨n, hrow⟩
  else
    let offset := n - (time + 1)
    if ht : offset / scratchWidth < time then
      let t : Fin time := ⟨offset / scratchWidth, ht⟩
      (witness t)[offset % scratchWidth]?.getD (rows t.castSucc)
    else rows ⟨0, Nat.zero_lt_succ time⟩

@[simp] theorem tableauStore_row {α : Type*} {time : ℕ}
    (rows : Fin (time + 1) → α) (witness : Fin time → List α) (S : ℕ)
    (row : Fin (time + 1)) : tableauStore rows witness S row.val = rows row := by
  simp only [tableauStore, row.isLt, dite_true]

private theorem scratch_quotient {time S : ℕ} (t : Fin time) {i : ℕ} (hi : i < S) :
    (t.val * S + i) / S = t.val := by
  have hS : 0 < S := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right i t.val hS, Nat.div_eq_of_lt hi, Nat.zero_add]

private theorem scratch_remainder {time S : ℕ} (t : Fin time) {i : ℕ} (hi : i < S) :
    (t.val * S + i) % S = i := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt hi]

/-- Every actual intermediate witness occupies its own consecutive slots.
When S=0 the hypothesis forces every witness list to be empty. -/
theorem tableauStore_stores {α : Type*} {time : ℕ}
    (rows : Fin (time + 1) → α) (witness : Fin time → List α) (S : ℕ)
    (width : ∀ t, (witness t).length ≤ S) (t : Fin time) :
    Stores (tableauStore rows witness S) (tableauScratchBase S t) (witness t) := by
  intro i hi
  have hiS : i < S := hi.trans_le (width t)
  have hn : ¬ tableauScratchBase S t + i < time + 1 := by
    unfold tableauScratchBase
    omega
  have hoff : tableauScratchBase S t + i - (time + 1) = t.val * S + i := by
    unfold tableauScratchBase
    omega
  have hquot := scratch_quotient t hiS
  have hrem := scratch_remainder t hiS
  simp only [tableauStore, hn, dite_false, hoff, hquot, t.isLt, dite_true, hrem]
  simp [List.getElem?_eq_getElem hi]

/-- All slots preserve any property shared by the original rows and every
concrete intermediate witness, including unused and out-of-range cells. -/
theorem tableauStore_property {α : Type*} {time : ℕ}
    (rows : Fin (time + 1) → α) (witness : Fin time → List α) (S : ℕ)
    (P : α → Prop) (hrows : ∀ row, P (rows row))
    (hwitness : ∀ t c, c ∈ witness t → P c) (n : ℕ) :
    P (tableauStore rows witness S n) := by
  unfold tableauStore
  split
  · exact hrows _
  · dsimp only
    split
    · rename_i ht
      cases h : (witness ⟨(n - (time + 1)) / S, ht⟩)[(n - (time + 1)) % S]? with
      | none => simpa only [h, Option.getD_none] using hrows (⟨(n - (time + 1)) / S, ht⟩ : Fin time).castSucc
      | some c =>
          simpa only [h, Option.getD_some] using hwitness _ c (List.mem_of_getElem? h)
    · exact hrows _

theorem tableauSlotCount_pos (time S : ℕ) : 0 < tableauSlotCount time S := by
  unfold tableauSlotCount
  omega

/-- Every original row is inside the finite allocation. -/
theorem tableauRow_lt_slots {time S : ℕ} (row : Fin (time + 1)) :
    row.val < tableauSlotCount time S := by
  have hrow := row.isLt
  unfold tableauSlotCount
  omega

/-- Every scratch address is inside the finite allocation, provided it lies
within its transition's reserved width. -/
theorem tableauScratch_lt_slots {time S : ℕ} (t : Fin time) {i : ℕ} (hi : i < S) :
    tableauScratchBase S t + i < tableauSlotCount time S := by
  have hnext : (t.val + 1) * S ≤ time * S := Nat.mul_le_mul_right S (Nat.succ_le_of_lt t.isLt)
  rw [Nat.add_mul, Nat.one_mul] at hnext
  unfold tableauScratchBase tableauSlotCount
  omega

/-- Distinct transition/offset coordinates have distinct scratch addresses. -/
theorem tableauScratch_injective {time S : ℕ} (t u : Fin time) {i j : ℕ}
    (hi : i < S) (hj : j < S) :
    tableauScratchBase S t + i = tableauScratchBase S u + j ↔ t = u ∧ i = j := by
  constructor
  · intro h
    have he : t.val * S + i = u.val * S + j := by
      unfold tableauScratchBase at h
      omega
    have hq := congrArg (fun n => n / S) he
    rw [scratch_quotient t hi, scratch_quotient u hj] at hq
    have hr := congrArg (fun n => n % S) he
    rw [scratch_remainder t hi, scratch_remainder u hj] at hr
    exact ⟨Fin.ext hq, hr⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every primary row is disjoint from every scratch address. -/
theorem tableauRow_ne_scratch {time S : ℕ} (row : Fin (time + 1)) (t : Fin time) (i : ℕ) :
    row.val ≠ tableauScratchBase S t + i := by
  have hr := row.isLt
  unfold tableauScratchBase
  omega

/-- Reducing arbitrary indices to the finite allocation preserves original
rows; this is the extension used by the formula's natural-number slot API. -/
theorem tableauStore_mod_row {α : Type*} {time : ℕ}
    (rows : Fin (time + 1) → α) (witness : Fin time → List α) (S : ℕ)
    (row : Fin (time + 1)) :
    tableauStore rows witness S (row.val % tableauSlotCount time S) = rows row := by
  rw [Nat.mod_eq_of_lt (tableauRow_lt_slots row)]
  exact tableauStore_row rows witness S row

/-- Reducing to the finite allocation also preserves every stored witness.
Together with the row theorem this supplies all compiler completeness slots. -/
theorem tableauStore_mod_stores {α : Type*} {time : ℕ}
    (rows : Fin (time + 1) → α) (witness : Fin time → List α) (S : ℕ)
    (width : ∀ t, (witness t).length ≤ S) (t : Fin time) :
    Stores (fun n => tableauStore rows witness S (n % tableauSlotCount time S))
      (tableauScratchBase S t) (witness t) := by
  intro i hi
  change tableauStore rows witness S ((tableauScratchBase S t + i) % tableauSlotCount time S) = _
  rw [Nat.mod_eq_of_lt (tableauScratch_lt_slots t (hi.trans_le (width t)))]
  exact tableauStore_stores rows witness S width t i hi

end Complexity.Reduction

#print axioms Complexity.Reduction.tableauStore_stores
#print axioms Complexity.Reduction.tableauStore_property
#print axioms Complexity.Reduction.tableauScratch_injective
#print axioms Complexity.Reduction.tableauStore_mod_stores
