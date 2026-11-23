import ComplexityReductionBoolean

/-! Explicit finite control tables in the original SAT syntax. The tables range
only over the finite control/symbol alphabet of a fixed machine. Their formulas
and encoding bounds are constructive; they do not enumerate bounded tapes. -/
namespace Complexity.Reduction

theorem eval_oneHot_ofFn {n : ℕ} (a : ℕ → Bool) (p : Fin n → ℕ) :
    (oneHot (List.ofFn p)).eval a = true ↔ ∃! i, a (p i) = true := by
  rw [eval_oneHot]
  have hm : List.ofFn p = (List.ofFn (fun i : Fin n => i)).map p := by simp [Function.comp_def]
  rw [hm, List.countP_map]
  simp only [Function.comp_def]
  have hn : (List.ofFn (fun i : Fin n => i)).Nodup :=
    List.nodup_ofFn.mpr (fun _ _ h => h)
  have hu : (List.ofFn (fun i : Fin n => i)).toFinset = Finset.univ := by
    ext i
    simp
  have hc := hn.card_eq_countP (P := fun i => a (p i) = true)
  simp only [hu, Bool.decide_eq_true] at hc
  rw [← hc]
  simp only [Finset.card_eq_one_iff_existsUnique, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- A finite signal specifies exactly which one-hot bit is true. -/
def Selects {n : ℕ} (a : ℕ → Bool) (p : Fin n → ℕ) (i : Fin n) : Prop :=
  ∀ k, a (p k) = decide (k = i)

theorem selects_iff {n : ℕ} (a : ℕ → Bool) (p : Fin n → ℕ) (i : Fin n) :
    Selects a p i ↔ a (p i) = true ∧ ∀ k, a (p k) = true → k = i := by
  constructor
  · intro h
    refine ⟨by simpa [Selects] using h i, ?_⟩
    intro k hk
    simpa [h k] using hk
  · rintro ⟨hi, h⟩ k
    by_cases hk : k = i
    · subst k; simpa using hi
    · have hh : a (p k) = false := by
        cases hv : a (p k)
        · rfl
        · exact False.elim (hk (h k hv))
      simp [hk, hh]

theorem eval_oneHot_iff_selects {n : ℕ} (a : ℕ → Bool) (p : Fin n → ℕ) :
    (oneHot (List.ofFn p)).eval a = true ↔ ∃ i, Selects a p i := by
  rw [eval_oneHot_ofFn]
  constructor
  · rintro ⟨i, hi, hu⟩
    exact ⟨i, (selects_iff a p i).mpr ⟨hi, hu⟩⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (selects_iff a p i).mp hi⟩

/-- A listed accepted pair contributes a conjunction of its selected bits. -/
def pairEntry {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ)
    (R : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) : Formula :=
  if R i j then .conj (.var (p i)) (.var (q j)) else bottom

/-- Concrete finite truth table, usable for register and symbol transitions. -/
def pairTable {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ)
    (R : Fin m → Fin n → Bool) : Formula :=
  anyFin (fun i => anyFin (fun j => pairEntry p q R i j))

theorem eval_pairEntry {m n : ℕ} (a : ℕ → Bool)
    (p : Fin m → ℕ) (q : Fin n → ℕ) (R : Fin m → Fin n → Bool)
    (i : Fin m) (j : Fin n) :
    (pairEntry p q R i j).eval a = true ↔
      R i j = true ∧ a (p i) = true ∧ a (q j) = true := by
  cases h : R i j <;> simp [pairEntry, h, Formula.eval]

theorem eval_pairTable {m n : ℕ} (a : ℕ → Bool)
    (p : Fin m → ℕ) (q : Fin n → ℕ) (R : Fin m → Fin n → Bool) :
    (pairTable p q R).eval a = true ↔
      ∃ i j, R i j = true ∧ a (p i) = true ∧ a (q j) = true := by
  simp [pairTable, eval_anyFin, eval_pairEntry]

theorem eval_pairTable_selected {m n : ℕ} (a : ℕ → Bool)
    (p : Fin m → ℕ) (q : Fin n → ℕ) (R : Fin m → Fin n → Bool)
    (i : Fin m) (j : Fin n) (hp : Selects a p i) (hq : Selects a q j) :
    (pairTable p q R).eval a = true ↔ R i j = true := by
  rw [eval_pairTable]
  constructor
  · rintro ⟨i', j', hR, hi, hj⟩
    have hpi := ((selects_iff a p i).mp hp).2 i' hi
    have hqj := ((selects_iff a q j).mp hq).2 j' hj
    simpa [hpi, hqj] using hR
  · intro hR
    exact ⟨i, j, hR, ((selects_iff a p i).mp hp).1,
      ((selects_iff a q j).mp hq).1⟩

/-- The complete gate includes validity of its two finite signals. -/
def pairGate {m n : ℕ} (p : Fin m → ℕ) (q : Fin n → ℕ)
    (R : Fin m → Fin n → Bool) : Formula :=
  .conj (oneHot (List.ofFn p))
    (.conj (oneHot (List.ofFn q)) (pairTable p q R))

theorem eval_pairGate {m n : ℕ} (a : ℕ → Bool)
    (p : Fin m → ℕ) (q : Fin n → ℕ) (R : Fin m → Fin n → Bool) :
    (pairGate p q R).eval a = true ↔
      ∃ i j, Selects a p i ∧ Selects a q j ∧ R i j = true := by
  simp only [pairGate, Formula.eval, Bool.and_eq_true, eval_oneHot_iff_selects]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨⟨j, hj⟩, hR⟩⟩
    exact ⟨i, j, hi, hj, (eval_pairTable_selected a p q R i j hi hj).mp hR⟩
  · rintro ⟨i, j, hi, hj, hR⟩
    exact ⟨⟨i, hi⟩, ⟨⟨j, hj⟩,
      (eval_pairTable_selected a p q R i j hi hj).mpr hR⟩⟩

theorem pairEntry_encoded_bound {m n : ℕ}
    (p : Fin m → ℕ) (q : Fin n → ℕ) (R : Fin m → Fin n → Bool)
    (V : ℕ) (hp : ∀ i, p i ≤ V) (hq : ∀ j, q j ≤ V)
    (i : Fin m) (j : Fin n) :
    (pairEntry p q R i j).encode.length ≤ 2 * V + 10 := by
  cases h : R i j
  · simp [pairEntry, h]
  · simp [pairEntry, h, Formula.encode]
    have hh := hp i
    have hh' := hq j
    omega

theorem pairTable_encoded_bound {m n : ℕ}
    (p : Fin m → ℕ) (q : Fin n → ℕ) (R : Fin m → Fin n → Bool)
    (V : ℕ) (hp : ∀ i, p i ≤ V) (hq : ∀ j, q j ≤ V) :
    (pairTable p q R).encode.length ≤ m * (n * (2 * V + 12) + 12) + 10 := by
  exact anyFin_encoded_bound _ _ (fun i => anyFin_encoded_bound _ _
    (fun j => pairEntry_encoded_bound p q R V hp hq i j))

theorem pairGate_encoded_bound {m n : ℕ}
    (p : Fin m → ℕ) (q : Fin n → ℕ) (R : Fin m → Fin n → Bool)
    (V : ℕ) (hp : ∀ i, p i ≤ V) (hq : ∀ j, q j ≤ V) :
    (pairGate p q R).encode.length ≤
      ((m + 1)^2 + (n + 1)^2) * (V + 15) +
        m * (n * (2 * V + 12) + 12) + 14 := by
  have h1 := oneHot_encoded_bound (List.ofFn p) V (by simpa using hp)
  have h2 := oneHot_encoded_bound (List.ofFn q) V (by simpa using hq)
  have h3 := pairTable_encoded_bound p q R V hp hq
  simp only [List.length_ofFn] at h1 h2
  simp only [pairGate, Formula.encode, List.length_append, List.length_cons, List.length_nil]
  nlinarith

/-- A three-signal table directly expresses read/peek transitions: old control,
observed symbol, and new control. The alphabet sizes are fixed by the machine. -/
def tripleTable {l m n : ℕ} (p : Fin l → ℕ) (q : Fin m → ℕ) (r : Fin n → ℕ)
    (R : Fin l → Fin m → Fin n → Bool) : Formula :=
  anyFin (fun i => .conj (.var (p i)) (pairTable q r (R i)))

theorem eval_tripleTable {l m n : ℕ} (a : ℕ → Bool)
    (p : Fin l → ℕ) (q : Fin m → ℕ) (r : Fin n → ℕ)
    (R : Fin l → Fin m → Fin n → Bool) :
    (tripleTable p q r R).eval a = true ↔
      ∃ i j k, a (p i) = true ∧ R i j k = true ∧
        a (q j) = true ∧ a (r k) = true := by
  simp only [tripleTable, eval_anyFin, Formula.eval, Bool.and_eq_true, eval_pairTable]
  constructor
  · rintro ⟨i, hi, j, k, hR, hj, hk⟩
    exact ⟨i, j, k, hi, hR, hj, hk⟩
  · rintro ⟨i, j, k, hi, hR, hj, hk⟩
    exact ⟨i, hi, j, k, hR, hj, hk⟩

theorem eval_tripleTable_selected {l m n : ℕ} (a : ℕ → Bool)
    (p : Fin l → ℕ) (q : Fin m → ℕ) (r : Fin n → ℕ)
    (R : Fin l → Fin m → Fin n → Bool) (i : Fin l) (j : Fin m) (k : Fin n)
    (hp : Selects a p i) (hq : Selects a q j) (hr : Selects a r k) :
    (tripleTable p q r R).eval a = true ↔ R i j k = true := by
  simp only [tripleTable, eval_anyFin, Formula.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨i', hi', hR⟩
    have hii := ((selects_iff a p i).mp hp).2 i' hi'
    subst i'
    exact (eval_pairTable_selected a q r (R i) j k hq hr).mp hR
  · intro hR
    exact ⟨i, ((selects_iff a p i).mp hp).1,
      (eval_pairTable_selected a q r (R i) j k hq hr).mpr hR⟩

theorem tripleTable_encoded_bound {l m n : ℕ}
    (p : Fin l → ℕ) (q : Fin m → ℕ) (r : Fin n → ℕ)
    (R : Fin l → Fin m → Fin n → Bool) (V : ℕ)
    (hp : ∀ i, p i ≤ V) (hq : ∀ j, q j ≤ V) (hr : ∀ k, r k ≤ V) :
    (tripleTable p q r R).encode.length ≤
      l * (m * (n * (2 * V + 12) + 12) + V + 17) + 10 := by
  apply anyFin_encoded_bound
  intro i
  have ht := pairTable_encoded_bound q r (R i) V hq hr
  have hi := hp i
  simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

end Complexity.Reduction

#print axioms Complexity.Reduction.eval_oneHot_ofFn
#print axioms Complexity.Reduction.eval_pairGate
#print axioms Complexity.Reduction.pairGate_encoded_bound

#print axioms Complexity.Reduction.eval_tripleTable_selected
#print axioms Complexity.Reduction.tripleTable_encoded_bound
