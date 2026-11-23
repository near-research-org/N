import FTNRealSliceData

/-! Closed connection between the core's finite birth recurrence and the data
used by the current continuation criterion. The Mellin operation remains
explicit backend mathematics; no native transform notation is introduced.
The step extension below retains completed-turn counts, not an unproved
continuous interpolation of the discrete tally. -/
namespace FTNBirthSource
open FTNNative FTNInverseExtensionAudit Finset
open scoped FTNSurfaceSyntax

/-- Before any prime is included, each counted position contributes one. -/
theorem tally_empty (n : ℕ) : N.tally ∅ n = (n : ℤ) := by
  simp [N.tally, N.classArrow]

/-- The empty state and the existing next-birth update uniquely determine
all finite prime-set readings, at every finite reach. -/
theorem recurrence_unique (T : Finset ℕ → ℕ → ℤ)
    (h0 : ∀ n, T ∅ n = (n : ℤ))
    (hstep : ∀ S p, (∀ q ∈ S, q.Prime) → p.Prime → p ∉ S → ∀ n,
      T (insert p S) n = T S n - 2 * T S (n / p) + T S (n / p ^ 2)) :
    ∀ S, (∀ p ∈ S, p.Prime) → ∀ n, T S n = N.tally S n := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _ n
      rw [h0, tally_empty]
  | @insert p S hp ih =>
      intro hS n
      have hs : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hprime : p.Prime := hS p (mem_insert_self p S)
      rw [hstep S p hs hprime hp n, N.birth_update hs hprime hp,
        ih hs n, ih hs (n / p), ih hs (n / p ^ 2)]

/-- Historical numeric encoding of a tally. This does not establish that
the tally is the user's continuous integral or approve it as surface syntax. -/
noncomputable def birthDistance (S : Finset ℕ) (n : ℕ) : Expression :=
  ε^(((N.tally S n : ℤ) : ℝ)·τ)

/-- Backend numerical re-expression of the finite birth equation.
Its displayed subtraction and tally-to-distance encoding are not approved.
The factor 2 is numerical scaling, not multiplication of two variable
coefficients. The three readings still use natural-number reach. -/
theorem birth_distance_step {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hnew : p ∉ S) (n : ℕ) :
    DistanceEq (birthDistance (insert p S) n)
      (ε^(((birthDistance S n).epsilonAmount -
        2 * (birthDistance S (n / p)).epsilonAmount +
        (birthDistance S (n / p ^ 2)).epsilonAmount)·τ)) := by
  simp only [DistanceEq, birthDistance, epsilon_amount]
  rw [N.birth_update hS hp hnew]
  push_cast
  rfl

/-- A fixed finite reach needs only the births up to that reach. This proof
uses the current FTN core rather than importing the historical N module. -/
theorem saturated_tally (n : ℕ) : N.tally (N.bornBy n) n = N.walk n := by
  unfold N.tally N.walk
  apply sum_congr rfl
  intro k hk
  have hk1 := (mem_Icc.mp hk).1
  have hkn := (mem_Icc.mp hk).2
  have hk0 : k ≠ 0 := by omega
  have subk : k.primeFactors ⊆ N.bornBy k := by
    intro p hp
    obtain ⟨hpp, hpk, _⟩ := Nat.mem_primeFactors.mp hp
    exact N.mem_bornBy.mpr ⟨Nat.le_of_dvd (by omega) hpk, hpp⟩
  have subn : k.primeFactors ⊆ N.bornBy n := by
    intro p hp
    obtain ⟨hpk, hpp⟩ := N.mem_bornBy.mp (subk hp)
    exact N.mem_bornBy.mpr ⟨hpk.trans hkn, hpp⟩
  rw [N.spin_eq_classArrow,
    N.classArrow_eq_prod_primeFactors (fun _ hp => (N.mem_bornBy.mp hp).2) hk0 subn,
    N.classArrow_eq_prod_primeFactors (fun _ hp => (N.mem_bornBy.mp hp).2) hk0 subk]

theorem saturated_distance (n : ℕ) :
    DistanceEq (birthDistance (N.bornBy n) n) (ruleDistance n) := by
  simp only [DistanceEq, birthDistance, epsilon_amount, ruleDistance_eq_walk,
    saturated_tally]

/-- The explicitly held reading at a real input. No continuity or ordinary
time derivative is inferred from this definition. -/
noncomputable def heldBirth (S : Finset ℕ) (t : ℝ) : ℤ := N.tally S ⌊t⌋₊

theorem held_birth_step {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hnew : p ∉ S) (t : ℝ) :
    heldBirth (insert p S) t = heldBirth S t -
      2 * heldBirth S (t / p) + heldBirth S ((t / p) / p) := by
  simp only [heldBirth, Nat.floor_div_natCast, Nat.div_div_eq_div_mul, ← pow_two]
  exact N.birth_update hS hp hnew ⌊t⌋₊

/-- The exact input data of the saved transform is produced by finite birth
updates at each requested reach. This is not an infinite prime product. -/
theorem transform_eq_birth_source (s : ℂ) :
    nativeTransform s = s * mellin
      (fun t : ℝ => ((N.tally (N.bornBy ⌊t⌋₊) ⌊t⌋₊ : ℤ) : ℂ)) (-s) := by
  unfold nativeTransform
  congr 1
  congr 1
  funext t
  rw [ruleDistance_eq_walk, saturated_tally]
  norm_cast

/-- Any finite-read construction satisfying precisely the existing birth
recurrence supplies the same transform data; it cannot be chosen arbitrarily. -/
theorem transform_eq_any_birth_recurrence (T : Finset ℕ → ℕ → ℤ)
    (h0 : ∀ n, T ∅ n = (n : ℤ))
    (hstep : ∀ S p, (∀ q ∈ S, q.Prime) → p.Prime → p ∉ S → ∀ n,
      T (insert p S) n = T S n - 2 * T S (n / p) + T S (n / p ^ 2))
    (s : ℂ) :
    nativeTransform s = s * mellin
      (fun t : ℝ => ((T (N.bornBy ⌊t⌋₊) ⌊t⌋₊ : ℤ) : ℂ)) (-s) := by
  rw [transform_eq_birth_source]
  congr 1
  congr 1
  funext t
  rw [recurrence_unique T h0 hstep (N.bornBy ⌊t⌋₊)
    (fun _ hp => (N.mem_bornBy.mp hp).2)]

/-- Review-only spelling with names for the four actual readings. No new
operator is installed; this presentation was not accepted. -/
theorem named_birth_step {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hnew : p ∉ S) (n : ℕ)
    (a b c d : ℝ)
    (ha : (birthDistance S n).epsilonAmount = a)
    (hb : (birthDistance S (n / p)).epsilonAmount = b)
    (hc : (birthDistance S (n / p ^ 2)).epsilonAmount = c)
    (hd : (birthDistance (insert p S) n).epsilonAmount = d) :
    DistanceEq (ε^(d·τ)) (ε^((a - 2b + c)·τ)) := by
  have h := birth_distance_step hS hp hnew n
  simpa only [DistanceEq, epsilon_amount, ha, hb, hc, hd] using h

noncomputable def birthTransform (T : Finset ℕ → ℕ → ℤ) (s : ℂ) : ℂ :=
  s * mellin (fun t : ℝ => ((T (N.bornBy ⌊t⌋₊) ⌊t⌋₊ : ℤ) : ℂ)) (-s)

def BirthSliceData (T : Finset ℕ → ℕ → ℤ) (G : FTNTwoInputPreview.Field) : Prop :=
  ∀ x : ℝ, x ∈ Set.Ioo 2 3 →
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).1 (ε^(((birthTransform T x).re)·τ)) ∧
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).2 (ε^(0·τ))

/-- The full RH criterion with initial data generated by the finite birth
recurrence. The remaining transform and continuation interpretation are not
hidden: mellin and the backend domain still occur in the definitions. -/
theorem RH_iff_birth_source_continuation (T : Finset ℕ → ℕ → ℤ)
    (h0 : ∀ n, T ∅ n = (n : ℤ))
    (hstep : ∀ S p, (∀ q ∈ S, q.Prime) → p.Prime → p ∉ S → ∀ n,
      T (insert p S) n = T S n - 2 * T S (n / p) + T S (n / p ^ 2)) :
    RiemannHypothesis ↔ ∃ G : FTNTwoInputPreview.Field,
      FTNTwoInputPreview.RespectsDistance G ∧ BirthSliceData T G ∧
      ∀ z ∈ FTNContinuationPDEAudit.continuationDomain,
        DifferentiableAt ℝ (FTNTwoInputPreview.readField G) z ∧
        FTNCRRateTable.RateTable (fderiv ℝ (FTNTwoInputPreview.readField G) z) := by
  have he : birthTransform T = nativeTransform := by
    funext z
    exact (transform_eq_any_birth_recurrence T h0 hstep z).symm
  simpa only [BirthSliceData, he, FTNRealSliceData.RealSliceData] using
    FTNRealSliceData.RH_iff_native_real_slice

/-- Specialization to the actual core: no birth-law premise is left open. -/
theorem RH_iff_core_birth_continuation :
    RiemannHypothesis ↔ ∃ G : FTNTwoInputPreview.Field,
      FTNTwoInputPreview.RespectsDistance G ∧ BirthSliceData N.tally G ∧
      ∀ z ∈ FTNContinuationPDEAudit.continuationDomain,
        DifferentiableAt ℝ (FTNTwoInputPreview.readField G) z ∧
        FTNCRRateTable.RateTable (fderiv ℝ (FTNTwoInputPreview.readField G) z) :=
  RH_iff_birth_source_continuation N.tally tally_empty
    (fun _ _ hS hp hnew n => N.birth_update hS hp hnew n)

end FTNBirthSource
#print axioms FTNBirthSource.recurrence_unique
#print axioms FTNBirthSource.birth_distance_step
#print axioms FTNBirthSource.held_birth_step
#print axioms FTNBirthSource.transform_eq_any_birth_recurrence

#print axioms FTNBirthSource.named_birth_step
#print axioms FTNBirthSource.RH_iff_birth_source_continuation

#print axioms FTNBirthSource.RH_iff_core_birth_continuation
