import SharedTimeIntegral

/-!
An explicit expression for the existing integral in terms of the prime-spin positions.
The observation rule is exactly N.arrow and N.spin from FTN.lean. It is not a
replacement evolution law. The observed source is not itself a continuous spin.
-/
namespace N

/-- Expand the existing observation rule using only prime-spin positions.
The integer n is fixed by the source convention already used by spinAt. -/
noncomputable def sourceFromSpins (t : ℝ) : ℝ := by
  classical
  let n := ⌊t⌋₊ + 1
  exact ∏ p ∈ births n,
    if (spin' p (n : ℝ)) = 1 then
      if (spin' p ((n : ℝ) / p)) = 1 then 0 else -1
    else 1

/-- No composite index in the product is being treated as an additional spin. -/
theorem sourceFromSpins_indices_prime (t : ℝ) {p : ℕ}
    (hp : p ∈ births (⌊t⌋₊ + 1)) : p.Prime := (mem_births.mp hp).2

/-- The displayed source is exactly the existing FTN-derived reading. -/
theorem sourceFromSpins_eq (t : ℝ) : sourceFromSpins t = spinAt t := by
  classical
  unfold sourceFromSpins spinAt spin
  push_cast
  apply Finset.prod_congr rfl
  intro p hp
  unfold arrow Home spin'
  split_ifs <;> norm_num

/-- Its continuous-time primitive is exactly the existing accumulated quantity. -/
theorem integral_sourceFromSpins (t : ℝ) : integral sourceFromSpins t = force t := by
  simp_rw [show sourceFromSpins = spinAt by funext x; exact sourceFromSpins_eq x]
  rfl

/-- The corrected one-time pair integral, with the observation source fully specified. -/
noncomputable def pairIntegralFromSpins (t : ℝ) : ℝ :=
  integral (fun x => 2 * integral sourceFromSpins x * sourceFromSpins x) t

/-- The formula is derived using the product rule; it does not drop the accumulated factor. -/
theorem pairIntegralFromSpins_eq {t : ℝ} (ht : 0 ≤ t) :
    pairIntegralFromSpins t = force t ^ 2 := by
  unfold pairIntegralFromSpins
  simp_rw [integral_sourceFromSpins, sourceFromSpins_eq]
  exact integral_force_product ht

/-- Exact connection to the already-proved RH bridge at every original argument. -/
theorem pairProjection_eq_primeSpinIntegral (t : ℕ) :
    pairProjection t = pairIntegralFromSpins t := by
  rw [pairIntegralFromSpins_eq (Nat.cast_nonneg t), force_nat, pairProjection_eq]

end N
#print axioms N.sourceFromSpins_eq
#print axioms N.pairProjection_eq_primeSpinIntegral
