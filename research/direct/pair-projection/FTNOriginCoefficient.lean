import FTNShortCycles
import FTNSurfaceSyntax

/-!
An independent calculation of the remaining coefficient from origin conditions.
The definitions below do not use projections, cosines, spin readings, or a
product of complex positions. The equality to the old remainder is a theorem.
The finite sets index returns of the single epsilon clock, not extra clocks.
Prime components use the confirmed turn convention. The repeated-origin tests
are not labelled simultaneous composition. Counting operations here are backend
calculations, not new FTN surface syntax or a proposed continuous integral.
-/

namespace FTNNative
open Finset
open scoped symmDiff

/-- All primes at the origin at this recorded epsilon return. -/
noncomputable def primesAtOrigin (n : ℕ) : Finset ℕ := by
  classical
  exact (N.births n).filter fun p =>
    ∃ hp : p.Prime, ((ε ^ ((n : ℝ) * τ)).atPrime ⟨p, hp⟩).atOrigin

theorem primesAtOrigin_eq_homeBalls (n : ℕ) : primesAtOrigin n = N.homeBalls n := by
  classical
  ext p
  simp only [primesAtOrigin, N.homeBalls, mem_filter, Expression.atOrigin, component_position]
  constructor
  case mp =>
    rintro ⟨hp, ⟨hprime, horigin⟩⟩
    exact ⟨hp, horigin⟩
  case mpr =>
    rintro ⟨hp, horigin⟩
    exact ⟨hp, (N.mem_births.mp hp).2, horigin⟩

theorem primesAtOrigin_eq_primeFactors (n : ℕ) :
    primesAtOrigin n = n.primeFactors := by
  rw [primesAtOrigin_eq_homeBalls, N.homeBalls_eq]

/-- At positive returns the finite representation omits no prime at the origin. -/
theorem mem_primesAtOrigin (p : PrimeBase) {n : ℕ} (hn : 1 ≤ n) :
    p.val ∈ primesAtOrigin n ↔ ((ε ^ ((n : ℝ) * τ)).atPrime p).atOrigin := by
  rw [primesAtOrigin_eq_primeFactors, component_origin_at_tick]
  simp [Nat.mem_primeFactors, p.property, Nat.ne_zero_of_lt hn]

/-- The two origin tests in the existing rule. They are evaluations at two
related epsilon amounts, not a simultaneous meeting or an integral. -/
def repeatedOrigin (n : ℕ) : Prop :=
  ∃ p : PrimeBase, ((ε ^ ((n : ℝ) * τ)).atPrime p).atOrigin ∧
    ((ε ^ (((n : ℝ) / (p.val : ℝ)) * τ)).atPrime p).atOrigin

theorem repeatedOrigin_iff (n : ℕ) : repeatedOrigin n ↔ ¬ Squarefree n := by
  have hp (p : PrimeBase) :
      (((ε ^ ((n : ℝ) * τ)).atPrime p).atOrigin ∧
        ((ε ^ (((n : ℝ) / (p.val : ℝ)) * τ)).atPrime p).atOrigin) ↔ p.val ^ 2 ∣ n := by
    simp only [Expression.atOrigin, component_position]
    change (N.Home p.val (n : ℝ) ∧ N.Home p.val ((n : ℝ) / p.val)) ↔ _
    rw [N.home_iff p.property.pos, N.home_lap_iff p.property.pos]
    exact and_iff_right_of_imp (fun h => (dvd_pow_self p.val two_ne_zero).trans h)
  simp only [repeatedOrigin, hp]
  rw [Nat.squarefree_iff_prime_squarefree]
  push Not
  constructor
  case mp =>
    rintro ⟨p, hp⟩
    exact ⟨p.val, p.property, by simpa only [pow_two] using hp⟩
  case mpr =>
    rintro ⟨p, hprime, hp⟩
    exact ⟨⟨p, hprime⟩, by simpa only [pow_two] using hp⟩

/-- Retained returns calculated from correctly normalized origin tests. -/
noncomputable def originReturns (T : ℕ) : Finset ℕ := by
  classical
  exact (Icc (T / 2 + 1) T).filter fun n =>
    ¬ ((ε ^ ((n : ℝ) * τ)).atPrime ⟨2, Nat.prime_two⟩).atOrigin ∧
      ¬ repeatedOrigin n

theorem originReturns_eq (T : ℕ) : originReturns T = N.projectionWindow T := by
  classical
  ext n
  simp [originReturns, N.projectionWindow, component_origin_at_tick, repeatedOrigin_iff]

/-- Primes meeting the origin in exactly one of the two recorded configurations. -/
noncomputable def unmatchedOrigins (n m : ℕ) : Finset ℕ :=
  primesAtOrigin n ∆ primesAtOrigin m

theorem unmatchedOrigins_eq (n m : ℕ) :
    unmatchedOrigins n m = N.exclusivePrimes n m := by
  simp only [unmatchedOrigins, primesAtOrigin_eq_primeFactors, N.exclusivePrimes]

/-- The common return period is defined by origin synchronization, using lcm. -/
noncomputable def unmatchedReturnPeriod (n m : ℕ) : ℕ :=
  (unmatchedOrigins n m).lcm id

theorem unmatchedReturnPeriod_eq (n m : ℕ) :
    unmatchedReturnPeriod n m = N.exclusivePeriod n m := by
  rw [unmatchedReturnPeriod, unmatchedOrigins_eq, ← N.exclusivePeriod_primeFactors]
  exact N.squarefree_lcm_primeFactors _ (N.exclusivePeriod_squarefree n m)

/-- The unchanged core reverses sign once for each simple origin meeting.
This is derived directly from its local origin rule, not from projections. -/
theorem core_sign_from_origins {n : ℕ} (hs : Squarefree n) :
    N.spin n = (-1 : ℤ) ^ (primesAtOrigin n).card := by
  classical
  rw [primesAtOrigin_eq_homeBalls]
  have hsub : N.homeBalls n ⊆ N.births n := filter_subset _ _
  have hreduce : N.spin n = ∏ p ∈ N.homeBalls n, N.arrow p n := by
    unfold N.spin
    symm
    apply Finset.prod_subset hsub
    intro p hp hn
    have hno : ¬ N.Home p (n : ℝ) := by
      intro h
      exact hn (mem_filter.mpr ⟨hp, h⟩)
    simp [N.arrow, hno]
  rw [hreduce]
  have hsign : ∀ p ∈ N.homeBalls n, N.arrow p n = -1 := by
    intro p hp
    obtain ⟨hborn, hhome⟩ := mem_filter.mp hp
    have hprime := (N.mem_births.mp hborn).2
    have hno : ¬ N.Home p ((n : ℝ) / p) := by
      rw [N.home_lap_iff hprime.pos]
      intro hd
      have hu := hs p (by simpa only [pow_two] using hd)
      exact hprime.ne_one (Nat.isUnit_iff.mp hu)
    simp [N.arrow, hhome, hno]
  rw [Finset.prod_congr rfl hsign, Finset.prod_const]

theorem residual_sign_from_origins (n m : ℕ) :
    N.spin (N.exclusivePeriod n m) = (-1 : ℤ) ^ (unmatchedOrigins n m).card := by
  rw [core_sign_from_origins (N.exclusivePeriod_squarefree n m),
    primesAtOrigin_eq_primeFactors, N.exclusivePeriod_primeFactors, unmatchedOrigins_eq]

noncomputable def longOriginPairs (K T : ℕ) : Finset (Σ _ : ℕ, ℕ) := by
  classical
  exact ((originReturns T).sigma fun n => (originReturns T).erase n).filter fun pair =>
    K ≤ unmatchedReturnPeriod pair.1 pair.2

theorem longOriginPairs_eq (K T : ℕ) :
    longOriginPairs K T = (N.residualPairs T).filter fun pair =>
      K ≤ N.exclusivePeriod pair.1 pair.2 := by
  simp only [longOriginPairs, originReturns_eq, unmatchedReturnPeriod_eq, N.residualPairs]

noncomputable def positiveOriginPairs (K T : ℕ) : Finset (Σ _ : ℕ, ℕ) := by
  classical
  exact (longOriginPairs K T).filter fun pair => Even (unmatchedOrigins pair.1 pair.2).card

noncomputable def negativeOriginPairs (K T : ℕ) : Finset (Σ _ : ℕ, ℕ) := by
  classical
  exact (longOriginPairs K T).filter fun pair => ¬ Even (unmatchedOrigins pair.1 pair.2).card

/-- The coefficient is the signed difference of the two origin-pattern counts.
Neither the old remainder nor a projection is used to define it. -/
noncomputable def originCoefficient (K T : ℕ) : ℝ :=
  ((positiveOriginPairs K T).card : ℝ) - (negativeOriginPairs K T).card

/-- Each retained configuration contributes the sign fixed by the origin rule. -/
theorem originCoefficient_eq_sum (K T : ℕ) :
    originCoefficient K T =
      ∑ pair ∈ longOriginPairs K T,
        (N.spin (N.exclusivePeriod pair.1 pair.2) : ℝ) := by
  classical
  simp_rw [residual_sign_from_origins, Int.cast_pow, Int.cast_neg, Int.cast_one,
    neg_one_pow_eq_ite]
  rw [Finset.sum_ite]
  simp [originCoefficient, positiveOriginPairs, negativeOriginPairs, sub_eq_add_neg]

/-- Grouping by return period does not change the contribution of the pairs. -/
theorem largeCycleRemainder_eq_long_sum (K T : ℕ) :
    N.largeCycleRemainder K T =
      ∑ pair ∈ (N.residualPairs T).filter
        (fun pair => K ≤ N.exclusivePeriod pair.1 pair.2),
        (N.spin (N.exclusivePeriod pair.1 pair.2) : ℝ) := by
  classical
  have hset : N.residualPeriods T \ range K =
      (N.residualPeriods T).filter (fun r => K ≤ r) := by
    ext r
    simp
  unfold N.largeCycleRemainder
  rw [hset, Finset.sum_filter, Finset.sum_filter]
  have h := Finset.sum_comp (s := N.residualPairs T)
    (fun r => if K ≤ r then (N.spin r : ℝ) else 0)
    (fun pair => N.exclusivePeriod pair.1 pair.2)
  simpa only [N.residualPeriods, N.periodMultiplicity, nsmul_eq_mul,
    mul_ite, mul_zero] using h.symm

/-- The coefficient calculated from origin conditions is exactly the remaining
coefficient in the RH argument. This adds no assumption to that argument. -/
theorem originCoefficient_eq_remainder (K T : ℕ) :
    originCoefficient K T = N.largeCycleRemainder K T := by
  rw [originCoefficient_eq_sum, longOriginPairs_eq, largeCycleRemainder_eq_long_sum]

end FTNNative

#print axioms FTNNative.mem_primesAtOrigin
#print axioms FTNNative.repeatedOrigin_iff
#print axioms FTNNative.originReturns_eq
#print axioms FTNNative.unmatchedReturnPeriod_eq
#print axioms FTNNative.core_sign_from_origins
#print axioms FTNNative.residual_sign_from_origins
#print axioms FTNNative.originCoefficient_eq_remainder
