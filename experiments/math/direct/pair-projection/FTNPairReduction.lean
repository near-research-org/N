import FTNReturnStructure

/-!
Remove the common prime constituents of each residual pair exactly. The
resulting period is the return cycle of the primes present on only one side.
The correlation identity is about the existing finite projection sum; the
native origin statement is proved separately. Neither identifies a scalar
projection with origin-meeting or defines a new angular integral.
-/

namespace N
open Finset
open scoped symmDiff

noncomputable def exclusivePrimes (n m : ℕ) : Finset ℕ :=
  n.primeFactors ∆ m.primeFactors

noncomputable def exclusivePeriod (n m : ℕ) : ℕ :=
  ∏ p ∈ exclusivePrimes n m, p

theorem exclusivePrimes_prime {n m p : ℕ} (hp : p ∈ exclusivePrimes n m) :
    p.Prime := by
  rcases Finset.mem_symmDiff.mp hp with h | h
  · exact (Nat.mem_primeFactors.mp h.1).1
  · exact (Nat.mem_primeFactors.mp h.1).1

private theorem prime_product_squarefree (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
  rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_prime S hS]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  rw [ArithmeticFunction.moebius_apply_prime (hS p hp)]
  norm_num

private theorem prime_product_spin (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    spin (∏ p ∈ S, p) = ∏ _p ∈ S, (-1 : ℤ) := by
  rw [spin_eq_moebius _ (Finset.prod_pos (fun p hp => (hS p hp).pos))]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_prod_of_prime S hS]
  exact Finset.prod_congr rfl (fun p hp =>
    ArithmeticFunction.moebius_apply_prime (hS p hp))

private theorem squarefree_spin (n : ℕ) (hn : Squarefree n) :
    spin n = ∏ _p ∈ n.primeFactors, (-1 : ℤ) := by
  have h := prime_product_spin n.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  simpa only [Nat.prod_primeFactors_of_squarefree hn] using h

private theorem neg_one_products_cancel (S T : Finset ℕ) :
    (∏ _p ∈ S, (-1 : ℤ)) * (∏ _p ∈ T, (-1 : ℤ)) =
      ∏ _p ∈ S ∆ T, (-1 : ℤ) := by
  have hs := Finset.prod_inter_mul_prod_sdiff S T (fun _ => (-1 : ℤ))
  have ht := Finset.prod_inter_mul_prod_sdiff T S (fun _ => (-1 : ℤ))
  rw [Finset.inter_comm T S] at ht
  have hi : (∏ _p ∈ S ∩ T, (-1 : ℤ)) ^ 2 = 1 := by
    rw [Finset.prod_const, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  have hd : Disjoint (S \ T) (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  rw [← hs, ← ht, Finset.symmDiff_def, Finset.prod_union hd]
  calc
    _ = (∏ _p ∈ S ∩ T, (-1 : ℤ)) ^ 2 *
        ((∏ _p ∈ S \ T, (-1 : ℤ)) * (∏ _p ∈ T \ S, (-1 : ℤ))) := by ring
    _ = _ := by rw [hi, one_mul]

theorem exclusivePeriod_squarefree (n m : ℕ) :
    Squarefree (exclusivePeriod n m) :=
  prime_product_squarefree _ (fun _ hp => exclusivePrimes_prime hp)

theorem exclusivePeriod_primeFactors (n m : ℕ) :
    (exclusivePeriod n m).primeFactors = exclusivePrimes n m :=
  Nat.primeFactors_prod (fun _ hp => exclusivePrimes_prime hp)

/-- Shared prime factors cancel exactly from the existing correlation. -/
theorem blockProjection_eq_exclusivePeriod {n m : ℕ}
    (hn : Squarefree n) (hm : Squarefree m) :
    blockProjection n m = (spin (exclusivePeriod n m) : ℝ) := by
  rw [blockProjection_eq (Nat.pos_of_ne_zero hn.ne_zero)
    (Nat.pos_of_ne_zero hm.ne_zero)]
  have h : spin n * spin m = spin (exclusivePeriod n m) := by
    rw [squarefree_spin n hn, squarefree_spin m hm]
    rw [exclusivePeriod, prime_product_spin _ (fun _ hp => exclusivePrimes_prime hp)]
    exact neg_one_products_cancel n.primeFactors m.primeFactors
  exact_mod_cast h

/-- Only the diagonal has an empty set of unmatched prime constituents. -/
theorem exclusivePeriod_eq_one_iff {n m : ℕ}
    (hn : Squarefree n) (hm : Squarefree m) :
    exclusivePeriod n m = 1 ↔ n = m := by
  constructor
  · intro h
    have hf := exclusivePeriod_primeFactors n m
    rw [h, Nat.primeFactors_one] at hf
    have he : n.primeFactors = m.primeFactors :=
      Finset.symmDiff_eq_empty.mp hf.symm
    calc
      n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hn).symm
      _ = ∏ p ∈ m.primeFactors, p := by rw [he]
      _ = m := Nat.prod_primeFactors_of_squarefree hm
  · rintro rfl
    simp [exclusivePeriod, exclusivePrimes]

/-- This substitution changes none of the terms of the remaining inequality. -/
theorem crossProjection_eq_exclusivePeriods (T : ℕ) :
    crossProjection T =
      ∑ n ∈ projectionWindow T, ∑ m ∈ (projectionWindow T).erase n,
        (spin (exclusivePeriod n m) : ℝ) := by
  unfold crossProjection
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  exact blockProjection_eq_exclusivePeriod (Finset.mem_filter.mp hn).2.2
    (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2.2

/-- The retained interval contains no two distinct comparable divisors. -/
theorem projectionWindow_not_dvd {T n m : ℕ}
    (hn : n ∈ projectionWindow T) (hm : m ∈ projectionWindow T) (hne : n ≠ m) :
    ¬ n ∣ m := by
  intro hd
  obtain ⟨k, rfl⟩ := hd
  have hnlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hmhi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hmpos := projectionWindow_pos hm
  have hk0 : k ≠ 0 := by intro h; subst k; simp at hmpos
  have hk1 : k ≠ 1 := by intro h; subst k; simp at hne
  have hk2 : 2 ≤ k := by omega
  have hmul := Nat.mul_le_mul_left n hk2
  omega

private theorem projectionWindow_primeFactors_not_subset {T n m : ℕ}
    (hn : n ∈ projectionWindow T) (hm : m ∈ projectionWindow T) (hne : n ≠ m) :
    ¬ n.primeFactors ⊆ m.primeFactors := by
  intro hsub
  have hns : Squarefree n := (Finset.mem_filter.mp hn).2.2
  have hms : Squarefree m := (Finset.mem_filter.mp hm).2.2
  have hd := (Nat.prod_primeFactors_dvd_iff hms.ne_zero).mpr hsub
  rw [Nat.prod_primeFactors_of_squarefree hns] at hd
  exact projectionWindow_not_dvd hn hm hne hd

/-- Both sides of a residual pair have a prime absent from the other side. -/
theorem residual_has_two_exclusive_primes {T n m : ℕ}
    (hn : n ∈ projectionWindow T) (hm : m ∈ projectionWindow T) (hne : n ≠ m) :
    ∃ p q : ℕ, p ∈ exclusivePrimes n m ∧ q ∈ exclusivePrimes n m ∧ p ≠ q := by
  classical
  have hp := projectionWindow_primeFactors_not_subset hn hm hne
  have hq := projectionWindow_primeFactors_not_subset hm hn hne.symm
  simp only [Finset.subset_iff] at hp hq
  push Not at hp hq
  obtain ⟨p, hpn, hpm⟩ := hp
  obtain ⟨q, hqm, hqn⟩ := hq
  refine ⟨p, q, Finset.mem_symmDiff.mpr (Or.inl ⟨hpn, hpm⟩),
    Finset.mem_symmDiff.mpr (Or.inr ⟨hqm, hqn⟩), ?_⟩
  intro heq
  subst q
  exact hpm hqm

/-- No residual correlation reduces to an individual prime cycle. -/
theorem residual_exclusivePeriod_not_prime {T n m : ℕ}
    (hn : n ∈ projectionWindow T) (hm : m ∈ projectionWindow T) (hne : n ≠ m) :
    ¬ (exclusivePeriod n m).Prime := by
  intro hp
  obtain ⟨p, q, hpn, hqn, hpq⟩ := residual_has_two_exclusive_primes hn hm hne
  rw [← exclusivePeriod_primeFactors, hp.primeFactors] at hpn hqn
  exact hpq ((Finset.mem_singleton.mp hpn).trans (Finset.mem_singleton.mp hqn).symm)

/-- Prime 2 remains absent after canceling the common constituents. -/
theorem residual_exclusivePeriod_not_two {T n m : ℕ}
    (hn : n ∈ projectionWindow T) (hm : m ∈ projectionWindow T) :
    ¬ 2 ∣ exclusivePeriod n m := by
  intro hd
  have hmem : 2 ∈ exclusivePrimes n m := by
    rw [← exclusivePeriod_primeFactors]
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, hd, (exclusivePeriod_squarefree n m).ne_zero⟩
  rcases Finset.mem_symmDiff.mp hmem with h | h
  · exact (Finset.mem_filter.mp hn).2.1 (Nat.mem_primeFactors.mp h.1).2.1
  · exact (Finset.mem_filter.mp hm).2.1 (Nat.mem_primeFactors.mp h.1).2.1

noncomputable def residualPairs (T : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (projectionWindow T).sigma fun n => (projectionWindow T).erase n

noncomputable def residualPeriods (T : ℕ) : Finset ℕ :=
  (residualPairs T).image fun pair => exclusivePeriod pair.1 pair.2

noncomputable def periodMultiplicity (T r : ℕ) : ℕ :=
  ((residualPairs T).filter fun pair => exclusivePeriod pair.1 pair.2 = r).card

/-- Regroup by the actual remaining composition cycle, with exact integer
multiplicities. This equality introduces no new cancellation assumption. -/
theorem crossProjection_eq_grouped_periods (T : ℕ) :
    crossProjection T = ∑ r ∈ residualPeriods T,
      (periodMultiplicity T r : ℝ) * (spin r : ℝ) := by
  rw [crossProjection_eq_exclusivePeriods]
  rw [Finset.sum_sigma']
  simpa only [residualPeriods, periodMultiplicity, residualPairs, nsmul_eq_mul] using
    (Finset.sum_comp (s := residualPairs T) (fun r => (spin r : ℝ))
      (fun pair => exclusivePeriod pair.1 pair.2))

/-- Every period in the regrouped remainder is an odd squarefree composite,
so neither the empty cycle nor any single-prime calculation remains. -/
theorem residualPeriods_properties {T r : ℕ} (hr : r ∈ residualPeriods T) :
    Squarefree r ∧ r ≠ 1 ∧ ¬ r.Prime ∧ ¬ 2 ∣ r := by
  obtain ⟨pair, hpair, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hn, hm⟩ := Finset.mem_sigma.mp hpair
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
  exact ⟨exclusivePeriod_squarefree _ _,
    fun h => hne.symm ((exclusivePeriod_eq_one_iff
      (Finset.mem_filter.mp hn).2.2 (Finset.mem_filter.mp hm).2.2).mp h),
    residual_exclusivePeriod_not_prime hn hm hne.symm,
    residual_exclusivePeriod_not_two hn hm⟩

end N

namespace FTNExpressions
open scoped symmDiff

/-- Membership means a prime is at the origin at precisely one of the two
recorded returns. The indices label recorded returns, not physical clocks. -/
theorem exclusivePrimes_native {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (p : PrimeBase) :
    p.val ∈ N.exclusivePrimes n m ↔
      ((p ^ ((n : ℝ) · τ)).atOrigin ∧ ¬ (p ^ ((m : ℝ) · τ)).atOrigin) ∨
      ((p ^ ((m : ℝ) · τ)).atOrigin ∧ ¬ (p ^ ((n : ℝ) · τ)).atOrigin) := by
  rw [N.exclusivePrimes, Finset.mem_symmDiff, prime_origin, prime_origin]
  simp [Nat.mem_primeFactors, p.property, hn, hm]

/-- The new period is a cycle of actual prime constituents, all evaluated at
one shared real time. It is not introduced as an additional prime base. -/
theorem exclusivePeriod_native_origin (n m : ℕ) (t : ℝ) :
    (ε ^ ((t / N.exclusivePeriod n m) · τ)).atOrigin ↔
      (ε ^ (t · τ)).atOrigin ∧
        ∀ p : PrimeBase, p.val ∈ N.exclusivePrimes n m →
          (p ^ (t · τ)).atOrigin := by
  have he (p : PrimeBase) : p.val ∣ N.exclusivePeriod n m ↔
      p.val ∈ N.exclusivePrimes n m := by
    rw [← N.exclusivePeriod_primeFactors]
    simp [Nat.mem_primeFactors, p.property,
      (N.exclusivePeriod_squarefree n m).ne_zero]
  simpa only [he] using squarefree_cycle_origin (N.exclusivePeriod n m)
    (N.exclusivePeriod_squarefree n m) t

/-- Each remaining correlation is a finite primitive-position sum on this
native composition cycle. This is not called an angular integral. -/
theorem blockProjection_eq_exclusive_cycle {n m : ℕ}
    (hn : Squarefree n) (hm : Squarefree m) :
    N.blockProjection n m =
      (∑ a ∈ (Finset.range (N.exclusivePeriod n m)).filter
          (fun a => a.Coprime (N.exclusivePeriod n m)),
        (ε ^ (((a : ℝ) / N.exclusivePeriod n m) · τ)).position).re := by
  rw [N.blockProjection_eq_exclusivePeriod hn hm]
  simp_rw [normalized_cycle_position]
  have h := congrArg Complex.re (N.Projection.spin_eq_sum_ball
    (N.exclusivePeriod n m)
    (Nat.pos_of_ne_zero (N.exclusivePeriod_squarefree n m).ne_zero))
  simpa only [Complex.intCast_re] using h

/-- A primitive-position sum on a normalized native cycle. The equality is
kept separate from angular integration, which has different values. -/
theorem spin_eq_native_cycle {r : ℕ} (hr : 1 ≤ r) :
    (N.spin r : ℝ) =
      (∑ a ∈ (Finset.range r).filter (fun a => a.Coprime r),
        (ε ^ (((a : ℝ) / r) · τ)).position).re := by
  simp_rw [normalized_cycle_position]
  simpa only [Complex.intCast_re] using
    congrArg Complex.re (N.Projection.spin_eq_sum_ball r hr)

/-- The exact regrouped remainder, with its cycle positions written natively.
Every r here is an odd squarefree composite return period, not a prime base.
This is still a finite projection identity, not a renamed native integral. -/
theorem crossProjection_eq_grouped_native_cycles (T : ℕ) :
    N.crossProjection T = ∑ r ∈ N.residualPeriods T,
      (N.periodMultiplicity T r : ℝ) *
        (∑ a ∈ (Finset.range r).filter (fun a => a.Coprime r),
          (ε ^ (((a : ℝ) / r) · τ)).position).re := by
  rw [N.crossProjection_eq_grouped_periods]
  apply Finset.sum_congr rfl
  intro r hr
  rw [spin_eq_native_cycle
    (Nat.pos_of_ne_zero (N.residualPeriods_properties hr).1.ne_zero)]

end FTNExpressions

#print axioms N.blockProjection_eq_exclusivePeriod
#print axioms N.exclusivePeriod_eq_one_iff
#print axioms N.crossProjection_eq_exclusivePeriods
#print axioms N.crossProjection_eq_grouped_periods
#print axioms N.residualPeriods_properties
#print axioms FTNExpressions.exclusivePrimes_native
#print axioms FTNExpressions.exclusivePeriod_native_origin
#print axioms FTNExpressions.blockProjection_eq_exclusive_cycle
#print axioms FTNExpressions.crossProjection_eq_grouped_native_cycles
