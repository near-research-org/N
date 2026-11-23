import NumberTheoryStatements

/-!
Unconditional partial results for the existing arithmetic benchmarks.
The prime results transfer proved number theory through FTN's proved birth
interpretation; they are not proofs of Goldbach, twin primes or Legendre.
The Collatz reductions use the benchmark's actual step function.
-/
namespace Benchmarks.NumberTheory.Progress

/-- Every positive horizon has a later birth by twice that horizon. -/
theorem birth_between_n_and_twice (n : ℕ) (hn : 0 < n) :
    ∃ p, Born p ∧ n < p ∧ p ≤ 2 * n := by
  obtain ⟨p, hp, hnp, hbound⟩ := Nat.bertrand n (by omega)
  exact ⟨p, (born_iff_prime p).mpr hp, hnp, hbound⟩

/-- What Bertrand supplies for the square-gap target: an upper endpoint of
2n², rather than the required (n+1)². -/
theorem birth_after_square (n : ℕ) (hn : 1 ≤ n) :
    ∃ p, Born p ∧ n ^ 2 < p ∧ p ≤ 2 * n ^ 2 := by
  exact birth_between_n_and_twice (n ^ 2) (by positivity)

/-- Arbitrarily large even integers have the requested two-birth representation.
This supplies an infinite family, not coverage of every even integer. -/
theorem arbitrarily_large_birth_sums (B : ℕ) :
    ∃ n, B < n ∧ Even n ∧ 2 < n ∧ ∃ p q, Born p ∧ Born q ∧ n = p + q := by
  obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes (B + 2)
  refine ⟨p + p, by omega, ⟨p, rfl⟩, by omega, p, p,
    (born_iff_prime p).mpr hp, (born_iff_prime p).mpr hp, rfl⟩

/-- Every coprime residue class contains infinitely many births. This proves
the separate 1 and 5 modulo 6 marginals used by the twin-birth problem;
it does not assert their occurrence two ticks apart. -/
theorem births_in_coprime_residue {q a : ℕ} (hq : q ≠ 0) (ha : a.Coprime q) :
    Set.Infinite {p : ℕ | Born p ∧ p ≡ a [MOD q]} := by
  simpa only [born_iff_prime] using Nat.infinite_setOfPred_prime_and_modEq hq ha

/-- Every twin-birth pair beyond (3,5) has the required residue 6k−1,6k+1.
The missing part is proving infinitely many such admissible pairs occur. -/
theorem twin_birth_residue {p : ℕ} (hp : Born p) (hp2 : Born (p + 2)) (h3 : 3 < p) :
    p % 6 = 5 := by
  have hprime := (born_iff_prime p).mp hp
  have hprime2 := (born_iff_prime (p + 2)).mp hp2
  have hodd : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
  have hnot3 : ¬ 3 ∣ p := by
    intro hd
    have h := hprime.eq_one_or_self_of_dvd 3 hd
    omega
  have hnot32 : ¬ 3 ∣ p + 2 := by
    intro hd
    have h := hprime2.eq_one_or_self_of_dvd 3 hd
    omega
  have hr3 : p % 3 ≠ 0 := fun h => hnot3 (Nat.dvd_of_mod_eq_zero h)
  have hr32 : (p + 2) % 3 ≠ 0 := fun h => hnot32 (Nat.dvd_of_mod_eq_zero h)
  have hm2 : p % 6 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
  have hm3 : p % 6 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
  have ho : p % 6 % 2 = 1 := hm2.trans hodd
  have h3r : p % 6 % 3 ≠ 0 := by rwa [hm3]
  have h3r2 : (p % 6 + 2) % 3 ≠ 0 := by
    intro h
    apply hr32
    calc
      (p + 2) % 3 = (p % 3 + 2 % 3) % 3 := Nat.add_mod p 2 3
      _ = (p % 6 % 3 + 2 % 3) % 3 := by rw [hm3]
      _ = (p % 6 + 2) % 3 := (Nat.add_mod (p % 6) 2 3).symm
      _ = 0 := h
  have hb : p % 6 < 6 := Nat.mod_lt p (by decide)
  interval_cases h : p % 6 <;> simp_all

theorem collatzStep_twice (n : ℕ) : collatzStep (2 * n) = n := by
  have h : Even (2 * n) := ⟨n, by omega⟩
  simp [collatzStep, h]

/-- The entire family of powers of two reaches one after n steps. -/
theorem collatz_power_two (n : ℕ) : collatzStep^[n] (2 ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, Nat.mul_comm, collatzStep_twice]
    exact ih

/-- Every odd start congruent to one modulo four has this exact three-step
transition; except at one, its value decreases. -/
theorem collatz_one_mod_four (k : ℕ) : collatzStep^[3] (4 * k + 1) = 3 * k + 1 := by
  have hodd : ¬ Even (4 * k + 1) := by
    rintro ⟨j, hj⟩
    omega
  have hstep : collatzStep (4 * k + 1) = 2 * (2 * (3 * k + 1)) := by
    simp only [collatzStep, if_neg hodd]
    omega
  change collatzStep (collatzStep (collatzStep (4 * k + 1))) = 3 * k + 1
  rw [hstep, collatzStep_twice, collatzStep_twice]

/-- To settle the full positive-start target, it suffices to settle odd starts.
Removing the initial even steps is already justified in Lean. -/
theorem collatz_iff_odd_starts : Collatz ↔ ∀ n : ℕ, Odd n → ∃ m, collatzStep^[m] n = 1 := by
  constructor
  · intro h n hn
    apply h n
    obtain ⟨k, hk⟩ := hn
    omega
  · intro hodd n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases he : Even n
      · obtain ⟨k, hk⟩ := he
        have hn' : n = 2 * k := by omega
        have hkpos : 0 < k := by omega
        obtain ⟨m, hm⟩ := ih k (by omega) hkpos
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply, hn', collatzStep_twice]
        exact hm
      · exact hodd n (Nat.not_even_iff_odd.mp he)

/-- The full target reduces further to starts congruent to three modulo four.
All other positive starts either equal one or enter a smaller positive start
by the verified one-step/three-step transitions. -/
theorem collatz_iff_three_mod_four :
    Collatz ↔ ∀ n : ℕ, n % 4 = 3 → ∃ m, collatzStep^[m] n = 1 := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro hres n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases he : Even n
      · obtain ⟨k, hk⟩ := he
        have hn' : n = 2 * k := by omega
        obtain ⟨m, hm⟩ := ih k (by omega) (by omega)
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply, hn', collatzStep_twice]
        exact hm
      · by_cases h3 : n % 4 = 3
        · exact hres n h3
        · have hmod2 : n % 2 = 1 := by
            obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp he
            omega
          have hmod4 : n % 4 = 1 := by
            have hmod := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)
            omega
          have hn' : n = 4 * (n / 4) + 1 := by omega
          by_cases hzero : n / 4 = 0
          · refine ⟨0, ?_⟩
            simp only [Function.iterate_zero, id_eq]
            omega
          · obtain ⟨m, hm⟩ := ih (3 * (n / 4) + 1) (by omega) (by omega)
            refine ⟨m + 3, ?_⟩
            rw [Function.iterate_add_apply, hn', collatz_one_mod_four]
            exact hm

end Benchmarks.NumberTheory.Progress

#print axioms Benchmarks.NumberTheory.Progress.birth_between_n_and_twice
#print axioms Benchmarks.NumberTheory.Progress.birth_after_square
#print axioms Benchmarks.NumberTheory.Progress.arbitrarily_large_birth_sums
#print axioms Benchmarks.NumberTheory.Progress.births_in_coprime_residue
#print axioms Benchmarks.NumberTheory.Progress.twin_birth_residue
#print axioms Benchmarks.NumberTheory.Progress.collatz_power_two
#print axioms Benchmarks.NumberTheory.Progress.collatz_one_mod_four
#print axioms Benchmarks.NumberTheory.Progress.collatz_iff_odd_starts
#print axioms Benchmarks.NumberTheory.Progress.collatz_iff_three_mod_four
