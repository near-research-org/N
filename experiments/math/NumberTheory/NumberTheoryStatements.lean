import FTN

/-!
Copyright 2025–2026 The Formal Conjectures Authors. Apache-2.0.
Adapted from the four source files pinned in `inventions/checker/benchmarks/upstream-sources.json`:
standalone propositions, no admitted theorems, with proved FTN reformulations.
-/
namespace Benchmarks.NumberTheory

def collatzStep (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n + 1
def Collatz : Prop := ∀ n : ℕ, 0 < n → ∃ m, collatzStep^[m] n = 1
def Goldbach : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q
def TwinPrimes : Prop := {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite
def Legendre : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

/-- A clock present at its own tick. This uses the executable FTN recurrence. -/
def Born (p : ℕ) : Prop := p ∈ N.tickBirths p

theorem born_iff_prime (p : ℕ) : Born p ↔ Nat.Prime p := by
  simp [Born, N.tickBirths_eq_births, N.births_eq_bornBy, N.mem_bornBy]

def BirthGoldbach : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q, Born p ∧ Born q ∧ n = p + q
def BirthTwins : Prop := {p : ℕ | Born p ∧ Born (p + 2)}.Infinite
def BirthLegendre : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Born p

theorem birth_goldbach_iff : BirthGoldbach ↔ Goldbach := by
  simp only [BirthGoldbach, Goldbach, born_iff_prime]
theorem birth_twins_iff : BirthTwins ↔ TwinPrimes := by
  simp only [BirthTwins, TwinPrimes, born_iff_prime]
theorem birth_legendre_iff : BirthLegendre ↔ Legendre := by
  simp only [BirthLegendre, Legendre, born_iff_prime]

end Benchmarks.NumberTheory

#print axioms Benchmarks.NumberTheory.born_iff_prime
#print axioms Benchmarks.NumberTheory.birth_goldbach_iff
#print axioms Benchmarks.NumberTheory.birth_twins_iff
#print axioms Benchmarks.NumberTheory.birth_legendre_iff
