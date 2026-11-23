import Mathlib.Tactic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import CommutativeMonoids

namespace FTM.PrimeExchange

open ArithmeticFunction

/-- Replacing one prime by two distinct primes reverses the Möbius weight,
provided that none of the exchanged primes divides the common factor. -/
theorem moebius_one_two {m p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hmp : m.Coprime p) (hmq : m.Coprime q) (hmr : m.Coprime r)
    (hqr : q ≠ r) :
    moebius (m * p) + moebius (m * q * r) = 0 := by
  have hmq_r : (m * q).Coprime r :=
    hmr.mul_left ((Nat.coprime_primes hq hr).mpr hqr)
  rw [isMultiplicative_moebius.map_mul_of_coprime hmp,
    isMultiplicative_moebius.map_mul_of_coprime hmq_r,
    isMultiplicative_moebius.map_mul_of_coprime hmq,
    moebius_apply_prime hp, moebius_apply_prime hq, moebius_apply_prime hr]
  ring

/-- Bertrand's postulate merges two factors at least three into a new prime,
while keeping the product in the same multiplicative cutoff shell. The bound
on prime divisors makes the new prime coprime to the unchanged factor. -/
theorem exists_prime_merge {N m p q : ℕ}
    (hp3 : 3 ≤ p) (hpq : p ≤ q)
    (hlo : N < 2 * (m * p * q)) (hhi : m * p * q ≤ N)
    (hfactor : ∀ s : ℕ, s.Prime → s ∣ m → s ≤ q) :
    ∃ r : ℕ, r.Prime ∧ q < r ∧ m.Coprime r ∧
      N < 2 * (m * r) ∧ m * r ≤ N := by
  have hm : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    simp [this] at hlo
  have hden : 0 < 2 * m := by omega
  let k := N / (2 * m)
  have hqk : q ≤ k := by
    apply (Nat.le_div_iff_mul_le hden).mpr
    have hmul := Nat.mul_le_mul_left (m * q) (show 2 ≤ p by omega)
    nlinarith
  have hk : k ≠ 0 := by omega
  obtain ⟨r, hr, hkr, hrk⟩ := Nat.exists_prime_lt_and_le_two_mul k hk
  have hqr : q < r := lt_of_le_of_lt hqk hkr
  have hmr : m.Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro hdiv
    exact (not_le_of_gt hqr) (hfactor r hr hdiv)
  refine ⟨r, hr, hqr, hmr, ?_, ?_⟩
  · have h := (Nat.div_lt_iff_lt_mul hden).mp hkr
    nlinarith
  · have hmul := Nat.mul_le_mul_left m hrk
    have hdiv := Nat.div_mul_le_self N (2 * m)
    dsimp [k] at hmul
    nlinarith

/-- The cutoff-preserving merge is an actual sign-reversing exchange between
odd squarefree integers. The removed primes are distinct, the inserted prime
is larger than both, and it does not divide the unchanged factor. -/
theorem exists_squarefree_odd_merge {N m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p ≤ q)
    (hsquare : Squarefree (m * p * q)) (hodd : Odd (m * p * q))
    (hlo : N < 2 * (m * p * q)) (hhi : m * p * q ≤ N)
    (hfactor : ∀ s : ℕ, s.Prime → s ∣ m → s ≤ q) :
    p ≠ q ∧ ∃ r : ℕ, r.Prime ∧ q < r ∧ m.Coprime r ∧
      Squarefree (m * r) ∧ Odd (m * r) ∧
      N < 2 * (m * r) ∧ m * r ≤ N ∧
      moebius (m * r) + moebius (m * p * q) = 0 := by
  obtain ⟨hmpq, hmp_square, _⟩ := Nat.squarefree_mul_iff.mp hsquare
  obtain ⟨hmp, hm_square, _⟩ := Nat.squarefree_mul_iff.mp hmp_square
  obtain ⟨hmq, hpq_coprime⟩ := Nat.coprime_mul_iff_left.mp hmpq
  have hpq_ne : p ≠ q := (Nat.coprime_primes hp hq).mp hpq_coprime
  obtain ⟨r, hr, hqr, hmr, hrlo, hrhi⟩ :=
    exists_prime_merge hp3 hpq hlo hhi hfactor
  have hm_odd : Odd m := Nat.Odd.of_mul_left (Nat.Odd.of_mul_left hodd)
  have hr_odd : Odd r := hr.odd_iff.mpr (by omega)
  exact ⟨hpq_ne, r, hr, hqr, hmr,
    (Nat.squarefree_mul hmr).mpr ⟨hm_square, hr.squarefree⟩,
    hm_odd.mul hr_odd, hrlo, hrhi,
    moebius_one_two hr hp hq hmr hmp hmq hpq_ne⟩

/-- The carrier consists of the two arithmetic endpoints, not of the points
of cycles whose lengths are the endpoint labels. -/
def Endpoints (a b : ℕ) := {n : ℕ // n = a ∨ n = b}

def endpointEquiv {a b : ℕ} (h : a ≠ b) :
    CommutativeMonoids.p.Carrier ≃ Endpoints a b where
  toFun := fun x => match x with
    | .a => ⟨a, Or.inl rfl⟩
    | .b => ⟨b, Or.inr rfl⟩
  invFun := fun x => if x.val = a then .a else .b
  left_inv := by
    intro x
    cases x <;> simp [h.symm] <;> rfl
  right_inv := by
    rintro ⟨n, rfl | rfl⟩ <;> apply Subtype.ext <;> simp [h.symm]

def endpointSpin {a b : ℕ} (h : a ≠ b) : FTM.Spin (Endpoints a b) where
  forward := fun x => endpointEquiv h (CommutativeMonoids.p.spin.forward ((endpointEquiv h).symm x))
  backward := fun x => endpointEquiv h (CommutativeMonoids.p.spin.backward ((endpointEquiv h).symm x))
  backward_forward := by
    intro x
    simp [CommutativeMonoids.p.spin.backward_forward]
  forward_backward := by
    intro x
    simp [CommutativeMonoids.p.spin.forward_backward]

/-- This is transport of the existing native two-cycle onto two labels. -/
def endpointIsomorphism {a b : ℕ} (h : a ≠ b) :
    FTM.Isomorphism CommutativeMonoids.p.spin (endpointSpin h) where
  forward := endpointEquiv h
  backward := (endpointEquiv h).symm
  backward_forward := (endpointEquiv h).symm_apply_apply
  forward_backward := (endpointEquiv h).apply_symm_apply
  preserves_spin := by intro x; simp [endpointSpin]

theorem endpoint_generated {a b : ℕ} (h : a ≠ b) :
    FTM.Theorems (endpointSpin h) :=
  FTM.Theorems.isomorphism (endpointIsomorphism h) CommutativeMonoids.p.generated

theorem endpoint_moebius_reverses {a b : ℕ} (h : a ≠ b)
    (hcancel : moebius a + moebius b = 0) (x : Endpoints a b) :
    moebius ((endpointSpin h).forward x).val = -moebius x.val := by
  obtain ⟨i, rfl⟩ := (endpointEquiv h).surjective x
  simp only [endpointSpin, Equiv.symm_apply_apply]
  cases i with
  | a => change moebius b = -moebius a; omega
  | b => change moebius a = -moebius b; omega

/-- Every checked merge has a native local realization with both arithmetic
endpoints still in the odd squarefree cutoff shell. This supplies no global
matching or bound on the unmatched shell vertices. -/
theorem exists_native_merge {N m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p ≤ q)
    (hsquare : Squarefree (m * p * q)) (hodd : Odd (m * p * q))
    (hlo : N < 2 * (m * p * q)) (hhi : m * p * q ≤ N)
    (hfactor : ∀ s : ℕ, s.Prime → s ∣ m → s ≤ q) :
    ∃ r : ℕ, r.Prime ∧ q < r ∧ m.Coprime r ∧
      ∃ h : m * r ≠ m * p * q, FTM.Theorems (endpointSpin h) ∧
        (∀ x : Endpoints (m * r) (m * p * q),
          Squarefree x.val ∧ Odd x.val ∧ N < 2 * x.val ∧ x.val ≤ N) ∧
        (∀ x : Endpoints (m * r) (m * p * q),
          moebius ((endpointSpin h).forward x).val = -moebius x.val) := by
  obtain ⟨_, r, hr, hqr, hmr, hrsquare, hrodd, hrlo, hrhi, hcancel⟩ :=
    exists_squarefree_odd_merge hp hq hp3 hpq hsquare hodd hlo hhi hfactor
  have hne : m * r ≠ m * p * q := by
    intro heq
    rw [heq] at hcancel
    have hz : moebius (m * p * q) = 0 := by omega
    have habs := abs_moebius_eq_one_of_squarefree hsquare
    simp [hz] at habs
  refine ⟨r, hr, hqr, hmr, hne, endpoint_generated hne, ?_,
    endpoint_moebius_reverses hne hcancel⟩
  rintro ⟨n, rfl | rfl⟩
  · exact ⟨hrsquare, hrodd, hrlo, hrhi⟩
  · exact ⟨hsquare, hodd, hlo, hhi⟩

#print axioms moebius_one_two
#print axioms exists_prime_merge
#print axioms exists_squarefree_odd_merge
#print axioms endpoint_generated
#print axioms endpoint_moebius_reverses
#print axioms exists_native_merge

end FTM.PrimeExchange
