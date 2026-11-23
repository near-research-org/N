import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic
import Kernel

namespace N.Birth

def Gap (s : Finset ℕ) (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ p ∈ s, ¬p ∣ n

instance (s : Finset ℕ) (n : ℕ) : Decidable (Gap s n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧ ∀ p ∈ s, ¬p ∣ n))

def centers : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => if Gap (centers n) (n + 1) then insert (n + 1) (centers n) else centers n

theorem gap_iff_prime {s : Finset ℕ} {n : ℕ}
    (hs : ∀ p, p ∈ s ↔ p.Prime ∧ p < n) : Gap s n ↔ n.Prime := by
  constructor
  · rintro ⟨hn, hgap⟩
    by_contra hnot
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hpd
    have hlt : p < n := lt_of_le_of_ne hle (by intro h; exact hnot (h ▸ hp))
    exact hgap p ((hs p).2 ⟨hp, hlt⟩) hpd
  · intro hn
    refine ⟨hn.two_le, ?_⟩
    intro p hp hpd
    obtain ⟨hprime, hlt⟩ := (hs p).1 hp
    exact (Nat.prime_def_lt'.1 hn).2 p hprime.two_le hlt hpd

theorem mem_centers (n p : ℕ) : p ∈ centers n ↔ p.Prime ∧ p ≤ n := by
  induction n generalizing p with
  | zero =>
    simp only [centers, Finset.notMem_empty, Nat.le_zero, false_iff, not_and]
    exact fun hp => hp.ne_zero
  | succ n ih =>
    have hgap : Gap (centers n) (n + 1) ↔ (n + 1).Prime :=
      gap_iff_prime (fun q => (ih q).trans (and_congr_right (fun _ => by omega)))
    rw [centers]
    by_cases hn : (n + 1).Prime
    · rw [ite_eq_left (hgap.2 hn), Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨hp, hle⟩)
        · exact ⟨hn, le_rfl⟩
        · exact ⟨hp, by omega⟩
      · rintro ⟨hp, hle⟩
        by_cases heq : p = n + 1
        · exact Or.inl heq
        · exact Or.inr ⟨hp, by omega⟩
    · rw [ite_eq_right (fun h => hn (hgap.1 h)), ih]
      constructor
      · rintro ⟨hp, hle⟩; exact ⟨hp, by omega⟩
      · rintro ⟨hp, hle⟩
        refine ⟨hp, ?_⟩
        have : p ≠ n + 1 := by intro h; exact hn (h ▸ hp)
        omega

theorem birth_iff_prime (n : ℕ) : Gap (centers n) (n + 1) ↔ (n + 1).Prime :=
  gap_iff_prime (fun p => (mem_centers n p).trans (and_congr_right (fun _ => by omega)))

theorem centers_one : centers 1 = ∅ := by
  ext p
  rw [mem_centers]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hp
  have := hp.two_le
  omega

def depth (n p : ℕ) : ℕ := padicValNat p n

theorem depth_spec {n p k : ℕ} (hn : n ≠ 0) (hp : p ∈ centers n) :
    p ^ k ∣ n ↔ k ≤ depth n p := by
  have hprime := ((mem_centers n p).1 hp).1
  rw [depth, ← Nat.factorization_def n hprime]
  exact hprime.pow_dvd_iff_le_factorization hn

def homes (n : ℕ) : Multiset ℕ :=
  (centers n).val.bind (fun p => Multiset.replicate (depth n p) p)

theorem count_homes (n p : ℕ) :
    (homes n).count p = if p ∈ centers n then depth n p else 0 := by
  rw [homes, Multiset.count_bind]
  change (∑ q ∈ centers n, (Multiset.replicate (depth n q) q).count p) = _
  simp only [Multiset.count_replicate]
  simp

theorem homes_eq_factors (n : ℕ) : homes n = (n.primeFactorsList : Multiset ℕ) := by
  apply Multiset.ext.mpr
  intro p
  rw [count_homes, Multiset.coe_count, Nat.primeFactorsList_count_eq]
  by_cases hp : p ∈ centers n
  · rw [ite_eq_left hp, depth, Nat.factorization_def n ((mem_centers n p).1 hp).1]
  · rw [ite_eq_right hp]
    by_cases hprime : p.Prime
    · have hlt : n < p := by
        exact Nat.lt_of_not_ge (fun hle => hp ((mem_centers n p).2 ⟨hprime, hle⟩))
      exact (Nat.factorization_eq_zero_of_lt hlt).symm
    · exact (Nat.factorization_eq_zero_of_not_prime n hprime).symm

theorem homes_product {n : ℕ} (hn : n ≠ 0) : (homes n).prod = n := by
  rw [homes_eq_factors]
  change n.primeFactorsList.prod = n
  exact Nat.prod_primeFactorsList hn

theorem home_depths_add {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    homes (m * n) = homes m + homes n := by
  simp only [homes_eq_factors]
  exact Quot.sound (Nat.perm_primeFactorsList_mul hm hn)

theorem birth_rank_lt {n : ℕ} (hn : 2 ≤ n) : (centers n).card < n := by
  have hs : centers n ⊆ Finset.Icc 2 n := by
    intro p hp
    obtain ⟨hprime, hle⟩ := (mem_centers n p).1 hp
    exact Finset.mem_Icc.2 ⟨hprime.two_le, hle⟩
  have hc := Finset.card_le_card hs
  simp only [Nat.card_Icc] at hc
  omega

theorem centers_eq_primesLE (n : ℕ) : centers n = Nat.primesLE n := by
  ext p
  rw [mem_centers, Nat.mem_primesLE]
  exact and_comm

theorem birth_rank_eq (p : ℕ) : (centers p).card = Nat.primeCounting p := by
  rw [centers_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

def homeList (n : ℕ) : List ℕ := (homes n).sort (· ≤ ·)

def factorList (n : ℕ) : List ℕ := (n.primeFactorsList : Multiset ℕ).sort (· ≤ ·)

theorem homeList_eq (n : ℕ) : homeList n = factorList n := by
  simp only [homeList, factorList, homes_eq_factors]

theorem factor_child_lt {n p : ℕ} (hp : p ∈ factorList n) :
    Nat.primeCounting p < n := by
  have hmem : p ∈ n.primeFactorsList := by
    simpa only [factorList, Multiset.mem_sort, Multiset.mem_coe] using hp
  have hprime := Nat.prime_of_mem_primeFactorsList hmem
  have hn : n ≠ 0 := by
    intro h
    simp [h] at hmem
  have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (Nat.dvd_of_mem_primeFactorsList hmem)
  rw [← birth_rank_eq]
  exact (birth_rank_lt hprime.two_le).trans_le hle

theorem birth_child_lt {n p : ℕ} (hp : p ∈ homeList n) :
    (centers p).card < n := by
  rw [birth_rank_eq]
  exact factor_child_lt (by simpa only [homeList_eq] using hp)

def birthFlower (n : ℕ) : N1.Flower :=
  .center ((homeList n).attach.map (fun p => birthFlower (centers p.val).card))
termination_by n
decreasing_by exact birth_child_lt p.property

def matulaFlower (n : ℕ) : N1.Flower :=
  .center ((factorList n).attach.map (fun p => matulaFlower (Nat.primeCounting p.val)))
termination_by n
decreasing_by exact factor_child_lt p.property

theorem birthFlower_eq_matulaFlower (n : ℕ) : birthFlower n = matulaFlower n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [birthFlower, matulaFlower]
    rw [List.attach_map_val (l := homeList n) (f := fun p => birthFlower (centers p).card),
      List.attach_map_val (l := factorList n) (f := fun p => matulaFlower (Nat.primeCounting p)),
      homeList_eq]
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [birth_rank_eq]
    exact ih _ (factor_child_lt hp)

theorem birthFlower_one : birthFlower 1 = .center [] := by
  have hhome : homeList 1 = [] := by simp [homeList, homes_eq_factors]
  rw [birthFlower, List.attach_map_val (f := fun p => birthFlower (centers p).card), hhome]
  rfl

theorem birthFlower_prime {p : ℕ} (hp : p.Prime) :
    birthFlower p = (birthFlower (centers p).card).wrap := by
  have hhome : homeList p = [p] := by
    simp [homeList, homes_eq_factors, Nat.primeFactorsList_prime hp]
  rw [birthFlower, List.attach_map_val (f := fun q => birthFlower (centers q).card), hhome]
  rfl

#print axioms birth_iff_prime
#print axioms homes_eq_factors
#print axioms homes_product
#print axioms home_depths_add
#print axioms birth_rank_lt
#print axioms birthFlower_eq_matulaFlower
#print axioms birthFlower_one
#print axioms birthFlower_prime

end N.Birth
