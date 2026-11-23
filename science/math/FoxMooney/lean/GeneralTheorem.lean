import GeneralAssembly
import GeneralBounds
import TailBounds
import FiniteBounds

namespace PrimeSquare.General

theorem upperPrimes_eq_upperHalfPrimes (M : ℕ) : upperPrimes M = upperHalfPrimes M := by
  ext r
  simp only [upperPrimes, upperHalfPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, by omega⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, by omega⟩

theorem hasLabeling_large_q (p q : ℕ) (hp : p.Prime) (hq : 128 ≤ q) :
    HasLabeling p q := by
  apply hasLabeling_of_upperPrimes hp.two_le (by omega)
  rw [upperPrimes_eq_upperHalfPrimes]
  exact general_size_upper_half_enough p q hp.two_le hq

theorem prime_labeling_large_q (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hlarge : 128 ≤ q) : RingHasLabeling p q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact ring_hasLabeling_of_hasLabeling p q (hasLabeling_large_q p q hp hlarge)

theorem hasLabeling_tail (p q t : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ht : 14 ≤ t) (hbase : 6 * t * (q ^ 2 - 2) ≤ 2 ^ t)
    (hsize : 2 ^ t ≤ size p q) : HasLabeling p q := by
  apply hasLabeling_of_upperPrimes hp hq
  rw [upperPrimes_eq_upperHalfPrimes]
  exact (min_le_left _ _).trans (upper_half_primes_tail _ t _ ht hbase hsize)

theorem prime_labeling_tail (p q t : ℕ) (hp : p.Prime) (hq : q.Prime)
    (ht : 14 ≤ t) (hbase : 6 * t * (q ^ 2 - 2) ≤ 2 ^ t)
    (hsize : 2 ^ t ≤ size p q) : RingHasLabeling p q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact ring_hasLabeling_of_hasLabeling p q
    (hasLabeling_tail p q t hp.two_le hq.two_le ht hbase hsize)

theorem hasLabeling_small_q_tail (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hsmall : q < 128) (htail : tailBound q ≤ p) : HasLabeling p q := by
  apply hasLabeling_of_upperPrimes hp hq
  rw [upperPrimes_eq_upperHalfPrimes]
  exact (min_le_left _ _).trans (small_q_tail_count p q hq hsmall htail)

theorem prime_labeling_small_q_tail (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hsmall : q < 128) (htail : tailBound q ≤ p) : RingHasLabeling p q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact ring_hasLabeling_of_hasLabeling p q
    (hasLabeling_small_q_tail p q hp.two_le hq.two_le hsmall htail)

#print axioms prime_labeling_large_q
#print axioms prime_labeling_tail
#print axioms prime_labeling_small_q_tail

end PrimeSquare.General
