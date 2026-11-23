import GeneralTheorem
import FiniteCases
import CoverPrimes

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace PrimeSquare.General

private theorem finiteBound_agrees : ∀ q : Fin 128,
    q.val.Prime → finiteBound q.val = tailBound q.val := by
  decide +kernel

theorem hasLabeling_all_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    HasLabeling p q := by
  by_cases hlarge : 128 ≤ q
  · exact hasLabeling_large_q p q hp hlarge
  · have hsmall : q < 128 := by omega
    by_cases htail : tailBound q ≤ p
    · exact hasLabeling_small_q_tail p q hp.two_le hq.two_le hsmall htail
    · have heq : finiteBound q = tailBound q := finiteBound_agrees ⟨q, hsmall⟩ hq
      exact hasLabeling_finite primePool_all primePool_strictMono p q hp hq hsmall (by omega)

theorem fox_mooney_conjecture_4_4 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    RingHasLabeling p q := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  exact ring_hasLabeling_of_hasLabeling p q (hasLabeling_all_primes p q hp hq)

#print axioms fox_mooney_conjecture_4_4

end PrimeSquare.General
