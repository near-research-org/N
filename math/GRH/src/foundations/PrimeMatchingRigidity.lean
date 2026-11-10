import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import PrimeExchange

/-!
The odd squarefree shell `(N/2, N]` carries `M(N)` exactly, and the signed
total is independent of the chosen sign-reversing matching. An exchange
target in the shell always carries a prime larger than every prime it
replaces, so each pool element is a valid partner of every source with the
same core. The merge uses only a ratio-`b` Bertrand property of the
admissible primes. Nothing here bounds `|M(N)|`.
-/

namespace FTM.PrimeMatching

open Finset ArithmeticFunction

def oddShell (N : ℕ) : Finset ℕ := (Ioc (N / 2) N).filter Odd

theorem moebius_two_mul_odd {m : ℕ} (hm : Odd m) :
    moebius (2 * m) = -moebius m := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime Nat.prime_two]
  ring

theorem moebius_two_mul_even {m : ℕ} (hm : Even m) : moebius (2 * m) = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro hsq
  obtain ⟨k, rfl⟩ := hm
  have h2 := hsq 2 ⟨k, by ring⟩
  rw [Nat.isUnit_iff] at h2
  omega

/-- `M(N)` is the signed count of the odd squarefree shell `(N/2, N]`. -/
theorem mertens_eq_odd_shell (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (moebius n : ℤ) = ∑ n ∈ oddShell N, (moebius n : ℤ) := by
  have heven : ∑ n ∈ (Ioc 0 N).filter (fun n => ¬Odd n), (moebius n : ℤ) =
      ∑ m ∈ Ioc 0 (N / 2), (moebius (2 * m) : ℤ) := by
    symm
    apply Finset.sum_nbij' (fun m => 2 * m) (fun n => n / 2)
    · intro m hm
      simp only [mem_Ioc, mem_filter, Nat.odd_iff] at hm ⊢
      omega
    · intro n hn
      simp only [mem_Ioc, mem_filter, Nat.odd_iff] at hn ⊢
      omega
    · intro m _
      simp
    · intro n hn
      simp only [mem_Ioc, mem_filter, Nat.odd_iff] at hn
      omega
    · intro m _
      rfl
  have hdouble : ∑ m ∈ Ioc 0 (N / 2), (moebius (2 * m) : ℤ) =
      -∑ m ∈ (Ioc 0 (N / 2)).filter Odd, (moebius m : ℤ) := by
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs with h
    · rw [moebius_two_mul_odd h]
    · rw [Nat.not_odd_iff_even] at h
      rw [moebius_two_mul_even h]
      simp
  have hunion : (Ioc 0 N).filter Odd = (Ioc 0 (N / 2)).filter Odd ∪ oddShell N := by
    rw [oddShell, ← Finset.filter_union,
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self _ _)]
  have hdisj : Disjoint ((Ioc 0 (N / 2)).filter Odd) (oddShell N) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [oddShell, mem_filter, mem_Ioc] at h1 h2
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (Ioc 0 N) Odd, heven, hdouble, hunion,
    Finset.sum_union hdisj]
  ring

/-- Every Möbius-reversing involution of the shell leaves at least `|M(N)|`
fixed points: the matched pairs cancel and the signed total is the same for
every matching. -/
theorem abs_mertens_le_fixed (N : ℕ) (σ : ℕ → ℕ)
    (hmem : ∀ n ∈ oddShell N, σ n ∈ oddShell N)
    (hinv : ∀ n ∈ oddShell N, σ (σ n) = n)
    (hrev : ∀ n ∈ oddShell N, σ n ≠ n → moebius (σ n) = -moebius n) :
    |∑ n ∈ Ioc 0 N, (moebius n : ℤ)| ≤ ((oddShell N).filter (fun n => σ n = n)).card := by
  rw [mertens_eq_odd_shell,
    ← Finset.sum_filter_add_sum_filter_not (oddShell N) (fun n => σ n = n)]
  have hzero : ∑ n ∈ (oddShell N).filter (fun n => ¬σ n = n), (moebius n : ℤ) = 0 := by
    apply Finset.sum_involution (fun n _ => σ n)
    · intro n hn
      rw [Finset.mem_filter] at hn
      rw [hrev n hn.1 hn.2]
      ring
    · intro n hn _
      exact (Finset.mem_filter.mp hn).2
    · intro n hn
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hmem n hn.1, ?_⟩
      rw [hinv n hn.1]
      exact fun h => hn.2 h.symm
    · intro n hn
      exact hinv n (Finset.mem_filter.mp hn).1
  rw [hzero, add_zero]
  calc
    |∑ n ∈ (oddShell N).filter (fun n => σ n = n), (moebius n : ℤ)| ≤
        ∑ n ∈ (oddShell N).filter (fun n => σ n = n), |(moebius n : ℤ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ (oddShell N).filter (fun n => σ n = n), (1 : ℤ) :=
      Finset.sum_le_sum (fun n _ => abs_moebius_le_one)
    _ = _ := by simp

/-- A source `m*p*q` at most `N` and a target `m*r` above `N/b`, with `b ≤ p`,
force `q < r`. Coprimality with the retained core is a separate condition. -/
theorem target_prime_gt {N b m p q r : ℕ} (hbp : b ≤ p)
    (hsource : m * p * q ≤ N) (htarget : N < b * (m * r)) : q < r := by
  have h1 : m * (p * q) < m * (b * r) := by
    calc
      m * (p * q) = m * p * q := by ring
      _ ≤ N := hsource
      _ < b * (m * r) := htarget
      _ = m * (b * r) := by ring
  have h2 : p * q < b * r := Nat.lt_of_mul_lt_mul_left h1
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_le_mul_right q hbp) h2)

/-- Completeness of the exchange blocks: any squarefree source `m*p*q ≤ N` and
any squarefree target `m*r > N/2` with prime `r` form a valid exchange. No
choice of target within the pool of `m` is needed. -/
theorem pool_partner {N m p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hsource : Squarefree (m * p * q)) (htarget : Squarefree (m * r))
    (hsrc : m * p * q ≤ N) (htgt : N < 2 * (m * r)) :
    p < r ∧ q < r ∧ moebius (m * r) + moebius (m * p * q) = 0 := by
  obtain ⟨hmpq, hmp_square, _⟩ := Nat.squarefree_mul_iff.mp hsource
  obtain ⟨hmp, _, _⟩ := Nat.squarefree_mul_iff.mp hmp_square
  obtain ⟨hmq, hpq⟩ := Nat.coprime_mul_iff_left.mp hmpq
  obtain ⟨hmr, _, _⟩ := Nat.squarefree_mul_iff.mp htarget
  have hqr : q < r := target_prime_gt hp.two_le hsrc htgt
  have hpr : p < r :=
    target_prime_gt hq.two_le ((mul_right_comm m q p).trans_le hsrc) htgt
  exact ⟨hpr, hqr, FTM.PrimeExchange.moebius_one_two hr hp hq hmr hmp hmq
    ((Nat.coprime_primes hp hq).mp hpq)⟩

/-- The merge needs only a ratio-`b` Bertrand property of the admissible
primes `P`, so it holds verbatim for any such prime set. -/
theorem exists_merge_of_bertrand {P : ℕ → Prop} {b N m p q : ℕ}
    (bertrand : ∀ k, 0 < k → ∃ r, P r ∧ r.Prime ∧ k < r ∧ r ≤ b * k)
    (hb : 0 < b) (hm : 0 < m) (hq : 0 < q) (hbp : b ≤ p)
    (hsource : m * p * q ≤ N)
    (hfactor : ∀ s : ℕ, s.Prime → s ∣ m → s ≤ q) :
    ∃ r, P r ∧ r.Prime ∧ q < r ∧ m.Coprime r ∧ N < b * (m * r) ∧ m * r ≤ N := by
  have hden : 0 < b * m := Nat.mul_pos hb hm
  have hqk : q ≤ N / (b * m) := by
    apply (Nat.le_div_iff_mul_le hden).mpr
    calc
      q * (b * m) = m * b * q := by ring
      _ ≤ m * p * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left m hbp)
      _ ≤ N := hsource
  obtain ⟨r, hPr, hr, hkr, hrk⟩ := bertrand (N / (b * m)) (lt_of_lt_of_le hq hqk)
  have hqr : q < r := lt_of_le_of_lt hqk hkr
  refine ⟨r, hPr, hr, hqr, ?_, ?_, ?_⟩
  · apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro hdiv
    exact absurd (hfactor r hr hdiv) (not_le_of_gt hqr)
  · calc
      N < r * (b * m) := (Nat.div_lt_iff_lt_mul hden).mp hkr
      _ = b * (m * r) := by ring
  · calc
      m * r ≤ m * (b * (N / (b * m))) := Nat.mul_le_mul_left m hrk
      _ = N / (b * m) * (b * m) := by ring
      _ ≤ N := Nat.div_mul_le_self N (b * m)

/-- Bertrand's postulate is the ratio-two instance used for all odd primes. -/
theorem bertrand_two (k : ℕ) (hk : 0 < k) :
    ∃ r, True ∧ r.Prime ∧ k < r ∧ r ≤ 2 * k := by
  obtain ⟨r, hr, hkr, hrk⟩ := Nat.exists_prime_lt_and_le_two_mul k hk.ne'
  exact ⟨r, trivial, hr, hkr, hrk⟩

#print axioms mertens_eq_odd_shell
#print axioms abs_mertens_le_fixed
#print axioms target_prime_gt
#print axioms pool_partner
#print axioms exists_merge_of_bertrand
#print axioms bertrand_two

end FTM.PrimeMatching
