import Mathlib.Tactic

/-! Collatz, full-turn half. `T n = n/2` if `n` is even, `(3n+1)/2` if odd. The first
k moves of a number depend only on its position modulo `2^k` (k-fold ◆). -/

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- One move: agreeing modulo `2^(k+1)` gives the same parity, and agreement modulo
`2^k` after the move. -/
theorem T_mod (k n m : ℕ) (h : n % 2 ^ (k + 1) = m % 2 ^ (k + 1)) :
    n % 2 = m % 2 ∧ T n % 2 ^ k = T m % 2 ^ k := by
  have h2 : n % 2 = m % 2 := by
    have := congrArg (· % 2) h
    simp only [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero k))] at this
    exact this
  refine ⟨h2, ?_⟩
  have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  unfold T
  by_cases he : n % 2 = 0
  · have hm : m % 2 = 0 := by omega
    rw [if_pos he, if_pos hm]
    rw [hk] at h
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]
  · have hm : m % 2 ≠ 0 := by omega
    rw [if_neg he, if_neg hm]
    have h3 : (3 * n + 1) % (2 * 2 ^ k) = (3 * m + 1) % (2 * 2 ^ k) := by
      rw [hk] at h
      rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h3]

/-- The Collatz word: the parities of the first k moves. -/
def word : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => (n % 2) :: word k (T n)

/-- Numbers in the same position modulo k-fold ◆ have the same first k moves. -/
theorem word_determined (k : ℕ) : ∀ n m, n % 2 ^ k = m % 2 ^ k → word k n = word k m := by
  induction k with
  | zero => intro n m _; rfl
  | succ k ih =>
    intro n m h
    obtain ⟨hpar, hT⟩ := T_mod k n m h
    simp only [word, hpar, ih (T n) (T m) hT]

#print axioms word_determined
