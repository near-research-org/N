import FTN

/- Ported unchanged from physics/ToE/src/time/Time.lean except for FTN import, bridges and axiom audits. These mathematical implications do not by themselves identify physical measurements. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! The locked model of time (theories/physics/MODEL.md §1), checked.
Ticks are whole numbers; level `m` is the clock that comes home every `m` ticks (`ZMod m`). -/
namespace N.Time

/-- Tick `t` is home on the level-`m` clock. -/
def Home (m : ℕ) (t : ℤ) : Prop := (t : ZMod m) = 0

theorem home_iff (m : ℕ) (t : ℤ) : Home m t ↔ (m : ℤ) ∣ t :=
  ZMod.intCast_zmod_eq_zero_iff_dvd t m

/-- Every finite level cycles. -/
theorem level_cycles (m : ℕ) (t : ℤ) : ((t + m : ℤ) : ZMod m) = (t : ZMod m) := by
  simp

/-- Levels agree: a coarser clock reads the finer one. -/
theorem levels_agree {m n : ℕ} (h : m ∣ n) (t : ℤ) :
    ZMod.castHom h (ZMod m) (t : ZMod n) = (t : ZMod m) := by
  simp

/-- Home on every clock (the Big Bang). -/
theorem bang_home (m : ℕ) : Home m 0 := by simp [Home]

/-- The whole never closes: only the Big Bang is home on every clock. -/
theorem only_bang_home_everywhere (t : ℤ) (h : ∀ m : ℕ, Home m t) : t = 0 := by
  have h1 := (home_iff _ t).1 (h (t.natAbs + 1))
  by_contra ht
  have hle := Int.le_of_dvd (by positivity) ((Int.dvd_natAbs).2 h1)
  have : (0 : ℤ) < t.natAbs := by exact_mod_cast Int.natAbs_pos.2 ht
  push_cast at hle
  omega

/-- The mirror around home: a tick and its mirror come home on the same clocks. -/
theorem mirror (m : ℕ) (t : ℤ) : Home m (-t) ↔ Home m t := by
  simp [Home]

/-- Growing: home stays home when the tick is multiplied. -/
theorem growing_keeps_home {m : ℕ} {a : ℤ} (b : ℤ) (h : Home m a) : Home m (a * b) := by
  simp [Home] at *; simp [h]

/-- Ticking runs straight through independent clocks at once (Chinese remainder). -/
def straight {a b : ℕ} (h : Nat.Coprime a b) : ZMod (a * b) ≃+* ZMod a × ZMod b :=
  ZMod.chineseRemainder h

/-- A birth: a tick `n ≥ 2` where no earlier clock (`2 ≤ m < n`) comes home. Births are the primes. -/
def Birth (n : ℕ) : Prop := 2 ≤ n ∧ ∀ m, 2 ≤ m → m < n → ¬ Home m n

theorem birth_iff_prime (n : ℕ) : Birth n ↔ n.Prime := by
  simp only [Birth, home_iff, Int.natCast_dvd_natCast]
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hmn hd => ?_⟩
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m
      · simp at hd; omega
      · rfl
    · exact absurd hd (h m hm2 hmn)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmn hd => ?_⟩
    have := h m hmn hd
    omega

end N.Time

namespace N.Time

/-- The suite's modular clock and FTN's circular clock have exactly the same
home events at every natural tick. This is a proved bridge, not a new clock law. -/
theorem home_iff_ftn_home {m : ℕ} (hm : 0 < m) (t : ℕ) :
    Home m (t : ℤ) ↔ N.Home m (t : ℝ) := by
  rw [home_iff, Int.natCast_dvd_natCast, N.home_iff hm]

/-- Every birth used by the old time model is exactly an executable FTN birth. -/
theorem birth_iff_ftn_birth (n : ℕ) : Birth n ↔ n ∈ N.tickBirths n := by
  rw [birth_iff_prime, N.tickBirths_eq_births, N.mem_births]
  simp

/-- The suite's clocks contain the FTN birth history at every horizon. -/
theorem present_iff_birth_before (t p : ℕ) :
    p ∈ N.tickBirths t ↔ p ≤ t ∧ Birth p := by
  rw [N.tickBirths_eq_births, N.mem_births, birth_iff_prime]

end N.Time

#print axioms N.Time.home_iff_ftn_home
#print axioms N.Time.birth_iff_ftn_birth
#print axioms N.Time.present_iff_birth_before

#print axioms N.Time.home_iff
#print axioms N.Time.level_cycles
#print axioms N.Time.levels_agree
#print axioms N.Time.bang_home
#print axioms N.Time.only_bang_home_everywhere
#print axioms N.Time.mirror
#print axioms N.Time.growing_keeps_home
#print axioms N.Time.straight
#print axioms N.Time.birth_iff_prime
