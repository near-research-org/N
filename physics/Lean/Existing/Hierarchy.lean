import FTN

/- Ported unchanged from physics/ToE/src/hierarchy/Hierarchy.lean except for FTN import, bridges and axiom audits. These mathematical implications do not by themselves identify physical measurements. -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! The combinatorial hierarchy's counting (theories/physics/MODEL.md §2), checked.
Level map: n spins make 2^n − 1 closed sets (one per nonempty choice). Room: on d dimensions,
2^n − 1 must fit in d². The explicit Z2 construction is numerics (suite/hierarchy.py). -/
namespace N.Hierarchy

/-- n spins give 2^n − 1 nonempty choices. -/
theorem nonempty_choices (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).powerset.erase ∅).card = 2 ^ n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset, Finset.card_univ,
    Fintype.card_fin]

def next (n : ℕ) : ℕ := 2 ^ n - 1

/-- Starting from 2: levels 3, 7, 127, each fitting its room (d = 2, 4, 16); the fourth, 2^127 − 1,
does not fit in 256². -/
theorem from_two :
    next 2 = 3 ∧ next 3 = 7 ∧ next 7 = 127 ∧
    next 2 ≤ 2 ^ 2 ∧ next 3 ≤ 4 ^ 2 ∧ next 7 ≤ 16 ^ 2 ∧ ¬ next 127 ≤ 256 ^ 2 := by
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, ?_⟩
  unfold next; norm_num

theorem sums : 3 + 7 + 127 = 137 := rfl

/-- Starting from 1 never grows. -/
theorem from_one : next 1 = 1 := rfl

lemma two_pow_ge (s : ℕ) (hs : 3 ≤ s) : 2 * s + 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ]; have : 2 ≤ 2 ^ s := le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ s)); omega

lemma four_lt (s : ℕ) (hs : 3 ≤ s) : s ^ 4 + 1 < 2 ^ (2 * s + 1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h : (s + 1) ^ 4 + 1 ≤ 4 * (s ^ 4 + 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
      have key : 4 * ((t + 3) ^ 4 + 1) = (t + 3 + 1) ^ 4 + 1 + (3*t^4 + 32*t^3 + 120*t^2 + 176*t + 71) := by ring
      omega
    calc (s + 1) ^ 4 + 1 ≤ 4 * (s ^ 4 + 1) := h
      _ < 4 * 2 ^ (2 * s + 1) := by omega
      _ = 2 ^ (2 * (s + 1) + 1) := by ring

/-- Starting from 3 or more spins, the second level has no room: 2^(2^s − 1) − 1 > (s²)². -/
theorem from_three_or_more (s : ℕ) (hs : 3 ≤ s) : (s ^ 2) ^ 2 < next (next s) := by
  unfold next
  have h1 := two_pow_ge s hs
  have h2 := four_lt s hs
  have h3 : 2 ^ (2 * s + 1) ≤ 2 ^ (2 ^ s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have : (s ^ 2) ^ 2 = s ^ 4 := by ring
  omega

end N.Hierarchy

#print axioms N.Hierarchy.nonempty_choices
#print axioms N.Hierarchy.from_two
#print axioms N.Hierarchy.sums
#print axioms N.Hierarchy.from_one
#print axioms N.Hierarchy.from_three_or_more
