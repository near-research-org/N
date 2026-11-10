import Mathlib

/-! # 093 — All verita by only minting

The positive twin of `halting_problem_not_re` (094): unending plays have no
receipt, but ONE unending play — the rule isomorphing forever from the mint —
receipts every verita. Formally: the smallest collection containing the mint
and closed under one birth at a time is everything. FTM Theorem 2's
enumeration face, kernel-checked. -/

namespace FTMMint

/-- The verita reachable from the mint by births alone: contains `1`, closed
under composing one birth at a time. -/
inductive Minted : ℕ → Prop
  | one : Minted 1
  | birth {p n : ℕ} (hp : p.Prime) (hn : Minted n) : Minted (p * n)

/-- **All verita by only minting**: the unending run of the one rule reaches
every tick. -/
theorem all_verita_minted : ∀ n : ℕ, 0 < n → Minted n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases eq_or_ne n 1 with rfl | hne
    · exact Minted.one
    · have hp := Nat.minFac_prime hne
      have hdvd := Nat.minFac_dvd n
      have hqpos : 0 < n / n.minFac :=
        Nat.div_pos (Nat.le_of_dvd hn hdvd) n.minFac_pos
      have hqlt : n / n.minFac < n := Nat.div_lt_self hn hp.one_lt
      have hq := ih _ hqlt hqpos
      have hb := Minted.birth hp hq
      rwa [Nat.mul_div_cancel' hdvd] at hb

/-- Minting only ever makes verita: nothing reachable is nothing. -/
theorem minted_pos {n : ℕ} (h : Minted n) : 0 < n := by
  induction h with
  | one => exact one_pos
  | birth hp _ ih => exact Nat.mul_pos hp.pos ih

/-- The exact law: minted is verita, verita is minted. -/
theorem minted_iff {n : ℕ} : Minted n ↔ 0 < n :=
  ⟨minted_pos, all_verita_minted n⟩

#print axioms all_verita_minted
#print axioms minted_iff

end FTMMint
