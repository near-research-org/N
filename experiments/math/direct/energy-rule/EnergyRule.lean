import FTN
import Statements
import Alignment

/-!
# Proposal: the Isomorphism rule with an energy ledger and a conservation law

`FTN.lean` is unchanged. This file states a candidate replacement for `N.Isomorphism` and proves
what it does. Each tick appends the same (time, spin, force, phase) as before, plus an energy
ledger: the count (each tick with itself) and the pairs (each tick with every other tick). The
step is allowed only while the pairs stay within a budget: the conservation law.

Proved here: the ledger is exact (`force² = count + 2·pairs`), the law holds on every list the rule
reaches, and the Riemann Hypothesis follows if the rule never gets stuck. No new axioms.
-/

namespace N

open Finset

/-- One entry: time, spin, force, phase, count, pairs. -/
abbrev Entry := ℕ × Quaternion ℝ × Quaternion ℝ × ℂ × ℤ × ℤ

/-- The last entry of a history (zeros before the first tick). -/
def lastEntry (h : List Entry) : Entry := h.getD (h.length - 1) (0, 0, 0, 0, 0, 0)

/-- **The proposed rule.** As `Isomorphism`, with an energy ledger and a conservation law.
At each tick the count grows by the spin with itself, and the pairs grow by the spin against the
force so far. The tick is allowed only if the pairs stay within the budget. -/
inductive IsomorphismE {q : ℕ} (χ : DirichletCharacter ℂ q) (budget : ℕ → ℝ) :
    (isomorphs : List Entry) → Prop
  | bigbang : IsomorphismE χ budget []
  | next (before : IsomorphismE χ budget isomorphs)
      (conserve : (((lastEntry isomorphs).2.2.2.2.2 +
        spin (isomorphs.length + 1) * walk isomorphs.length : ℤ) : ℝ) ≤ budget (isomorphs.length + 1)) :
      IsomorphismE χ budget (isomorphs ++ [(isomorphs.length + 1,
        ((spin (isomorphs.length + 1) : ℤ) : Quaternion ℝ),
        (lastEntry isomorphs).2.2.1 + ((spin (isomorphs.length + 1) : ℤ) : Quaternion ℝ),
        χ ((isomorphs.length + 1 : ℕ) : ZMod q),
        (lastEntry isomorphs).2.2.2.2.1 + spin (isomorphs.length + 1) ^ 2,
        (lastEntry isomorphs).2.2.2.2.2 + spin (isomorphs.length + 1) * walk isomorphs.length)])

/-- What the arithmetic says entry `t` holds. -/
noncomputable def entryAt {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℕ) : Entry :=
  (t, ((spin t : ℤ) : Quaternion ℝ), ((walk t : ℤ) : Quaternion ℝ), χ ((t : ℕ) : ZMod q),
    count t, pairs t)

theorem count_succ (n : ℕ) : count (n + 1) = count n + spin (n + 1) ^ 2 := by
  unfold count; rw [Finset.sum_Icc_succ_top (by omega)]

theorem pairs_succ (n : ℕ) : pairs (n + 1) = pairs n + spin (n + 1) * walk n := by
  unfold pairs; rw [Finset.sum_Icc_succ_top (by omega)]; simp

/-- **The ledger is exact.** Every list the rule reaches is the arithmetic history: entry `i` holds
tick `i + 1`, its spin, the force, the phase, the count and the pairs. -/
theorem reachable_eq {q : ℕ} {χ : DirichletCharacter ℂ q} {budget : ℕ → ℝ} {h : List Entry}
    (hh : IsomorphismE χ budget h) :
    h = (List.range h.length).map (fun i => entryAt χ (i + 1)) := by
  induction hh with
  | bigbang => simp
  | @next h hh conserve ih =>
    have hlast : (lastEntry h).2.2.1 = ((walk h.length : ℤ) : Quaternion ℝ) ∧
        (lastEntry h).2.2.2.2.1 = count h.length ∧ (lastEntry h).2.2.2.2.2 = pairs h.length := by
      by_cases hz : h.length = 0
      · have he : h = [] := List.eq_nil_of_length_eq_zero hz
        subst he
        simp [lastEntry, walk, count, pairs]
      · have hpos : h.length - 1 < h.length := by omega
        have hget : lastEntry h = entryAt χ (h.length - 1 + 1) := by
          unfold lastEntry
          rw [List.getD_eq_getElem _ _ hpos]
          conv_lhs => rw [List.getElem_of_eq ih (by simpa using hpos)]
          simp
        rw [hget, Nat.sub_add_cancel (by omega)]
        exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hf, hc, hp⟩ := hlast
    rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, ← ih]
    congr 1
    simp only [List.map_cons, List.map_nil, entryAt]
    rw [hf, hc, hp, walk_succ, count_succ, pairs_succ]
    push_cast
    rfl

/-- **Energy, exactly.** On every list the rule reaches, force² = count + 2·pairs. -/
theorem energy_ledger (n : ℕ) : walk n ^ 2 = count n + 2 * pairs n := walk_sq n

/-- **The conservation law holds on every reachable list.** -/
theorem conserved {q : ℕ} {χ : DirichletCharacter ℂ q} {budget : ℕ → ℝ} {h : List Entry}
    (hh : IsomorphismE χ budget h) : ∀ n, 1 ≤ n → n ≤ h.length → (pairs n : ℝ) ≤ budget n := by
  induction hh with
  | bigbang => intro n h1 h2; simp at h2; omega
  | @next h hh conserve ih =>
    intro n h1 h2
    rw [List.length_append, List.length_singleton] at h2
    by_cases hn : n ≤ h.length
    · exact ih n h1 hn
    · have hn' : n = h.length + 1 := by omega
      subst hn'
      have hp : (lastEntry h).2.2.2.2.2 = pairs h.length := by
        by_cases hz : h.length = 0
        · have he : h = [] := List.eq_nil_of_length_eq_zero hz
          subst he
          simp [lastEntry, pairs]
        · have hpos : h.length - 1 < h.length := by omega
          have hget : lastEntry h = entryAt χ (h.length - 1 + 1) := by
            unfold lastEntry
            rw [List.getD_eq_getElem _ _ hpos]
            conv_lhs => rw [List.getElem_of_eq (reachable_eq hh) (by simpa using hpos)]
            simp
          rw [hget, Nat.sub_add_cancel (by omega)]
          rfl
      rw [hp, ← pairs_succ] at conserve
      exact conserve

/-- **The rule never gets stuck exactly when the arithmetic obeys the law.** -/
theorem live_iff {q : ℕ} (χ : DirichletCharacter ℂ q) (budget : ℕ → ℝ) :
    (∀ n : ℕ, ∃ h, IsomorphismE χ budget h ∧ h.length = n) ↔
      ∀ n : ℕ, 1 ≤ n → (pairs n : ℝ) ≤ budget n := by
  constructor
  · intro hlive n hn
    obtain ⟨h, hh, hlen⟩ := hlive n
    exact conserved hh n hn (by omega)
  · intro hlaw n
    induction n with
    | zero => exact ⟨[], IsomorphismE.bigbang, rfl⟩
    | succ n ih =>
      obtain ⟨h, hh, hlen⟩ := ih
      have hp : (lastEntry h).2.2.2.2.2 = pairs h.length := by
        by_cases hz : h.length = 0
        · have he : h = [] := List.eq_nil_of_length_eq_zero hz
          subst he
          simp [lastEntry, pairs]
        · have hpos : h.length - 1 < h.length := by omega
          have hget : lastEntry h = entryAt χ (h.length - 1 + 1) := by
            unfold lastEntry
            rw [List.getD_eq_getElem _ _ hpos]
            conv_lhs => rw [List.getElem_of_eq (reachable_eq hh) (by simpa using hpos)]
            simp
          rw [hget, Nat.sub_add_cancel (by omega)]
          rfl
      refine ⟨_, IsomorphismE.next hh ?_, by simp [hlen]⟩
      rw [hp, ← pairs_succ]
      exact hlaw (h.length + 1) (by omega)

/-- **If the rule with the conservation law never gets stuck, the Riemann Hypothesis follows.**
The budget at tick `t` is `C · t^(1 + 2ε)`, for every `ε > 0` with some `C`. -/
theorem RH_of_live {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hlive : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      ∃ h, IsomorphismE χ (fun t => C * (t : ℝ) ^ (1 + 2 * ε)) h ∧ h.length = n) :
    RiemannHypothesis := by
  apply Benchmarks.rh_of_spin_bound
  intro ε hε
  obtain ⟨C, hC⟩ := hlive ε hε
  have hlaw := (live_iff χ _).mp hC
  refine ⟨Real.sqrt (1 + 2 * |C|), fun n => ?_⟩
  rw [tickForce_eq_walk, Complex.norm_intCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [walk]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set p : ℝ := (n : ℝ) ^ (1 / 2 + ε) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn0 _
  have hpp : p ^ 2 = (n : ℝ) ^ (1 + 2 * ε) := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; congr 1; push_cast; ring
  have hsq : ((walk n : ℤ) : ℝ) ^ 2 = (count n : ℝ) + 2 * (pairs n : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (walk_sq n)
  have hcount : (count n : ℝ) ≤ (n : ℝ) ^ (1 + 2 * ε) := by
    have h1 : (count n : ℝ) ≤ n := by exact_mod_cast count_le n
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ (1 + 2 * ε) := by
      have := Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + 2 * ε by linarith)
      simpa using this
    linarith
  have hpair : (pairs n : ℝ) ≤ |C| * (n : ℝ) ^ (1 + 2 * ε) :=
    (hlaw n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn0 _))
  have hbound : ((walk n : ℤ) : ℝ) ^ 2 ≤ (1 + 2 * |C|) * p ^ 2 := by
    rw [hsq, hpp]; nlinarith [abs_nonneg C]
  have := Real.abs_le_sqrt hbound
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hp0] at this

end N

#print axioms N.reachable_eq
#print axioms N.conserved
#print axioms N.live_iff
#print axioms N.RH_of_live
