import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-! Artin's first digit: for any N there is a prime ring past N on which 2 is not a
square (2's `τ2` digit is away from home). Construction: x = product of the first N
odd numbers; every glyph of x² + 2 avoids the gears up to N, and one of them is
3 or 5 mod 8. -/

/-- Words built only from glyphs that are ±1 mod 8 are themselves ±1 mod 8. -/
theorem pm_one_closed (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) : n % 8 = 1 ∨ n % 8 = 7 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => left; rfl
  | prime p hp => exact h p hp dvd_rfl
  | mul a b iha ihb =>
    have ha : a ≠ 0 := left_ne_zero_of_mul hn
    have hb : b ≠ 0 := right_ne_zero_of_mul hn
    have h1 := iha ha (fun p hp hpa => h p hp (dvd_mul_of_dvd_left hpa b))
    have h2 := ihb hb (fun p hp hpb => h p hp (dvd_mul_of_dvd_right hpb a))
    rw [Nat.mul_mod]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

def oddProd (N : ℕ) : ℕ := ∏ k ∈ Finset.range N, (2 * k + 1)

theorem oddProd_odd (N : ℕ) : Odd (oddProd N) := by
  unfold oddProd
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact Odd.mul ih (by exact ⟨n, by ring⟩)

theorem dvd_oddProd {N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p ≤ N) : p ∣ oddProd N := by
  obtain ⟨k, hk⟩ : Odd p := hp.odd_of_ne_two hp2
  unfold oddProd
  rw [hk]
  exact Finset.dvd_prod_of_mem (fun k => 2 * k + 1) (Finset.mem_range.mpr (by omega))

theorem artin_first_digit (N : ℕ) : ∃ p, p.Prime ∧ N < p ∧ ¬ IsSquare (2 : ZMod p) := by
  set x := oddProd N with hx
  have hxodd : Odd x := oddProd_odd N
  set M := x ^ 2 + 2 with hM
  have hMmod : M % 8 = 3 := by
    obtain ⟨k, hk⟩ := hxodd
    rw [hM, hk]
    have : (2 * k + 1) ^ 2 + 2 = 4 * (k * (k + 1)) + 3 := by ring
    rw [this]
    have : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    obtain ⟨j, hj⟩ := this
    rw [hj]; omega
  have hM0 : M ≠ 0 := by omega
  -- some glyph of M is not ±1 mod 8
  obtain ⟨p, hp, hpM, hpmod⟩ : ∃ p, p.Prime ∧ p ∣ M ∧ ¬ (p % 8 = 1 ∨ p % 8 = 7) := by
    by_contra hcon
    push_neg at hcon
    have := pm_one_closed M hM0 (fun p hp hpM => by
      by_contra hne; push_neg at hne
      exact (hcon p hp hpM) |> fun h => by
        rcases Nat.lt_or_ge (p % 8) 8 with _ | _ <;> omega)
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ M := hpM
    omega
  refine ⟨p, hp, ?_, ?_⟩
  · by_contra hle
    push_neg at hle
    have hpx : p ∣ x := dvd_oddProd hp hp2 hle
    have hp_two : p ∣ 2 := by
      have : p ∣ x ^ 2 := dvd_pow hpx (by norm_num)
      have := (Nat.dvd_add_right this).mp hpM
      exact this
    have := Nat.le_of_dvd (by norm_num) hp_two
    have := hp.two_le
    omega
  · haveI := Fact.mk hp
    rw [ZMod.exists_sq_eq_two_iff hp2]
    exact hpmod

#print axioms artin_first_digit
