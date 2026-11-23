import ClassBound
import PrimeNumberTheoremAnd.Erdos970.MellinCalculus
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unsmoothing: the sharp Mertens sum against a PNT+ `Smooth1` cutoff

`mertens_sub_smoothed` : with PNT+'s smoothed cutoff `Smooth1 ν ε` (support of `ν` in `[1/2, 2]`,
`ν ≥ 0`, mass one, `0 < ε < 1`) and `X ≥ 1`,

`|M(⌊X⌋) − Σ_{n ≤ 2X} μ(n) · Smooth1 ν ε (n/X)| ≤ 3 log 2 · ε X + 1`.

Only PNT+'s transition lemmas `Smooth1Properties_below/above` and `0 ≤ Smooth1 ≤ 1` are used.
-/

open Finset
open NoPriors (M)

namespace Littlewood

/-- Naturals strictly between `A ≥ 0` and `B ≥ A` number at most `B − A + 1`. -/
theorem card_between_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (S : Finset ℕ) :
    ((S.filter (fun n : ℕ => A < n ∧ (n : ℝ) < B)).card : ℝ) ≤ B - A + 1 := by
  have hsub : S.filter (fun n : ℕ => A < n ∧ (n : ℝ) < B) ⊆ Ioo ⌊A⌋₊ ⌈B⌉₊ := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_Ioo]
    constructor
    · have h1 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA
      have h2 : (⌊A⌋₊ : ℝ) < n := lt_of_le_of_lt h1 hn.2.1
      exact_mod_cast h2
    · have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      have h2 : (n : ℝ) < ⌈B⌉₊ := lt_of_lt_of_le hn.2.2 h1
      exact_mod_cast h2
  have hcard := card_le_card hsub
  rw [Nat.card_Ioo] at hcard
  have hceil : (⌈B⌉₊ : ℝ) < B + 1 := Nat.ceil_lt_add_one (le_trans hA hAB)
  have hfloor : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A
  by_cases hle : ⌈B⌉₊ ≤ ⌊A⌋₊ + 1
  · have : ⌈B⌉₊ - ⌊A⌋₊ - 1 = 0 := by omega
    rw [this] at hcard
    have h0 : (S.filter (fun n : ℕ => A < n ∧ (n : ℝ) < B)).card = 0 := by omega
    rw [h0]
    push_cast
    linarith
  · push Not at hle
    have hcast : ((⌈B⌉₊ - ⌊A⌋₊ - 1 : ℕ) : ℝ) = (⌈B⌉₊ : ℝ) - ⌊A⌋₊ - 1 := by
      have h1 : ⌊A⌋₊ + 1 ≤ ⌈B⌉₊ := hle.le
      rw [Nat.sub_sub, Nat.cast_sub h1]
      push_cast
      ring
    have : ((S.filter (fun n : ℕ => A < n ∧ (n : ℝ) < B)).card : ℝ) ≤
        ((⌈B⌉₊ - ⌊A⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [hcast] at this
    linarith

/-- **Unsmoothing.** The sharp Mertens sum differs from its `Smooth1`-smoothed version by at most
the number of integers in the transition band, `≤ 3 log 2 · ε X + 1`. -/
theorem mertens_sub_smoothed {ν : ℝ → ℝ} (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (mass_one : ∫ x in Set.Ioi 0, ν x / x = 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {X : ℝ} (hX : 1 ≤ X) :
    |(M ⌊X⌋₊ : ℝ) -
        ∑ n ∈ Icc 1 ⌊2 * X⌋₊, (ArithmeticFunction.moebius n : ℝ) * Erdos970.Smooth1 ν ε (n / X)|
      ≤ 3 * Real.log 2 * ε * X + 1 := by
  obtain ⟨c₁, hc₁, hc₁eq, hbelow⟩ := Erdos970.Smooth1Properties_below suppν mass_one
  obtain ⟨c₂, hc₂, hc₂eq, habove⟩ := Erdos970.Smooth1Properties_above suppν
  have hXpos : 0 < X := by linarith
  have hεpos : 0 < ε := hε.1
  set N := ⌊2 * X⌋₊ with hN
  -- the sharp sum as a sum over `Icc 1 N` with an indicator
  have hM : (M ⌊X⌋₊ : ℝ) =
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * (if (n : ℝ) ≤ X then 1 else 0) := by
    have hsub : Icc 1 ⌊X⌋₊ = (Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ X) := by
      ext n
      simp only [mem_Icc, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        have hnX : (n : ℝ) ≤ X := (Nat.le_floor_iff hXpos.le).mp h2
        refine ⟨⟨h1, ?_⟩, hnX⟩
        apply Nat.le_floor
        linarith
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, Nat.le_floor h3⟩
    rw [M, hsub, sum_filter]
    push_cast
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hM, ← sum_sub_distrib]
  -- each term is bounded by the band indicator
  have hterm : ∀ n ∈ Icc 1 N,
      |(ArithmeticFunction.moebius n : ℝ) * (if (n : ℝ) ≤ X then 1 else 0) -
          (ArithmeticFunction.moebius n : ℝ) * Erdos970.Smooth1 ν ε (n / X)| ≤
        if (1 - c₁ * ε) * X < n ∧ (n : ℝ) < (1 + c₂ * ε) * X then 1 else 0 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by
      have := (mem_Icc.mp hn).1
      exact_mod_cast this
    have hnX : 0 < (n : ℝ) / X := div_pos (by linarith) hXpos
    have hS0 := Erdos970.Smooth1Nonneg νnonneg hnX hεpos
    have hS1 := Erdos970.Smooth1LeOne νnonneg mass_one hεpos hnX
    have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [← mul_sub, abs_mul]
    have hcXpos : 0 < c₁ * ε * X := mul_pos (mul_pos hc₁ hεpos) hXpos
    have hc2Xpos : 0 < c₂ * ε * X := mul_pos (mul_pos hc₂ hεpos) hXpos
    by_cases hband : (1 - c₁ * ε) * X < n ∧ (n : ℝ) < (1 + c₂ * ε) * X
    · rw [ite_eq_left hband]
      have hdiff : |(if (n : ℝ) ≤ X then (1 : ℝ) else 0) - Erdos970.Smooth1 ν ε (n / X)| ≤ 1 := by
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      calc |(ArithmeticFunction.moebius n : ℝ)| *
            |(if (n : ℝ) ≤ X then (1 : ℝ) else 0) - Erdos970.Smooth1 ν ε (n / X)|
          ≤ 1 * 1 := mul_le_mul hmu hdiff (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [ite_eq_right hband]
      by_cases hlow : (n : ℝ) ≤ (1 - c₁ * ε) * X
      · have hnle : (n : ℝ) ≤ X := by
          have : (1 - c₁ * ε) * X = X - c₁ * ε * X := by ring
          linarith
        have hS : Erdos970.Smooth1 ν ε (n / X) = 1 := by
          apply hbelow ε (n / X) hεpos hnX
          rw [div_le_iff₀ hXpos]
          exact hlow
        rw [ite_eq_left hnle, hS]
        simp
      · push Not at hlow
        have hhigh : (1 + c₂ * ε) * X ≤ n := by
          by_contra hc
          push Not at hc
          exact hband ⟨hlow, hc⟩
        have hnX' : ¬ (n : ℝ) ≤ X := by
          have : (1 + c₂ * ε) * X = X + c₂ * ε * X := by ring
          intro h
          linarith
        have hS : Erdos970.Smooth1 ν ε (n / X) = 0 := by
          apply habove ε (n / X) hε
          rw [le_div_iff₀ hXpos]
          exact hhigh
        rw [ite_eq_right hnX', hS]
        simp
  calc |∑ n ∈ Icc 1 N, ((ArithmeticFunction.moebius n : ℝ) * (if (n : ℝ) ≤ X then 1 else 0) -
          (ArithmeticFunction.moebius n : ℝ) * Erdos970.Smooth1 ν ε (n / X))|
      ≤ ∑ n ∈ Icc 1 N, |(ArithmeticFunction.moebius n : ℝ) * (if (n : ℝ) ≤ X then 1 else 0) -
          (ArithmeticFunction.moebius n : ℝ) * Erdos970.Smooth1 ν ε (n / X)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N,
          (if (1 - c₁ * ε) * X < n ∧ (n : ℝ) < (1 + c₂ * ε) * X then (1 : ℝ) else 0) :=
        sum_le_sum hterm
    _ = (((Icc 1 N).filter
          (fun n : ℕ => (1 - c₁ * ε) * X < n ∧ (n : ℝ) < (1 + c₂ * ε) * X)).card : ℝ) := by
        rw [← sum_filter]
        simp
    _ ≤ (1 + c₂ * ε) * X - (1 - c₁ * ε) * X + 1 := by
        have hc1 : c₁ * ε < 1 := by
          rw [hc₁eq]
          have hl : Real.log 2 < 1 := by
            have := Real.log_two_lt_d9
            linarith
          have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          nlinarith [hε.2]
        apply card_between_le
        · have : 0 ≤ 1 - c₁ * ε := by linarith
          exact mul_nonneg this hXpos.le
        · have h3 : 0 < (c₁ + c₂) * ε * X := mul_pos (mul_pos (add_pos hc₁ hc₂) hεpos) hXpos
          have : (1 + c₂ * ε) * X - (1 - c₁ * ε) * X = (c₁ + c₂) * ε * X := by ring
          linarith
    _ = 3 * Real.log 2 * ε * X + 1 := by
        rw [hc₁eq] at *
        rw [hc₂eq]
        ring

end Littlewood

#print axioms Littlewood.mertens_sub_smoothed
