import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

namespace NoPriors

theorem root_spec (k N : ℕ) (hk : 1 ≤ k) :
    (Nat.nthRoot k N) ^ k ≤ N ∧ N < (Nat.nthRoot k N + 1) ^ k := by
  exact ⟨Nat.pow_nthRoot_le (Or.inl (by omega)), Nat.lt_pow_nthRoot_add_one (by omega) N⟩

theorem root_exists_unique (k N : ℕ) (hk : 1 ≤ k) :
    ∃! U : ℕ, U ^ k ≤ N ∧ N < (U + 1) ^ k := by
  refine ⟨Nat.nthRoot k N, root_spec k N hk, ?_⟩
  intro U hU
  exact (Nat.nthRoot_eq_of_le_of_lt hU.1 hU.2).symm

theorem root_le_rpow (k N : ℕ) (hk : 1 ≤ k) :
    (Nat.nthRoot k N : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  have hpow : (Nat.nthRoot k N : ℝ) ^ k ≤ (N : ℝ) := by
    exact_mod_cast (root_spec k N hk).1
  have h := Real.rpow_le_rpow (by positivity) hpow
    (show 0 ≤ (k : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hk0] at h
  simpa only [one_div] using h

theorem rpow_lt_root_succ (k N : ℕ) (hk : 1 ≤ k) :
    (N : ℝ) ^ (1 / (k : ℝ)) < (Nat.nthRoot k N : ℝ) + 1 := by
  have hk0 : k ≠ 0 := by omega
  have hpow : (N : ℝ) < ((Nat.nthRoot k N : ℝ) + 1) ^ k := by
    exact_mod_cast (root_spec k N hk).2
  have h := Real.rpow_lt_rpow (by positivity) hpow
    (show 0 < (k : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) hk0] at h
  simpa only [one_div] using h

theorem rpow_le_two_root (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / (k : ℝ)) ≤ 2 * (Nat.nthRoot k N : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hroot : 1 ≤ Nat.nthRoot k N :=
    (Nat.le_nthRoot_iff hk0).mpr (by simpa only [one_pow] using hN)
  have hrootR : (1 : ℝ) ≤ Nat.nthRoot k N := by exact_mod_cast hroot
  have h := rpow_lt_root_succ k N hk
  linarith

theorem nthRoot_two_eq_sqrt (N : ℕ) : Nat.nthRoot 2 N = Nat.sqrt N := by
  exact Nat.nthRoot_eq_of_le_of_lt (Nat.sqrt_le' N) (Nat.lt_succ_sqrt' N)

end NoPriors

namespace NoPriors

def IntegerScaleBound (f : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N : ℕ,
    (f N).natAbs ≤ C * Nat.sqrt N * Nat.nthRoot k N

def EpsilonBound (f : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |(f N : ℝ)| ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

theorem integerScaleBound_iff_epsilonBound_of_root_estimates
    (lower : ∀ k N : ℕ, 1 ≤ k →
      (Nat.nthRoot k N : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)))
    (upper : ∀ k N : ℕ, 1 ≤ k → 1 ≤ N →
      (N : ℝ) ^ (1 / (k : ℝ)) ≤ 2 * (Nat.nthRoot k N : ℝ))
    (sqrt_eq : ∀ N : ℕ, Nat.nthRoot 2 N = Nat.sqrt N)
    (f : ℕ → ℤ) (hf0 : f 0 = 0) :
    IntegerScaleBound f ↔ EpsilonBound f := by
  constructor
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨C, hC⟩ := h (m + 1) (by omega)
    refine ⟨C, ?_⟩
    intro N hN
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by positivity
    have hs : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      simpa only [sqrt_eq, Nat.cast_ofNat] using lower 2 N (by decide)
    have hr := lower (m + 1) N (by omega)
    have hre : (Nat.nthRoot (m + 1) N : ℝ) ≤ (N : ℝ) ^ ε := by
      apply hr.trans
      exact Real.rpow_le_rpow_of_exponent_le hNreal (by exact_mod_cast hm.le)
    have habs : |(f N : ℝ)| ≤ (C : ℝ) * (Nat.sqrt N : ℝ) *
        (Nat.nthRoot (m + 1) N : ℝ) := by
      have hc : ((f N).natAbs : ℝ) ≤ (C : ℝ) * (Nat.sqrt N : ℝ) *
          (Nat.nthRoot (m + 1) N : ℝ) := by exact_mod_cast hC N
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
    calc
      |(f N : ℝ)| ≤ (C : ℝ) * (Nat.sqrt N : ℝ) *
          (Nat.nthRoot (m + 1) N : ℝ) := habs
      _ ≤ (C : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ε := by
        gcongr
      _ = (C : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        rw [Real.rpow_add hNpos]
        ring
  · intro h k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    obtain ⟨C, hC⟩ := h (1 / (k : ℝ)) (one_div_pos.mpr hkpos)
    let D : ℕ := ⌈4 * |C|⌉₊
    refine ⟨D, ?_⟩
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hf0]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (Nat.sqrt N : ℝ) := by
      simpa only [sqrt_eq, Nat.cast_ofNat] using upper 2 N (by decide) hN
    have hr := upper k N hk hN
    have hp : (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / (k : ℝ)) ≤
        4 * (Nat.sqrt N : ℝ) * (Nat.nthRoot k N : ℝ) := by
      rw [Real.rpow_add hNpos]
      calc
        (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (1 / (k : ℝ)) ≤
            (2 * (Nat.sqrt N : ℝ)) * (2 * (Nat.nthRoot k N : ℝ)) := by
          gcongr
        _ = 4 * (Nat.sqrt N : ℝ) * (Nat.nthRoot k N : ℝ) := by ring
    have hD : 4 * |C| ≤ (D : ℝ) := Nat.le_ceil _
    have hb : |(f N : ℝ)| ≤ (D : ℝ) * (Nat.sqrt N : ℝ) *
        (Nat.nthRoot k N : ℝ) := by
      calc
        |(f N : ℝ)| ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / (k : ℝ)) := hC N hN
        _ ≤ |C| * (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / (k : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hNpos.le _)
        _ ≤ |C| * (4 * (Nat.sqrt N : ℝ) * (Nat.nthRoot k N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hp (abs_nonneg C)
        _ = (4 * |C|) * (Nat.sqrt N : ℝ) * (Nat.nthRoot k N : ℝ) := by ring
        _ ≤ (D : ℝ) * (Nat.sqrt N : ℝ) * (Nat.nthRoot k N : ℝ) := by gcongr
    have hb' : ((f N).natAbs : ℝ) ≤ (D : ℝ) * (Nat.sqrt N : ℝ) *
        (Nat.nthRoot k N : ℝ) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hb
    exact_mod_cast hb'

end NoPriors

namespace NoPriors

open ArithmeticFunction

def L (N : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 N, liouville n

def leftover (N : ℕ) : ℕ := (L N).natAbs

def evenWords (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => Even (cardFactors n)

def oddWords (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => Odd (cardFactors n)

@[simp] theorem L_zero : L 0 = 0 := by simp [L]

@[simp] theorem L_one : L 1 = 1 := by simp [L, liouville_apply_one]

theorem L_eq_direction_difference (N : ℕ) :
    L N = ((evenWords N).card : ℤ) - (oddWords N).card := by
  unfold L evenWords oddWords
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [liouville_apply hn0]
  rcases Nat.even_or_odd (cardFactors n) with h | h
  · simp [h, Nat.not_odd_iff_even.mpr h, Even.neg_one_pow h]
  · simp [h, Nat.not_even_iff_odd.mpr h, Odd.neg_one_pow h]

theorem leftover_eq_unmatched_count (N : ℕ) :
    leftover N = (((evenWords N).card : ℤ) - (oddWords N).card).natAbs := by
  rw [leftover, L_eq_direction_difference]

abbrev root_k (k N : ℕ) : ℕ := Nat.nthRoot k N

theorem no_priors_iff_epsilon :
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N : ℕ,
      leftover N ≤ C * Nat.sqrt N * root_k k N) ↔
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(L N : ℝ)| ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)) := by
  exact integerScaleBound_iff_epsilonBound_of_root_estimates
    root_le_rpow rpow_le_two_root nthRoot_two_eq_sqrt L L_zero

theorem word_constant_positive (k C : ℕ)
    (h : ∀ N, leftover N ≤ C * Nat.sqrt N * root_k k N) : 1 ≤ C := by
  simpa [leftover, root_k] using h 1

end NoPriors

#print axioms NoPriors.root_exists_unique
#print axioms NoPriors.leftover_eq_unmatched_count
#print axioms NoPriors.no_priors_iff_epsilon

namespace NoPriors

theorem root_bound_implies_power_bound (f : ℕ → ℕ)
    (h : ∀ j ≥ 1, ∃ C : ℕ, ∀ N,
      f N ≤ C * Nat.sqrt N * Nat.nthRoot j N) :
    ∀ k ≥ 1, ∃ D : ℕ, ∀ N, (f N) ^ (2 * k) ≤ D * N ^ (k + 1) := by
  intro k hk
  have hk2 : 1 ≤ 2 * k := by omega
  obtain ⟨C, hC⟩ := h (2 * k) hk2
  refine ⟨C ^ (2 * k), ?_⟩
  intro N
  calc
    (f N) ^ (2 * k) ≤ (C * Nat.sqrt N * Nat.nthRoot (2 * k) N) ^ (2 * k) :=
      pow_le_pow_left' (hC N) _
    _ = C ^ (2 * k) * (Nat.sqrt N ^ 2) ^ k * Nat.nthRoot (2 * k) N ^ (2 * k) := by
      rw [mul_pow, mul_pow, pow_mul (Nat.sqrt N) 2 k]
    _ ≤ C ^ (2 * k) * N ^ k * N :=
      Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (pow_le_pow_left' (Nat.sqrt_le' N) k))
        (Nat.pow_nthRoot_le (.inl (by omega)))
    _ = C ^ (2 * k) * N ^ (k + 1) := by rw [pow_succ, Nat.mul_assoc]

theorem power_bound_implies_root_bound (f : ℕ → ℕ)
    (h : ∀ k ≥ 1, ∃ D : ℕ, ∀ N, (f N) ^ (2 * k) ≤ D * N ^ (k + 1)) :
    ∀ k ≥ 1, ∃ C : ℕ, ∀ N,
      f N ≤ C * Nat.sqrt N * Nat.nthRoot k N := by
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hk20 : 2 * k ≠ 0 := by omega
  obtain ⟨D, hD⟩ := h k hk
  refine ⟨4 * (D + 1), ?_⟩
  intro N
  by_cases hN : N = 0
  · subst N
    have hf0 : f 0 = 0 := by
      by_contra hf
      have hpos : 0 < (f 0) ^ (2 * k) := pow_pos (by omega) _
      have hz := hD 0
      simp only [zero_pow (by omega : k + 1 ≠ 0), mul_zero] at hz
      omega
    simp [hf0]
  have hs : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hN)
  have hr : 1 ≤ Nat.nthRoot k N :=
    (Nat.le_nthRoot_iff hk0).mpr (by simpa using Nat.one_le_iff_ne_zero.mpr hN)
  have hNs : N ≤ (2 * Nat.sqrt N) ^ 2 :=
    (Nat.lt_succ_sqrt' N).le.trans (pow_le_pow_left' (by omega) 2)
  have hNr : N ≤ (2 * Nat.nthRoot k N) ^ k :=
    (Nat.lt_pow_nthRoot_add_one hk0 N).le.trans (pow_le_pow_left' (by omega) k)
  have hNk : N ^ k ≤ (2 * Nat.sqrt N) ^ (2 * k) := by
    simpa only [pow_mul] using pow_le_pow_left' hNs k
  have hNrr : N ≤ (2 * Nat.nthRoot k N) ^ (2 * k) :=
    hNr.trans (pow_le_pow_right' (by omega) (by omega))
  have hDD : D ≤ (D + 1) ^ (2 * k) :=
    (Nat.le_succ D).trans (le_self_pow (by omega) hk20)
  have hp : (f N) ^ (2 * k) ≤
      (4 * (D + 1) * Nat.sqrt N * Nat.nthRoot k N) ^ (2 * k) := by
    calc
      (f N) ^ (2 * k) ≤ D * N ^ (k + 1) := hD N
      _ = D * N ^ k * N := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ (D + 1) ^ (2 * k) * (2 * Nat.sqrt N) ^ (2 * k) *
          (2 * Nat.nthRoot k N) ^ (2 * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul hDD hNk) hNrr
      _ = ((D + 1) * (2 * Nat.sqrt N) * (2 * Nat.nthRoot k N)) ^ (2 * k) := by
        simp only [mul_pow]
      _ = (4 * (D + 1) * Nat.sqrt N * Nat.nthRoot k N) ^ (2 * k) := by
        congr 1
        ring
  exact (Nat.pow_left_strictMono hk20).le_iff_le.mp hp

theorem root_bound_iff_power_bound (f : ℕ → ℕ) :
    (∀ k ≥ 1, ∃ C : ℕ, ∀ N, f N ≤ C * Nat.sqrt N * Nat.nthRoot k N) ↔
      (∀ k ≥ 1, ∃ D : ℕ, ∀ N, (f N) ^ (2 * k) ≤ D * N ^ (k + 1)) :=
  ⟨root_bound_implies_power_bound f, power_bound_implies_root_bound f⟩

theorem no_priors_iff_power :
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N : ℕ,
      leftover N ≤ C * Nat.sqrt N * root_k k N) ↔
    (∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ,
      leftover N ^ (2 * k) ≤ D * N ^ (k + 1)) :=
  root_bound_iff_power_bound leftover

theorem epsilon_iff_power :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(L N : ℝ)| ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)) ↔
    (∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ,
      leftover N ^ (2 * k) ≤ D * N ^ (k + 1)) :=
  no_priors_iff_epsilon.symm.trans no_priors_iff_power

end NoPriors

#print axioms NoPriors.no_priors_iff_power
#print axioms NoPriors.epsilon_iff_power
