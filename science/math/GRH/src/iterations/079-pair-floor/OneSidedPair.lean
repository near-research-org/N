import PairFloor
import OneSidedFinal
import Mathlib.Analysis.PSeries

open ArithmeticFunction Finset NoPriors

namespace N.PairFloor

def LowerPairBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    -C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (Q N : ℝ)

def OneSidedClassBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    (M N : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

theorem M_le_cutoff (N : ℕ) : M N ≤ (N : ℤ) := by
  calc
    M N ≤ ∑ n ∈ Ioc 0 N, (1 : ℤ) := by
      apply sum_le_sum
      intro n hn
      exact (le_abs_self _).trans (abs_moebius_le_one (n := n))
    _ = N := by simp

theorem class_bound_of_pair_lower (h : LowerPairBound) : OneSidedClassBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C + 2, fun N hN => ?_⟩
  have hid : (M N : ℝ) = 2 * (M (Nat.sqrt N) : ℝ) - (Q N : ℝ) := by
    exact_mod_cast pair_floor_identity N
  have hm : (M (Nat.sqrt N) : ℝ) ≤ (Nat.sqrt N : ℝ) := by
    exact_mod_cast M_le_cutoff (Nat.sqrt N)
  have hs : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    simpa only [nthRoot_two_eq_sqrt, Nat.cast_ofNat] using root_le_rpow 2 N (by decide)
  have hp : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  have hq := hC N hN
  nlinarith

theorem L_stacks_pair_M (N : ℕ) :
    L N = ∑ u ∈ Ioc 0 (Nat.sqrt N), M (N / (u * u)) := by
  simp only [M, L, Icc_one_eq_Ioc]
  exact walk_stacks_class_walks N

theorem walk_bound_of_class_upper (h : OneSidedClassBound) : OneSidedWalkBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  set a : ℝ := 1 / 2 + ε
  have ha : 0 < a := by dsimp [a]; linarith
  set S : ℝ := ∑' u : ℕ, ((u : ℝ) ^ (2 * a))⁻¹
  have hsum : Summable (fun u : ℕ => ((u : ℝ) ^ (2 * a))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by dsimp [a]; linarith)
  refine ⟨max C 0 * S, fun N hN => ?_⟩
  have hC' : ∀ m : ℕ, (M m : ℝ) ≤ max C 0 * (m : ℝ) ^ a := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [M, Real.zero_rpow ha.ne']
    · exact (hC m hm).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [L_stacks_pair_M, Int.cast_sum]
  calc
    ∑ u ∈ Ioc 0 (Nat.sqrt N), (M (N / (u * u)) : ℝ)
        ≤ ∑ u ∈ Ioc 0 (Nat.sqrt N),
            max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
      refine sum_le_sum fun u hu => ?_
      have hu0 : (0 : ℝ) < u := by simp at hu; exact_mod_cast hu.1
      have hdiv : ((N / (u * u) : ℕ) : ℝ) ≤ (N : ℝ) / ((u : ℝ) * u) := by
        have := Nat.cast_div_le (α := ℝ) (m := N) (n := u * u)
        simpa using this
      have hpow : ((N / (u * u) : ℕ) : ℝ) ^ a ≤
          (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
        calc
          ((N / (u * u) : ℕ) : ℝ) ^ a ≤ ((N : ℝ) / ((u : ℝ) * u)) ^ a :=
            Real.rpow_le_rpow (by positivity) hdiv ha.le
          _ = (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
            rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
              ← sq, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
            norm_num [mul_comm]
      calc
        (M (N / (u * u)) : ℝ) ≤ max C 0 * ((N / (u * u) : ℕ) : ℝ) ^ a := hC' _
        _ ≤ max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    _ = max C 0 * (N : ℝ) ^ a *
        ∑ u ∈ Ioc 0 (Nat.sqrt N), ((u : ℝ) ^ (2 * a))⁻¹ := by rw [mul_sum]
    _ ≤ max C 0 * (N : ℝ) ^ a * S := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hsum.sum_le_tsum _ (fun u _ => by positivity)
    _ = max C 0 * S * (N : ℝ) ^ a := by ring

theorem RH_of_pair_lower_bound (h : LowerPairBound) : RiemannHypothesis :=
  RH_of_oneSided_walk (walk_bound_of_class_upper (class_bound_of_pair_lower h))

#print axioms class_bound_of_pair_lower
#print axioms walk_bound_of_class_upper
#print axioms RH_of_pair_lower_bound

end N.PairFloor
