import ClassBound
import Mathlib.Analysis.PSeries

namespace ThetaStacking

open ArithmeticFunction Finset NoPriors

def GrowthBound (θ : ℝ) (f : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |(f N : ℝ)| ≤ C * (N : ℝ) ^ (θ + ε)

theorem square_stacking_preserves_growth (θ : ℝ) (hθ : 1 / 2 ≤ θ)
    (f g w : ℕ → ℤ) (hf0 : f 0 = 0)
    (hw : ∀ u, |(w u : ℝ)| ≤ 1)
    (hstack : ∀ N, g N = ∑ u ∈ Ioc 0 (Nat.sqrt N), w u * f (N / (u * u)))
    (h : GrowthBound θ f) : GrowthBound θ g := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  set a : ℝ := θ + ε
  have ha : 0 < a := by dsimp [a]; linarith
  set S : ℝ := ∑' u : ℕ, ((u : ℝ) ^ (2 * a))⁻¹
  have hsum : Summable (fun u : ℕ => ((u : ℝ) ^ (2 * a))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by dsimp [a]; linarith)
  refine ⟨max C 0 * S, fun N hN => ?_⟩
  have hC' : ∀ m : ℕ, |(f m : ℝ)| ≤ max C 0 * (m : ℝ) ^ a := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hf0, Real.zero_rpow ha.ne']
    · exact (hC m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [hstack, Int.cast_sum]
  calc |∑ u ∈ Ioc 0 (Nat.sqrt N), ((w u * f (N / (u * u)) : ℤ) : ℝ)|
      ≤ ∑ u ∈ Ioc 0 (Nat.sqrt N), |((w u * f (N / (u * u)) : ℤ) : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Ioc 0 (Nat.sqrt N), max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
        refine sum_le_sum fun u hu => ?_
        have hu0 : (0 : ℝ) < u := by simp at hu; exact_mod_cast hu.1
        rw [Int.cast_mul, abs_mul]
        have hdiv : ((N / (u * u) : ℕ) : ℝ) ≤ (N : ℝ) / ((u : ℝ) * u) := by
          have := Nat.cast_div_le (α := ℝ) (m := N) (n := u * u)
          simpa using this
        have hpow : ((N / (u * u) : ℕ) : ℝ) ^ a ≤ (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
          calc ((N / (u * u) : ℕ) : ℝ) ^ a ≤ ((N : ℝ) / ((u : ℝ) * u)) ^ a :=
                Real.rpow_le_rpow (by positivity) hdiv ha.le
            _ = (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
                rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
                  ← sq, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
                norm_num [mul_comm]
        calc |(w u : ℝ)| * |(f (N / (u * u)) : ℝ)|
            ≤ 1 * (max C 0 * ((N / (u * u) : ℕ) : ℝ) ^ a) :=
              mul_le_mul (hw u) (hC' _) (abs_nonneg _) zero_le_one
          _ ≤ max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
              rw [one_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    _ = max C 0 * (N : ℝ) ^ a * ∑ u ∈ Ioc 0 (Nat.sqrt N), ((u : ℝ) ^ (2 * a))⁻¹ := by
        rw [mul_sum]
    _ ≤ max C 0 * (N : ℝ) ^ a * S := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum.sum_le_tsum _ (fun u _ => by positivity)
    _ = max C 0 * S * (N : ℝ) ^ a := by ring

theorem L_stacks (N : ℕ) :
    L N = ∑ u ∈ Ioc 0 (Nat.sqrt N), M (N / (u * u)) := by
  simp only [M, L, Icc_one_eq_Ioc]
  exact walk_stacks_class_walks N

theorem walkBound_of_classBound (θ : ℝ) (hθ : 1 / 2 ≤ θ)
    (h : GrowthBound θ M) : GrowthBound θ L := by
  apply square_stacking_preserves_growth θ hθ M L (fun _ => 1)
    (by simp [M]) (by intro u; norm_num) ?_ h
  intro N
  simpa only [one_mul] using L_stacks N

theorem classBound_of_walkBound (θ : ℝ) (hθ : 1 / 2 ≤ θ)
    (h : GrowthBound θ L) : GrowthBound θ M := by
  apply square_stacking_preserves_growth θ hθ L M moebius L_zero ?_ M_unstacks h
  intro u
  have := abs_moebius_le_one (n := u)
  exact_mod_cast this

theorem walkBound_iff_classBound (θ : ℝ) (hθ : 1 / 2 ≤ θ) :
    GrowthBound θ L ↔ GrowthBound θ M :=
  ⟨classBound_of_walkBound θ hθ, walkBound_of_classBound θ hθ⟩

end ThetaStacking

#print axioms ThetaStacking.square_stacking_preserves_growth
#print axioms ThetaStacking.walkBound_of_classBound
#print axioms ThetaStacking.walkBound_iff_classBound
