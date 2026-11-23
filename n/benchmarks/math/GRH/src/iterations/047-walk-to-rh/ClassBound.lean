import InverseStacking
import NoPriors
import Mathlib.Analysis.PSeries

/-! The direction walk's bound passes to the class walk through the inverse
stacking: every see-through word UU contributes at most the walk at N / UU, and
the see-through words thin out fast enough (Σ 1/U^(1+2ε) converges). -/

open ArithmeticFunction Finset NoPriors

/-- The class (Mertens) walk. -/
def NoPriors.M (N : ℕ) : ℤ := ∑ n ∈ Icc 1 N, moebius n

theorem Icc_one_eq_Ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n; simp only [mem_Icc, mem_Ioc]; omega

theorem M_unstacks (N : ℕ) :
    M N = ∑ u ∈ Ioc 0 (Nat.sqrt N), moebius u * L (N / (u * u)) := by
  simp only [M, L, Icc_one_eq_Ioc]
  exact class_walk_unstacks N

/-- The walk stays within N^(θ+ε) for every ε: walk exponent at most θ. -/
def ThetaBound (θ : ℝ) (f : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |(f N : ℝ)| ≤ C * (N : ℝ) ^ (θ + ε)

theorem thetaBound_half_iff (f : ℕ → ℤ) : ThetaBound (1 / 2) f ↔ EpsilonBound f := Iff.rfl

/-- Any walk exponent θ ≥ 1/2 of the direction walk passes to the class walk. -/
theorem classTheta_of_walkTheta {θ : ℝ} (hθ : 1 / 2 ≤ θ) (h : ThetaBound θ L) :
    ThetaBound θ M := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  set a : ℝ := θ + ε
  have ha : 0 < a := by simp only [a]; linarith
  set S : ℝ := ∑' u : ℕ, ((u : ℝ) ^ (2 * a))⁻¹
  have hsum : Summable (fun u : ℕ => ((u : ℝ) ^ (2 * a))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by simp only [a]; linarith)
  refine ⟨max C 0 * S, fun N hN => ?_⟩
  have hC' : ∀ m : ℕ, |(L m : ℝ)| ≤ max C 0 * (m : ℝ) ^ a := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [L, Real.zero_rpow ha.ne']
    · exact (hC m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [M_unstacks, Int.cast_sum]
  calc |∑ u ∈ Ioc 0 (Nat.sqrt N), ((moebius u * L (N / (u * u)) : ℤ) : ℝ)|
      ≤ ∑ u ∈ Ioc 0 (Nat.sqrt N), |((moebius u * L (N / (u * u)) : ℤ) : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Ioc 0 (Nat.sqrt N), max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
        refine sum_le_sum fun u hu => ?_
        have hu0 : (0 : ℝ) < u := by simp at hu; exact_mod_cast hu.1
        rw [Int.cast_mul, abs_mul]
        have hmu : |((moebius u : ℤ) : ℝ)| ≤ 1 := by
          have := abs_moebius_le_one (n := u)
          exact_mod_cast this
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
        calc |((moebius u : ℤ) : ℝ)| * |(L (N / (u * u)) : ℝ)|
            ≤ 1 * (max C 0 * ((N / (u * u) : ℕ) : ℝ) ^ a) :=
              mul_le_mul hmu (hC' _) (abs_nonneg _) zero_le_one
          _ ≤ max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
              rw [one_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    _ = max C 0 * (N : ℝ) ^ a * ∑ u ∈ Ioc 0 (Nat.sqrt N), ((u : ℝ) ^ (2 * a))⁻¹ := by
        rw [mul_sum]
    _ ≤ max C 0 * (N : ℝ) ^ a * S := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum.sum_le_tsum _ (fun u _ => by positivity)
    _ = max C 0 * S * (N : ℝ) ^ a := by ring

/-- If the direction walk stays within the square scale (up to every N^ε), so does
the class walk. -/
theorem classBound_of_walkBound (h : EpsilonBound L) : EpsilonBound M :=
  classTheta_of_walkTheta le_rfl h

#print axioms classTheta_of_walkTheta
#print axioms classBound_of_walkBound
