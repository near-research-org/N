import InverseStacking
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.PSeries

open ArithmeticFunction Finset

namespace N.CharacterWalk

def twist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f : ArithmeticFunction ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n => χ n * (f n : ℂ), by simp⟩

theorem twist_apply {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f : ArithmeticFunction ℤ) (n : ℕ) :
    twist χ f n = χ n * (f n : ℂ) := rfl

theorem twist_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℤ) :
    twist χ (f * g) = twist χ f * twist χ g := by
  ext n
  simp only [twist_apply, mul_apply, Int.cast_sum, Int.cast_mul, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, map_mul]
  ring

def mertens {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 N, χ n * (moebius n : ℂ)

def liouvilleWalk {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 N, χ n * (liouville n : ℂ)

theorem sum_twist_onSquares {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, twist χ (onSquares f * g) n =
      ∑ u ∈ Ioc 0 (Nat.sqrt N), χ u ^ 2 * (f u : ℂ) *
        ∑ m ∈ Ioc 0 (N / (u * u)), χ m * (g m : ℂ) := by
  rw [twist_mul, sum_Ioc_mul_eq_sum_sum]
  simp_rw [twist_apply, onSquares_apply, Int.cast_ite, Int.cast_zero,
    mul_ite, mul_zero, ite_mul, zero_mul]
  rw [← sum_filter, squares_Ioc,
    sum_image (fun a _ b _ hab => Nat.mul_self_inj.mp hab)]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.sqrt_eq, Nat.cast_mul, map_mul]
  ring

theorem liouvilleWalk_stacks {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    liouvilleWalk χ N =
      ∑ u ∈ Ioc 0 (Nat.sqrt N), χ u ^ 2 * mertens χ (N / (u * u)) := by
  have h := sum_twist_onSquares χ (zeta : ArithmeticFunction ℤ) moebius N
  rw [onSquares_zeta, unfold_eq_liouville] at h
  rw [liouvilleWalk]
  change (∑ n ∈ Ioc 0 N, twist χ liouville n) = _
  rw [h]
  refine sum_congr rfl fun u hu => ?_
  have hu0 : u ≠ 0 := (mem_Ioc.mp hu).1.ne'
  simp [mertens, hu0]

theorem mertens_unstacks {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    mertens χ N =
      ∑ u ∈ Ioc 0 (Nat.sqrt N), χ u ^ 2 * (moebius u : ℂ) *
        liouvilleWalk χ (N / (u * u)) := by
  have h := sum_twist_onSquares χ moebius liouville N
  rw [moebius_eq_unstack] at h
  exact h

theorem square_stack_bound (w g : ℕ → ℂ) (hw : ∀ u, ‖w u‖ ≤ 1)
    (hg0 : g 0 = 0) {a : ℝ} (ha : 1 / 2 < a)
    (h : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ‖g N‖ ≤ C * (N : ℝ) ^ a) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ‖∑ u ∈ Ioc 0 (Nat.sqrt N), w u * g (N / (u * u))‖ ≤
        C * (N : ℝ) ^ a := by
  obtain ⟨C, hC⟩ := h
  have ha0 : 0 < a := by linarith
  set S : ℝ := ∑' u : ℕ, ((u : ℝ) ^ (2 * a))⁻¹
  have hsum : Summable (fun u : ℕ => ((u : ℝ) ^ (2 * a))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hC' : ∀ m : ℕ, ‖g m‖ ≤ max C 0 * (m : ℝ) ^ a := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hg0, Real.zero_rpow ha0.ne']
    · exact (hC m hm).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨max C 0 * S, fun N _ => ?_⟩
  calc ‖∑ u ∈ Ioc 0 (Nat.sqrt N), w u * g (N / (u * u))‖
      ≤ ∑ u ∈ Ioc 0 (Nat.sqrt N), ‖w u * g (N / (u * u))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ u ∈ Ioc 0 (Nat.sqrt N),
        max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
      refine sum_le_sum fun u hu => ?_
      have hu0 : (0 : ℝ) < u := by exact_mod_cast (mem_Ioc.mp hu).1
      have hdiv : ((N / (u * u) : ℕ) : ℝ) ≤
          (N : ℝ) / ((u : ℝ) * u) := by
        simpa using (Nat.cast_div_le (α := ℝ) (m := N) (n := u * u))
      have hpow : ((N / (u * u) : ℕ) : ℝ) ^ a ≤
          (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
        calc ((N / (u * u) : ℕ) : ℝ) ^ a
              ≤ ((N : ℝ) / ((u : ℝ) * u)) ^ a :=
                Real.rpow_le_rpow (by positivity) hdiv ha0.le
          _ = (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
            rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
              ← sq, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
            norm_num [mul_comm]
      rw [norm_mul]
      calc ‖w u‖ * ‖g (N / (u * u))‖
          ≤ 1 * (max C 0 * ((N / (u * u) : ℕ) : ℝ) ^ a) :=
            mul_le_mul (hw u) (hC' _) (norm_nonneg _) zero_le_one
        _ ≤ max C 0 * (N : ℝ) ^ a * ((u : ℝ) ^ (2 * a))⁻¹ := by
          rw [one_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    _ = max C 0 * (N : ℝ) ^ a *
        ∑ u ∈ Ioc 0 (Nat.sqrt N), ((u : ℝ) ^ (2 * a))⁻¹ := by rw [mul_sum]
    _ ≤ max C 0 * (N : ℝ) ^ a * S := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hsum.sum_le_tsum _ (fun u _ => by positivity)
    _ = max C 0 * S * (N : ℝ) ^ a := by ring

theorem character_square_norm_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℕ) :
    ‖χ u ^ 2‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)

theorem liouvilleWalk_bound_of_mertens {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a : ℝ} (ha : 1 / 2 < a)
    (h : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ‖mertens χ N‖ ≤ C * (N : ℝ) ^ a) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ‖liouvilleWalk χ N‖ ≤ C * (N : ℝ) ^ a := by
  obtain ⟨C, hC⟩ := square_stack_bound (fun u => χ u ^ 2) (mertens χ)
    (character_square_norm_le_one χ) (by simp [mertens]) ha h
  exact ⟨C, fun N hN => by rw [liouvilleWalk_stacks]; exact hC N hN⟩

theorem mertens_bound_of_liouvilleWalk {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a : ℝ} (ha : 1 / 2 < a)
    (h : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ‖liouvilleWalk χ N‖ ≤ C * (N : ℝ) ^ a) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ‖mertens χ N‖ ≤ C * (N : ℝ) ^ a := by
  have hw : ∀ u : ℕ, ‖χ u ^ 2 * (moebius u : ℂ)‖ ≤ 1 := by
    intro u
    rw [norm_mul]
    have hmu : ‖(moebius u : ℂ)‖ ≤ 1 := by
      have hreal : ((|moebius u| : ℤ) : ℝ) ≤ (1 : ℝ) := by
        exact_mod_cast abs_moebius_le_one (n := u)
      simpa only [Complex.norm_intCast, Int.cast_abs] using hreal
    exact (mul_le_mul (character_square_norm_le_one χ u) hmu
      (norm_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨C, hC⟩ := square_stack_bound (fun u => χ u ^ 2 * (moebius u : ℂ))
    (liouvilleWalk χ) hw (by simp [liouvilleWalk]) ha h
  exact ⟨C, fun N hN => by rw [mertens_unstacks]; exact hC N hN⟩

#print axioms twist_mul
#print axioms liouvilleWalk_stacks
#print axioms mertens_unstacks
#print axioms liouvilleWalk_bound_of_mertens
#print axioms mertens_bound_of_liouvilleWalk

end N.CharacterWalk
