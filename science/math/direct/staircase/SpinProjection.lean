import FTN

/-!
# The spin is a sum of projections

`N.spin n` is `+1`, `-1` or `0`. This file proves that it is the sum of the arrows
`ball n a = e^(iτ·a/n)` over the earlier ticks `a < n` that share no home ball with `n`
(`a.Coprime n`). No new axioms; `FTN.lean` is unchanged.
-/

namespace N.Projection

open Finset

/-- The sum of the primitive `d`-th roots of unity. -/
noncomputable def primSum (d : ℕ) : ℂ := ∑ z ∈ primitiveRoots d ℂ, z

/-- The base arrow of ball `n`: one tick of its turn. -/
noncomputable def step (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem step_pow (n a : ℕ) : step n ^ a = N.ball n (a : ℝ) := by
  unfold step N.ball N.τ
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **A whole lap cancels.** The arrows of ball `n` over one lap sum to zero (to one for ball 1). -/
theorem lap_sum (n : ℕ) (hn : 0 < n) :
    ∑ a ∈ range n, N.ball n (a : ℝ) = if n = 1 then 1 else 0 := by
  have hζ : IsPrimitiveRoot (step n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  simp_rw [← step_pow]
  by_cases h1 : n = 1
  · subst h1; simp
  · simp only [h1, if_false]
    exact hζ.geom_sum_eq_zero (by omega)

theorem sum_divisors_primSum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, primSum d = if n = 1 then 1 else 0 := by
  classical
  have hζ : IsPrimitiveRoot (step n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have : NeZero n := ⟨hn.ne'⟩
  unfold primSum
  rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
    ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  have himg : Polynomial.nthRootsFinset n (1 : ℂ) = (range n).image (fun i => step n ^ i) := by
    ext x
    rw [Polynomial.mem_nthRootsFinset hn, mem_image]
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
      exact ⟨i, mem_range.mpr hi, rfl⟩
    · rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [himg, Finset.sum_image hζ.injOn_pow]
  simp_rw [step_pow]
  exact lap_sum n hn

/-- The primitive `n`-th roots of unity sum to the Möbius arrow of `n`. -/
theorem primSum_eq_moebius (n : ℕ) (hn : 0 < n) :
    primSum n = (ArithmeticFunction.moebius n : ℂ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := primSum) (g := fun n => if n = 1 then 1 else 0)).mp sum_divisors_primSum n hn
  rw [← h, Nat.sum_divisorsAntidiagonal
    (f := fun a b => (ArithmeticFunction.moebius a : ℂ) * (if b = 1 then 1 else 0))]
  rw [Finset.sum_eq_single n]
  · simp [Nat.div_self hn]
  · intro d hd hne
    have hdvd := Nat.dvd_of_mem_divisors hd
    have : n / d ≠ 1 := by
      intro h1
      exact hne (Nat.eq_of_dvd_of_div_eq_one hdvd h1)
    simp [this]
  · intro hnot
    exact absurd (Nat.mem_divisors_self n hn.ne') hnot

/-- **The spin is a sum of projections.** At every tick `n ≥ 1`, the spin is the sum of ball `n`'s
arrow over the earlier ticks that share no home ball with `n`. -/
theorem spin_eq_sum_ball (n : ℕ) (hn : 1 ≤ n) :
    ((N.spin n : ℤ) : ℂ) = ∑ a ∈ (range n).filter (fun a => a.Coprime n), N.ball n (a : ℝ) := by
  classical
  have hn0 : 0 < n := hn
  have hζ : IsPrimitiveRoot (step n) n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have : NeZero n := ⟨hn0.ne'⟩
  rw [N.spin_eq_moebius n hn, ← primSum_eq_moebius n hn0]
  unfold primSum
  have himg : primitiveRoots n ℂ =
      ((range n).filter (fun a => a.Coprime n)).image (fun i => step n ^ i) := by
    ext x
    rw [mem_primitiveRoots hn0, hζ.isPrimitiveRoot_iff, mem_image]
    constructor
    · rintro ⟨i, hi, hc, rfl⟩
      exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hc⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      exact ⟨i, mem_range.mp hi1, hi2, rfl⟩
  rw [himg, Finset.sum_image (hζ.injOn_pow.mono (by
    intro a ha
    exact (mem_filter.mp ha).1))]
  simp_rw [step_pow]

/-- The spin is real: it is the sum of the projections `cos(τ·a/n)`. -/
theorem spin_eq_sum_cos (n : ℕ) (hn : 1 ≤ n) :
    (N.spin n : ℝ) = ∑ a ∈ (range n).filter (fun a => a.Coprime n), Real.cos (N.τ * a / n) := by
  have h := congrArg Complex.re (spin_eq_sum_ball n hn)
  rw [Complex.re_sum] at h
  simp only [Complex.intCast_re] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold N.ball
  have : Complex.I * (N.τ : ℂ) * ((a : ℝ) : ℂ) / (n : ℂ) = ((N.τ * a / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- **The walk is the total arrow of the stranger pairs.** -/
theorem walk_eq_sum_ball (t : ℕ) :
    ((N.walk t : ℤ) : ℂ) =
      ∑ n ∈ Icc 1 t, ∑ a ∈ (range n).filter (fun a => a.Coprime n), N.ball n (a : ℝ) := by
  unfold N.walk
  push_cast
  exact Finset.sum_congr rfl fun n hn => spin_eq_sum_ball n (mem_Icc.mp hn).1

end N.Projection

#print axioms N.Projection.spin_eq_sum_ball
#print axioms N.Projection.spin_eq_sum_cos
#print axioms N.Projection.walk_eq_sum_ball
#print axioms N.Projection.lap_sum
