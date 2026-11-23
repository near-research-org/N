import PairProjection
import PrimeCancellation

namespace N
open Finset

/-- The surviving denominator indices after the proved cancellation at prime 2.
These indices are not asserted to be prime bases. -/
noncomputable def projectionWindow (t : ℕ) : Finset ℕ := by
  classical
  exact (Icc (t / 2 + 1) t).filter (fun n => ¬ 2 ∣ n ∧ Squarefree n)

/-- Repeated prime factors contribute zero; remove them after the prime-2 cancellation. -/
theorem walk_eq_projectionWindow (t : ℕ) :
    walk t = ∑ n ∈ projectionWindow t, spin n := by
  classical
  rw [walk_eq_prime_window Nat.prime_two]
  unfold projectionWindow
  rw [← filter_filter]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases hs : Squarefree n
  · simp [hs]
  · have hnpos : 1 ≤ n := by
      have := (mem_Icc.mp (mem_filter.mp hn).1).1
      omega
    rw [spin_eq_moebius n hnpos, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp [hs]

/-- All projections between the primitive readings with denominators n and m. -/
noncomputable def blockProjection (n m : ℕ) : ℝ :=
  ∑ a ∈ (range n).filter (fun a => a.Coprime n),
    ∑ b ∈ (range m).filter (fun b => b.Coprime m),
      Real.cos (τ * ((a : ℝ) / n - (b : ℝ) / m))

theorem blockProjection_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    blockProjection n m = (spin n : ℝ) * (spin m : ℝ) := by
  have h : (∑ a ∈ (range n).filter (fun a => a.Coprime n), ball n (a : ℝ)) *
      (starRingEnd ℂ) (∑ b ∈ (range m).filter (fun b => b.Coprime m), ball m (b : ℝ)) =
      ∑ a ∈ (range n).filter (fun a => a.Coprime n),
        ∑ b ∈ (range m).filter (fun b => b.Coprime m),
          ball n (a : ℝ) * (starRingEnd ℂ) (ball m (b : ℝ)) := by
    rw [map_sum, sum_mul_sum]
  have hr := congrArg Complex.re h
  rw [← Projection.spin_eq_sum_ball n hn, ← Projection.spin_eq_sum_ball m hm] at hr
  simp only [map_intCast, Complex.re_sum, ball_mul_conj] at hr
  unfold blockProjection
  rw [← hr]
  simp

theorem projectionWindow_pos {n t : ℕ} (hn : n ∈ projectionWindow t) : 1 ≤ n := by
  have := (mem_Icc.mp (mem_filter.mp hn).1).1
  omega

/-- The only retained pairs have distinct denominator indices. -/
noncomputable def crossProjection (t : ℕ) : ℝ :=
  ∑ n ∈ projectionWindow t, ∑ m ∈ (projectionWindow t).erase n, blockProjection n m

theorem pairProjection_split (t : ℕ) :
    pairProjection t =
      (∑ n ∈ projectionWindow t, blockProjection n n) + crossProjection t := by
  have hw : (walk t : ℝ) = ∑ n ∈ projectionWindow t, (spin n : ℝ) := by
    exact_mod_cast walk_eq_projectionWindow t
  rw [pairProjection_eq, hw, sq, sum_mul_sum]
  unfold crossProjection
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  rw [← sum_erase_add _ _ hn, add_comm]
  rw [blockProjection_eq (projectionWindow_pos hn) (projectionWindow_pos hn)]
  congr 1
  apply sum_congr rfl
  intro m hm
  exact (blockProjection_eq (projectionWindow_pos hn)
    (projectionWindow_pos (mem_erase.mp hm).2)).symm

theorem blockProjection_self_le {n : ℕ} (hn : 1 ≤ n) : blockProjection n n ≤ 1 := by
  rw [blockProjection_eq hn hn]
  have h : |(spin n : ℝ)| ≤ 1 := by
    rw [spin_eq_moebius n hn]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have := abs_le.mp h
  nlinarith

/-- After removing repeated factors, each retained self-contribution is exactly one. -/
theorem diagonalProjection_eq_card (t : ℕ) :
    (∑ n ∈ projectionWindow t, blockProjection n n) = (projectionWindow t).card := by
  classical
  calc
    _ = ∑ _n ∈ projectionWindow t, (1 : ℝ) := by
      apply sum_congr rfl
      intro n hn
      have hs : Squarefree n := (mem_filter.mp hn).2.2
      rw [blockProjection_eq (projectionWindow_pos hn) (projectionWindow_pos hn), ← pow_two,
        spin_eq_moebius n (projectionWindow_pos hn)]
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
    _ = _ := by simp

theorem diagonalProjection_le (t : ℕ) :
    (∑ n ∈ projectionWindow t, blockProjection n n) ≤ t := by
  calc
    _ ≤ ∑ _n ∈ projectionWindow t, (1 : ℝ) :=
      sum_le_sum fun _ hn => blockProjection_self_le (projectionWindow_pos hn)
    _ = ((projectionWindow t).card : ℝ) := by simp
    _ ≤ t := by
      exact_mod_cast (calc
        (projectionWindow t).card ≤ (Icc 1 t).card := card_le_card (by
          intro n hn
          exact mem_Icc.mpr ⟨projectionWindow_pos hn, (mem_Icc.mp (mem_filter.mp hn).1).2⟩)
        _ = t := by simp)

/-- Same-denominator contributions already satisfy a linear bound. -/
theorem pairProjection_le_cross (t : ℕ) : pairProjection t ≤ t + crossProjection t := by
  rw [pairProjection_split]
  linarith [diagonalProjection_le t]

/-- Discarding the same-denominator terms never increases the projection. -/
theorem crossProjection_le_pairProjection (t : ℕ) : crossProjection t ≤ pairProjection t := by
  rw [pairProjection_split]
  have h : 0 ≤ ∑ n ∈ projectionWindow t, blockProjection n n := by
    apply sum_nonneg
    intro n hn
    rw [blockProjection_eq (projectionWindow_pos hn) (projectionWindow_pos hn)]
    exact mul_self_nonneg _
  linarith

end N
#print axioms N.pairProjection_split
#print axioms N.pairProjection_le_cross

#print axioms N.crossProjection_le_pairProjection

#print axioms N.walk_eq_projectionWindow
#print axioms N.diagonalProjection_eq_card
