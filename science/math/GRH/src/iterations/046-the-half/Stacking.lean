import SquaresUnmatched
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! The direction walk is the class walk stacked over the see-through words.
Folding direction over sub-words gives the see-through indicator (041). Unfolding
it again with μ shows every word's direction is assembled from class-only words
sitting under one see-through word UU. Summed to a cutoff:
  L(N) = Σ_{UU ≤ N} M(N / UU). -/

open ArithmeticFunction Finset

/-- The see-through words: 1 on nonzero squares, 0 elsewhere. -/
def seeThrough : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

theorem seeThrough_apply (n : ℕ) :
    seeThrough n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := rfl

/-- The fold, as arithmetic functions: λ * ζ = the see-through words. -/
theorem fold_eq_seeThrough : liouville * (zeta : ArithmeticFunction ℤ) = seeThrough := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [seeThrough_apply]
  · rw [coe_mul_zeta_apply, directions_pair_off n hn.ne', seeThrough_apply]
    simp [hn.ne']

/-- Unfolding: λ = (see-through words) * μ. -/
theorem unfold_eq_liouville : seeThrough * (moebius : ArithmeticFunction ℤ) = liouville := by
  rw [← fold_eq_seeThrough, mul_assoc, coe_zeta_mul_moebius, mul_one]

/-- Each word's direction: sum of μ over the class parts of its see-through splittings. -/
theorem direction_from_classes (n : ℕ) :
    liouville n = ∑ x ∈ n.divisorsAntidiagonal, seeThrough x.1 * moebius x.2 := by
  rw [← unfold_eq_liouville, mul_apply]

theorem squares_Ioc (N : ℕ) :
    (Ioc 0 N).filter (fun n => n ≠ 0 ∧ IsSquare n) =
      (Ioc 0 (Nat.sqrt N)).image (fun u => u * u) := by
  ext n
  simp only [mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, ⟨r, rfl⟩⟩
    refine ⟨r, ⟨?_, Nat.le_sqrt.mpr h2⟩, rfl⟩
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; omega
    · exact h0
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact ⟨⟨by positivity, Nat.le_sqrt.mp hu2⟩, by positivity, ⟨u, rfl⟩⟩

/-- **The stacking.** The direction walk up to N is the class (Mertens) walk,
summed at the scales N / UU over every see-through word UU ≤ N. -/
theorem walk_stacks_class_walks (N : ℕ) :
    ∑ n ∈ Ioc 0 N, liouville n =
      ∑ u ∈ Ioc 0 (Nat.sqrt N), ∑ m ∈ Ioc 0 (N / (u * u)), moebius m := by
  rw [← unfold_eq_liouville, sum_Ioc_mul_eq_sum_sum]
  simp_rw [seeThrough_apply, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, squares_Ioc,
    sum_image (fun a _ b _ hab => Nat.mul_self_inj.mp hab)]

#print axioms fold_eq_seeThrough
#print axioms unfold_eq_liouville
#print axioms walk_stacks_class_walks
