import WeightedSpin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Order.Floor.Ring

/-! Discrete integration along a native reversible spin. Each orbit has its own
obstruction: its sum. The inverse below is a weighted backward turn; no choice of
orbit representatives is needed. The integer inverse rounds that rational turn. -/

namespace FTM.SpinPrimitives

open scoped BigOperators

variable {α A K : Type*}

def difference [Sub A] (s : Spin α) (g : α → A) (x : α) : A :=
  g x - g (s.backward x)

noncomputable def period (s : Spin α) (x : α) : ℕ := Function.minimalPeriod s.backward x

noncomputable def orbitSum [AddCommMonoid A] (s : Spin α) (f : α → A) (x : α) : A :=
  ∑ k ∈ Finset.range (period s x), f (s.backward^[k] x)

theorem backward_injective (s : Spin α) : Function.Injective s.backward :=
  Function.LeftInverse.injective s.forward_backward

theorem periodic [Finite α] (s : Spin α) (x : α) :
    x ∈ Function.periodicPts s.backward := (backward_injective s).mem_periodicPts x

theorem period_pos [Finite α] (s : Spin α) (x : α) : 0 < period s x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (periodic s x)

theorem period_backward [Finite α] (s : Spin α) (x : α) :
    period s (s.backward x) = period s x := Function.minimalPeriod_apply (periodic s x)

theorem turn_closed (s : Spin α) (x : α) : s.backward^[period s x] x = x :=
  Function.isPeriodicPt_minimalPeriod s.backward x

/-- All the terms of a turn telescope, in any additive commutative group. -/
theorem sum_difference [AddCommGroup A] (s : Spin α) (g : α → A) (x : α) (n : ℕ) :
    (∑ k ∈ Finset.range n, difference s g (s.backward^[k] x)) =
      g x - g (s.backward^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [difference, Function.iterate_succ_apply']
    abel

theorem orbitSum_difference [AddCommGroup A] (s : Spin α) (g : α → A) (x : α) :
    orbitSum s (difference s g) x = 0 := by
  rw [orbitSum, sum_difference, turn_closed, sub_self]

/-- A weighted turn integrates the difference, leaving only the unweighted turn. -/
theorem weighted_telescope [CommRing K] (a : ℕ → K) (n : ℕ) :
    (∑ k ∈ Finset.range n, (k + 1 : K) * (a k - a (k + 1))) =
      (∑ k ∈ Finset.range n, a k) - n * a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

noncomputable def weightedTurn [CommRing K] (s : Spin α) (f : α → K) (x : α) : K :=
  ∑ k ∈ Finset.range (period s x), (k + 1 : K) * f (s.backward^[k] x)

theorem weightedTurn_difference [Finite α] [CommRing K]
    (s : Spin α) (f : α → K) (x : α) :
    difference s (weightedTurn s f) x = orbitSum s f x - period s x * f x := by
  unfold difference weightedTurn
  rw [period_backward, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Function.iterate_succ_apply]
  rw [weighted_telescope, turn_closed]
  rfl

/-- Explicit rational/characteristic-zero field primitive, with zero orbit mean. -/
noncomputable def primitive [Field K] (s : Spin α) (f : α → K) (x : α) : K :=
  -weightedTurn s f x / period s x

/-- The exact defect of the inverse is the mean on the individual's own orbit. -/
theorem difference_primitive [Finite α] [Field K] [CharZero K]
    (s : Spin α) (f : α → K) (x : α) :
    difference s (primitive s f) x = f x - orbitSum s f x / period s x := by
  have hn : (period s x : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (period_pos s x))
  have hw := weightedTurn_difference s f x
  unfold difference primitive
  rw [period_backward]
  unfold difference at hw
  field_simp
  linear_combination -hw

theorem primitive_iff_orbitSum_zero [Finite α] [Field K] [CharZero K]
    (s : Spin α) (f : α → K) :
    (∃ g : α → K, difference s g = f) ↔ ∀ x, orbitSum s f x = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ x
    exact orbitSum_difference s g x
  · intro h
    refine ⟨primitive s f, funext fun x => ?_⟩
    simp [difference_primitive, h x]

#print axioms difference_primitive
#print axioms primitive_iff_orbitSum_zero

end FTM.SpinPrimitives
