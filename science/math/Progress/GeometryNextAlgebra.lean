import FTN

/-!
A precise representation obstruction, beyond countability. A multiplicative
readout of the literal integer spin cannot acquire noncommuting multiplication.
This rules out only that proposed interpretation. It does not rule out other
observables of FTN, operator constructions, or a richer geometric/gauge model.
-/
namespace Benchmarks.GeometryAlgebra

def axisI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
def axisJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

theorem axes_are_unit : Quaternion.normSq axisI = 1 ∧ Quaternion.normSq axisJ = 1 := by
  norm_num [Quaternion.normSq_def', axisI, axisJ]

theorem axes_do_not_commute : axisI * axisJ ≠ axisJ * axisI := by
  intro h
  have hk := congrArg (fun q : Quaternion ℝ => q.imK) h
  norm_num [axisI, axisJ, Quaternion.imK_mul] at hk

/-- Multiplication-preserving observations preserve the commutativity of
integer multiplication, regardless of whether the codomain is commutative. -/
theorem integer_readout_commutes {M : Type*} [Monoid M]
    (read : ℤ →* M) (a b : ℤ) : read a * read b = read b * read a := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem literal_spin_readout_commutes {M : Type*} [Monoid M]
    (read : ℤ →* M) (m n : ℕ) :
    read (N.tickSpin m) * read (N.tickSpin n) =
      read (N.tickSpin n) * read (N.tickSpin m) :=
  integer_readout_commutes read _ _

/-- Such a readout cannot cover even the two elementary quaternion rotation
axes, and hence cannot recover full quaternion multiplication from raw spins. -/
theorem no_two_axes_from_literal_spins (read : ℤ →* Quaternion ℝ) :
    ¬ ((∃ m, read (N.tickSpin m) = axisI) ∧
       (∃ n, read (N.tickSpin n) = axisJ)) := by
  rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  have h := literal_spin_readout_commutes read m n
  rw [hm, hn] at h
  exact axes_do_not_commute h

theorem no_surjective_integer_quaternion_readout (read : ℤ →* Quaternion ℝ) :
    ¬ Function.Surjective read := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj axisI
  obtain ⟨b, hb⟩ := hsurj axisJ
  have h := integer_readout_commutes read a b
  rw [ha, hb] at h
  exact axes_do_not_commute h

/-- The obstruction already holds for unit quaternions, so it does not rely
on asking a bounded spin reading to produce quaternions of arbitrary size. -/
theorem no_unit_quaternion_coverage (read : ℤ →* Quaternion ℝ) :
    ¬ ∀ q : Quaternion ℝ, Quaternion.normSq q = 1 →
      ∃ n : ℕ, read (N.tickSpin n) = q := by
  intro h
  exact no_two_axes_from_literal_spins read
    ⟨h axisI axes_are_unit.1, h axisJ axes_are_unit.2⟩

end Benchmarks.GeometryAlgebra

#print axioms Benchmarks.GeometryAlgebra.axes_do_not_commute
#print axioms Benchmarks.GeometryAlgebra.axes_are_unit
#print axioms Benchmarks.GeometryAlgebra.literal_spin_readout_commutes
#print axioms Benchmarks.GeometryAlgebra.no_two_axes_from_literal_spins
#print axioms Benchmarks.GeometryAlgebra.no_surjective_integer_quaternion_readout
#print axioms Benchmarks.GeometryAlgebra.no_unit_quaternion_coverage
