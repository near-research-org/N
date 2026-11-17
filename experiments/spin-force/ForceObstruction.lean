import Mathlib

/-!
# Exact initial obstruction for the spin-force experiment

This file checks the real-valued source equations used to complete the old
spin-force proposal: sum interactions over all other present centers, turn the
spin by that field, and roll along the spin. The entire initial population is
the first center, so its field and torque vanish. Until the next birth the
nonzero initial spin is constant and its position is a straight line.

This is an analytic calculation, not a formal refinement proof of the Float
implementation in the experimental `Isomorphism`. The executable records its
own initial-state result separately. No force law is added to the benchmark
theory through these lemmas, and no open diagnostic target is introduced.

Source correspondence: `N.Isomorphism.fields` omits equal labels;
`rotateAndRoll` has the zero-field branch `(spin, dt * spin)`; `advance` seeds
center one at the origin with direction `Vec.red` and moves the whole existing
population before inserting center two. The final specialization uses default
speed one. Inertial mode gives the same initial segment because its initial
velocity is `speed * Vec.red` and the singleton translational force is zero.

In particular, the general no-return theorem below does not claim that a
center keeps moving freely after other centers are born.
-/

namespace SpinForceExperiment.Obstruction

abbrev Vec := Fin 3 → ℝ

/-- Every present center except the observer contributes. `kernel` may be any
pair interaction; no choice of distance weighting is needed for this result. -/
noncomputable def fullField (present : Finset ℕ) (kernel : ℕ → ℕ → Vec)
    (observer : ℕ) : Vec :=
  ∑ other ∈ present.erase observer, kernel observer other

/-- This singleton is the whole initial universe, not a selected subsystem. -/
theorem entire_initial_field_zero (kernel : ℕ → ℕ → Vec) :
    fullField {1} kernel 1 = 0 := by
  simp [fullField]

/-- The spin torque is zero for the whole initial population. -/
theorem entire_initial_torque_zero (kernel : ℕ → ℕ → Vec) (spin : Vec) :
    crossProduct spin (fullField {1} kernel 1) = 0 := by
  rw [entire_initial_field_zero]
  simp

/-- Exact rolling at constant spin during a force-free interval. -/
def freeRoll (origin spin : Vec) (start t : ℝ) : Vec :=
  origin + (t - start) • spin

theorem freeRoll_coordinate_hasDerivAt (origin spin : Vec) (start t : ℝ)
    (i : Fin 3) :
    HasDerivAt (fun u => freeRoll origin spin start u i) (spin i) t := by
  change HasDerivAt (fun u : ℝ => origin i + (u - start) * spin i) (spin i) t
  simpa only [one_mul, id_eq] using
    (((hasDerivAt_id t).sub_const start).mul_const (spin i)).const_add (origin i)

/-- A nonzero straight rolling motion returns only at its starting time. -/
theorem freeRoll_eq_origin_iff (origin spin : Vec) (hspin : spin ≠ 0)
    (start t : ℝ) : freeRoll origin spin start t = origin ↔ t = start := by
  simp [freeRoll, hspin, sub_eq_zero]

theorem freeRoll_ne_origin_after (origin spin : Vec) (hspin : spin ≠ 0)
    (start t : ℝ) (ht : start < t) : freeRoll origin spin start t ≠ origin := by
  intro h
  exact (ne_of_gt ht) ((freeRoll_eq_origin_iff origin spin hspin start t).mp h)

/-- The experimental initial direction: positive first coordinate. -/
def initialSpin : Vec := ![1, 0, 0]

theorem initialSpin_ne_zero : initialSpin ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [initialSpin] at h0

/-- Initial direction has exactly unit squared Euclidean length. -/
theorem initialSpin_squared_length : ∑ i : Fin 3, initialSpin i ^ 2 = 1 := by
  norm_num [initialSpin, Fin.sum_univ_succ]

/-- This trajectory describes the initial interval from tick one through the
motion ending at tick two, before inserting any newly born center. -/
def initialRoll (t : ℝ) : Vec := freeRoll 0 initialSpin 1 t

theorem initialRoll_at_one : initialRoll 1 = 0 := by
  simp [initialRoll, freeRoll]

theorem initialRoll_at_two : initialRoll 2 = initialSpin := by
  norm_num [initialRoll, freeRoll]

/-- The sole center misses the next time-clock return exactly, before any
later-center interaction or numerical integration error can be responsible. -/
theorem first_clock_misses_tick_two : initialRoll 2 ≠ 0 := by
  rw [initialRoll_at_two]
  exact initialSpin_ne_zero

/-- The canonical time clock would return at every integer tick. The initial
force-only rolling solution already contradicts that particular return law. -/
theorem first_clock_not_integer_return_law :
    ¬ ∀ n : ℕ, 1 ≤ n → n ≤ 2 → initialRoll n = 0 := by
  intro h
  exact first_clock_misses_tick_two (h 2 (by norm_num) (by norm_num))

end SpinForceExperiment.Obstruction

#print axioms SpinForceExperiment.Obstruction.entire_initial_field_zero
#print axioms SpinForceExperiment.Obstruction.entire_initial_torque_zero
#print axioms SpinForceExperiment.Obstruction.freeRoll_coordinate_hasDerivAt
#print axioms SpinForceExperiment.Obstruction.freeRoll_eq_origin_iff
#print axioms SpinForceExperiment.Obstruction.initialSpin_squared_length
#print axioms SpinForceExperiment.Obstruction.first_clock_misses_tick_two
#print axioms SpinForceExperiment.Obstruction.first_clock_not_integer_return_law
