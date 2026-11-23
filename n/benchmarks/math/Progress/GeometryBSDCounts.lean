import BSDDefinitions

/-!
Elementary, unconditional bounds for the finite-field point counts used by
the actual BSD Euler factors. These use Mathlib's nonsingular affine points
plus the point at infinity, including for singular reductions. They do not
use Hasse's theorem, modularity, analytic continuation, or BSD.
-/

namespace Benchmarks.BSD

noncomputable section

/-- The point at infinity prevents the finite point count from vanishing. -/
theorem num_points_pos {R : Type*} [CommRing R] [Fintype R]
    (W : WeierstrassCurve R) : 0 < W.num_points := by
  classical
  let e := W.toAffine.nonsingularPointEquiv
  letI : Fintype (WithZero {xy : R × R // W.toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option {xy : R × R // W.toAffine.Nonsingular xy.1 xy.2}))
  letI : Fintype W.toAffine.Point := Fintype.ofEquiv _ e.symm
  unfold WeierstrassCurve.num_points
  rw [Cardinal.mk_toNat_eq_card, Fintype.card_congr e]
  change 0 < Fintype.card (Option {xy : R × R // W.toAffine.Nonsingular xy.1 xy.2})
  rw [Fintype.card_option]
  exact Nat.zero_lt_succ _

/-- Every affine point is a pair of field elements; infinity contributes one. -/
theorem num_points_le_square_add_one {R : Type*} [CommRing R] [Fintype R]
    (W : WeierstrassCurve R) : W.num_points ≤ Fintype.card R ^ 2 + 1 := by
  classical
  let e := W.toAffine.nonsingularPointEquiv
  letI : Fintype (WithZero {xy : R × R // W.toAffine.Nonsingular xy.1 xy.2}) :=
    inferInstanceAs (Fintype (Option {xy : R × R // W.toAffine.Nonsingular xy.1 xy.2}))
  letI : Fintype W.toAffine.Point := Fintype.ofEquiv _ e.symm
  unfold WeierstrassCurve.num_points
  rw [Cardinal.mk_toNat_eq_card, Fintype.card_congr e]
  change Fintype.card (Option {xy : R × R // W.toAffine.Nonsingular xy.1 xy.2}) ≤ _
  rw [Fintype.card_option]
  have h := Fintype.card_subtype_le (fun xy : R × R => W.toAffine.Nonsingular xy.1 xy.2)
  simpa [Fintype.card_prod, pow_two] using Nat.add_le_add_right h 1

/-- The actual local trace has an elementary quadratic bound. This is weaker
than Hasse's square-root bound but already supplies a uniform coefficient
bound, without assuming the desired L-function exists. -/
theorem frobenius_trace_bounds {R : Type*} [CommRing R] [Fintype R]
    (W : WeierstrassCurve R) :
    (Fintype.card R : ℤ) - (Fintype.card R : ℤ) ^ 2 ≤ W.frobenius_trace ∧
      W.frobenius_trace ≤ (Fintype.card R : ℤ) := by
  have hlo := num_points_pos W
  have hhi := num_points_le_square_add_one W
  unfold WeierstrassCurve.frobenius_trace
  rw [Cardinal.mk_toNat_eq_card]
  have hhi' : (W.num_points : ℤ) ≤ (Fintype.card R : ℤ) ^ 2 + 1 := by exact_mod_cast hhi
  have hlo' : (1 : ℤ) ≤ W.num_points := by exact_mod_cast hlo
  constructor <;> linarith

end

end Benchmarks.BSD

#print axioms Benchmarks.BSD.num_points_pos
#print axioms Benchmarks.BSD.num_points_le_square_add_one
#print axioms Benchmarks.BSD.frobenius_trace_bounds
