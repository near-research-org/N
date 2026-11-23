import FTNAngularIntegral

/-!
# Explicit integration of retained coordinates

These helpers apply the established unary angular-distance integral separately
to each coordinate. They preserve each position and each origin-meeting condition.
They do not supply the scalar integral over bases required by the RH claim.

The user records distance directly in an epsilon coefficient. There is no
custom integral notation or typeclass. The explicit coordinate calculations
below are implementation helpers and do not define a scalar composition distance.
-/

namespace FTNExpressions

/-- Apply the unary integral independently to every retained coordinate. -/
noncomputable def integrateCoordinates {ι : Type} (family : ι → Expression) :
    ι → Expression := fun i => (family i).angularIntegral

theorem coordinate_integral_at {ι : Type} (family : ι → Expression) (i : ι) :
    integrateCoordinates family i = (family i).angularIntegral := rfl

/-- Selection commutes with coordinatewise integration, including for the
full prime family. This is not an integral over the set of base labels. -/
theorem coordinate_integrals_reindex {ι κ : Type}
    (family : ι → Expression) (select : κ → ι) :
    integrateCoordinates (family ∘ select) = integrateCoordinates family ∘ select := rfl

/-- Normalizing both operands preserves their origin meeting. -/
theorem composition_coordinate_integrals_origin (c : Composition)
    (hl : 0 ≤ c.left.coefficient) (hr : 0 ≤ c.right.coefficient) :
    c.coordinateAngularIntegrals.atOrigin ↔ c.atOrigin :=
  Composition.coordinateAngularIntegrals_origin c hl hr

/-- The unary angular integral keeps the position and records the normalized
angular distance. It does not take the continuous integral of that position. -/
theorem integral_expression_position (e : Expression) (he : 0 ≤ e.coefficient) :
    ((e).angularIntegral).position = e.position := by
  change e.angularIntegral.position = e.position
  rw [Expression.angularIntegral_eq_distance e he]
  exact Expression.distance_position e

theorem composition_coordinate_integrals_positions (c : Composition)
    (hl : 0 ≤ c.left.coefficient) (hr : 0 ≤ c.right.coefficient) :
    c.coordinateAngularIntegrals.positions = c.positions := by
  change (((c.left).angularIntegral).position, ((c.right).angularIntegral).position) =
    (c.left.position, c.right.position)
  rw [integral_expression_position c.left hl, integral_expression_position c.right hr]

/-- Every prime coordinate is retained at the one shared t. -/
theorem prime_coordinate_integrals {t : ℝ} (ht : 0 ≤ t) :
    integrateCoordinates (fun p : PrimeBase => p ^ (t · τ)) =
      (fun p : PrimeBase => ε ^ ((t / p.val) · τ)) := by
  funext p
  change (p ^ (t · τ)).angularIntegral = _
  rw [Expression.angularIntegral_eq_distance _ ht, prime_distance]

/-- This family contains both separately integrated coordinates of every
prime pair. No scalar aggregation or compound integral is asserted. -/
theorem prime_pair_coordinate_integrals {t : ℝ} (ht : 0 ≤ t) :
    (fun pair : PrimeBase × PrimeBase =>
      ((FTNExpressions.Composition.mk (pair.1 ^ (t · τ)) (pair.2 ^ (t · τ)))).coordinateAngularIntegrals) =
      (fun pair : PrimeBase × PrimeBase =>
        (FTNExpressions.Composition.mk (ε ^ ((t / pair.1.val) · τ)) (ε ^ ((t / pair.2.val) · τ)))) := by
  funext pair
  exact coordinateAngularIntegrals_primes pair.1 pair.2 ht

/-- All coordinates come from epsilon; normalization is explicit. -/
theorem coordinate_integrals_from_epsilon {t : ℝ} (ht : 0 ≤ t) :
    integrateCoordinates (fun p : PrimeBase => (ε ^ (t · τ)).atPrime p) =
      (fun p : PrimeBase => (((ε ^ (t · τ)).angularIntegral).atPrime p).distance) := by
  rw [native_integral_epsilon ht]
  exact prime_coordinate_integrals ht

end FTNExpressions

#print axioms FTNExpressions.coordinate_integrals_reindex
#print axioms FTNExpressions.composition_coordinate_integrals_origin
#print axioms FTNExpressions.composition_coordinate_integrals_positions
#print axioms FTNExpressions.prime_coordinate_integrals
#print axioms FTNExpressions.prime_pair_coordinate_integrals
#print axioms FTNExpressions.coordinate_integrals_from_epsilon
