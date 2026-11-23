import FTNBaseIsomorphism
import FTNJointCycle

/-!
Shared-time composition in the confirmed coefficient convention. The old
N.home_lcm_iff lemma is a backend fact about unchanged core trajectories;
the old FTNExpressions coefficient mapping is not used in these expressions.
No independent physical clock or expression-to-expression operator is added.
-/

namespace FTNNative
open scoped FTNSurfaceSyntax

/-- At one shared time, both base expressions describe the same distance. -/
theorem shared_components_distance (p q : PrimeBase) (t : ℝ) :
    DistanceEq ((ε^(t·τ)).atPrime p) ((ε^(t·τ)).atPrime q) :=
  (selection_preserves_amount _ p).trans (selection_preserves_amount _ q).symm

/-- Common origin returns, valid at real time, not only at integer samples. -/
theorem shared_composition_iff_return (p q : PrimeBase) (t : ℝ) :
    Meet ((ε^(t·τ)).atPrime p) ((ε^(t·τ)).atPrime q) ↔
      ∃ k : ℤ, t = (Nat.lcm p.val q.val : ℝ) * k := by
  unfold Meet
  rw [and_iff_right (shared_components_distance p q t)]
  simp only [Expression.atOrigin, component_position]
  change (N.Home p.val t ∧ N.Home q.val t) ↔ _
  rw [← N.home_lcm_iff p.property.pos q.property.pos]
  exact N.ball_eq_one_iff (Nat.lcm_pos p.property.pos q.property.pos) t

/-- Distinct prime bases meet after common multiples of their product. -/
theorem distinct_shared_composition (p q : PrimeBase) (hne : p ≠ q) (t : ℝ) :
    Meet ((ε^(t·τ)).atPrime p) ((ε^(t·τ)).atPrime q) ↔
      ∃ k : ℤ, t = (p.val : ℝ) * q.val * k := by
  rw [shared_composition_iff_return]
  have hpq : p.val ≠ q.val := fun h => hne (Subtype.ext h)
  have hcop := (Nat.coprime_primes p.property q.property).mpr hpq
  rw [hcop.lcm_eq_mul, Nat.cast_mul]

/-- The concrete p/q expression at their product return. -/
theorem prime_pair_meeting (p q : PrimeBase) :
    Meet (p^((q.val : ℝ)·τ)) (q^((p.val : ℝ)·τ)) := by
  refine ⟨?_, ?_, ?_⟩
  · change (p.val : ℝ) * q.val = (q.val : ℝ) * p.val
    ring
  · apply (origin_iff_whole_turns _).mpr
    refine ⟨(q.val : ℤ), ?_⟩
    change (q.val : ℝ) = ((q.val : ℤ) : ℝ)
    simp
  · apply (origin_iff_whole_turns _).mpr
    refine ⟨(p.val : ℤ), ?_⟩
    change (p.val : ℝ) = ((p.val : ℤ) : ℝ)
    simp

theorem prime_pair_distance (p q : PrimeBase) :
    (p^((q.val : ℝ)·τ)).normalize = ε^(((p.val : ℝ)*q.val)·τ) ∧
    (q^((p.val : ℝ)·τ)).normalize = ε^(((p.val : ℝ)*q.val)·τ) := by
  constructor
  · exact normalize_prime p q.val
  · rw [normalize_prime, mul_comm (q.val : ℝ) (p.val : ℝ)]

/-- No earlier positive shared return exists for distinct prime bases.
The ordering here is a backend characterization of 'first', not FTN syntax. -/
theorem prime_pair_first_return (p q : PrimeBase) (hne : p ≠ q) (t : ℝ)
    (ht : 0 < t)
    (hmeet : Meet ((ε^(t·τ)).atPrime p) ((ε^(t·τ)).atPrime q)) :
    (p.val : ℝ) * q.val ≤ t := by
  obtain ⟨k, hk⟩ := (distinct_shared_composition p q hne t).mp hmeet
  have hprod : (0 : ℝ) < (p.val : ℝ) * q.val := by
    exact mul_pos (by exact_mod_cast p.property.pos) (by exact_mod_cast q.property.pos)
  have hkpos : (0 : ℝ) < k := (mul_pos_iff_of_pos_left hprod).mp (hk ▸ ht)
  have hki : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  rw [hk]
  nlinarith

end FTNNative

#print axioms FTNNative.shared_composition_iff_return
#print axioms FTNNative.distinct_shared_composition
#print axioms FTNNative.prime_pair_meeting
#print axioms FTNNative.prime_pair_distance
#print axioms FTNNative.prime_pair_first_return
