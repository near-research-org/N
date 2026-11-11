import FTNDistanceEquality
import FTNSharedTimeComposition

/-! Executable examples for the accepted syntax in research/NOTATION.md. -/

open FTNNative
open scoped FTNSurfaceSyntax FTNDistanceEquality

example : 2^τ = ε^(2·τ) := FTNDistanceEquality.two_normalizes

example (p : PrimeBase) (t : ℝ) : p^(t·τ) = ε^((p t)·τ) :=
  FTNDistanceEquality.prime_normalizes p t

example (p q : PrimeBase) (t : ℝ) : p^((t/p)·τ) = q^((t/q)·τ) :=
  FTNDistanceEquality.shared_time p q t

example : 2^((1/2)·τ) = ε^τ := FTNDistanceEquality.half_turn_distance

example : (2^τ).atOrigin := prime_full_turn_at_origin _

example : ¬ (2^((1/2)·τ)).atOrigin := FTNSurfaceChecks.literal_half_turn

example : Meet (2^(3·τ)) (3^(2·τ)) := two_three_meet

example (t : ℝ) : ε^((2t + 3t)·τ) = ε^((5t)·τ) := by
  change DistanceEq _ _
  simp only [DistanceEq, epsilon_amount]
  ring

example : (ε^(-τ)).epsilonAmount = -1 := epsilon_reverse_amount
