import FTNDistanceEquality
import FTNPDEProvisional
import FTNSharedTimeComposition

/-! Executable examples for research/NOTATION.md. The partial-derivative
examples remain explicitly agent-proposed, not user-verified. -/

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

section ProvisionalPDE
open scoped FTNPDEProvisional

example (a b : ℝ) : ∂[a] (ε^((a b)·τ)) = b :=
  FTNPDEProvisional.product_partial_first a b

example (a b : ℝ) : ∂[b] (∂[a] (ε^((a b)·τ))) = 1 :=
  FTNPDEProvisional.product_mixed_partial a b

example (p : PrimeBase) (a : ℝ) : ∂[a] (ε^((p a)·τ)) = (p.val : ℝ) :=
  FTNPDEProvisional.prime_normalized_rate p a

example (a b : ℝ) :
    ε^((∫ _ in (0 : ℝ)..a, ∫ _ in (0 : ℝ)..b, (1 : ℝ))·τ) = ε^((a b)·τ) := by
  have h := FTNPDEProvisional.product_iterated_accumulation a b
  exact congrArg Expression.epsilonAmount h

end ProvisionalPDE
