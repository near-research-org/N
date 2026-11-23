import FTNBaseIsomorphism

/-!
The confirmed meaning of equality between FTN expressions: equal distance
in epsilon units, while retaining each expression's spin identity.
Enable `open scoped FTNDistanceEquality` when writing such equations.
This scope is separate from backend structural equality used by earlier
proofs. Ordinary scalar equality remains ordinary Lean equality.
-/

namespace FTNDistanceEquality
open FTNNative

scoped syntax:50 (name := nativeEquality) (priority := high)
  term:51 " = " term:51 : term

@[term_elab nativeEquality]
private def elabNativeEquality : Lean.Elab.Term.TermElab := fun stx expectedType => do
  let lhs : Lean.TSyntax `term := ⟨stx[0]⟩
  let rhs : Lean.TSyntax `term := ⟨stx[2]⟩
  let equality ← Lean.Elab.Term.elabTermAndSynthesize (← `(Eq $lhs $rhs)) expectedType
  let equality ← Lean.instantiateMVars equality
  let args := equality.getAppArgs
  if equality.isAppOfArity ``Eq 3 then
    let ty ← Lean.Meta.whnf args[0]!
    if ty.isConstOf ``Expression then
      return ← Lean.Meta.mkAppM ``DistanceEq #[args[1]!, args[2]!]
  return equality

open scoped FTNSurfaceSyntax FTNDistanceEquality

theorem two_normalizes : 2^τ = ε^(2·τ) := by
  change Eq ((2 : ℝ)*1) (ε^(2·τ)).epsilonAmount
  rw [epsilon_amount]
  norm_num

theorem prime_normalizes (p : PrimeBase) (t : ℝ) : p^(t·τ) = ε^((p t)·τ) := by
  change DistanceEq (p^(t·τ)) (ε^((p t)·τ))
  rw [DistanceEq, prime_amount, epsilon_amount]

theorem shared_time (p q : PrimeBase) (t : ℝ) : p^((t/p)·τ) = q^((t/q)·τ) := by
  change DistanceEq (p^((t/p)·τ)) (q^((t/q)·τ))
  exact (FTNSurfaceChecks.variable_shared_time p t).trans
    (FTNSurfaceChecks.variable_shared_time q t).symm

theorem next_base (e : Expression) (b : Base) : e = e.inBase b :=
  e.inBase_preserves_distance b

theorem next_base_transitive (e : Expression) (b c : Base) :
    e.inBase b = (e.inBase b).inBase c :=
  (e.inBase b).inBase_preserves_distance c

theorem equality_is_distance (e f : Expression) : (e = f) ↔ DistanceEq e f := Iff.rfl

/-- Equal distance must not authorize substituting one spin identity for another. -/
theorem two_retains_its_base : ¬ Eq (2^τ).base (ε^(2·τ)).base := by
  intro h
  cases h

theorem half_turn_distance : 2^((1/2)·τ) = ε^τ := by
  change Eq ((2 : ℝ)*(1/2)) (((1 : ℕ) : ℝ)*1)
  norm_num

theorem half_turn_not_origin : ¬ (2^((1/2)·τ)).atOrigin :=
  FTNSurfaceChecks.literal_half_turn

example : (2 + 3 : ℕ) = 5 := by norm_num
example (x : ℝ) : x + 0 = x := by simp

end FTNDistanceEquality

#print axioms FTNDistanceEquality.two_normalizes
#print axioms FTNDistanceEquality.prime_normalizes
#print axioms FTNDistanceEquality.shared_time
#print axioms FTNDistanceEquality.next_base
#print axioms FTNDistanceEquality.equality_is_distance
#print axioms FTNDistanceEquality.two_retains_its_base
#print axioms FTNDistanceEquality.half_turn_distance
