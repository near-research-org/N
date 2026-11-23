import FTNSurfaceSyntax

/-!
The confirmed example of isomorphism: expressing the same distance in
different bases. The change of coordinates is invertible and additive.
This is an isomorphism of distance coordinates, not equality of angular
positions, and not an identification with the core's history predicate
N.Isomorphism. No inequality operation is added to the FTN interface.
-/

namespace FTNNative

/-- From a base's turn units to epsilon distance units, with its inverse. -/
noncomputable def Base.epsilonCoordinates (b : Base) : ℝ ≃+ ℝ where
  toFun t := (b.period : ℝ) * t
  invFun t := t / (b.period : ℝ)
  left_inv t := by
    have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')
    field_simp
  right_inv t := by
    have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')
    field_simp
  map_add' t u := mul_add _ _ _

/-- Change the base used to express an amount; source and target are retained. -/
noncomputable def Base.changeTo (a b : Base) : ℝ ≃+ ℝ :=
  a.epsilonCoordinates.trans b.epsilonCoordinates.symm

theorem Base.changeTo_apply (a b : Base) (t : ℝ) :
    a.changeTo b t = (a.period : ℝ) * t / (b.period : ℝ) := rfl

theorem Base.changeTo_roundtrip (a b : Base) (t : ℝ) :
    b.changeTo a (a.changeTo b t) = t := by
  change ((b.period : ℝ) * ((a.period : ℝ) * t / (b.period : ℝ))) /
    (a.period : ℝ) = t
  have ha : (a.period : ℝ) ≠ 0 := by exact_mod_cast (a.period_pos.ne')
  have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')
  field_simp

theorem Base.changeTo_preserves_addition (a b : Base) (t u : ℝ) :
    a.changeTo b (t + u) = a.changeTo b t + a.changeTo b u :=
  (a.changeTo b).map_add t u

noncomputable def Expression.inBase (e : Expression) (b : Base) : Expression :=
  ⟨b, e.base.changeTo b e.turns⟩

theorem Expression.inBase_preserves_distance (e : Expression) (b : Base) :
    DistanceEq e (e.inBase b) := by
  change (e.base.period : ℝ) * e.turns =
    (b.period : ℝ) * ((e.base.period : ℝ) * e.turns / (b.period : ℝ))
  have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')
  field_simp

theorem Expression.inBase_roundtrip (e : Expression) (b : Base) :
    (e.inBase b).inBase e.base = e := by
  cases e with
  | mk a t =>
    change (⟨a, b.changeTo a (a.changeTo b t)⟩ : Expression) = ⟨a, t⟩
    rw [Base.changeTo_roundtrip]

/-- Passing through another base agrees with the direct change of base. -/
theorem Base.changeTo_next (a b c : Base) (t : ℝ) :
    b.changeTo c (a.changeTo b t) = a.changeTo c t := by
  simp only [Base.changeTo_apply]
  have hb : (b.period : ℝ) ≠ 0 := by exact_mod_cast (b.period_pos.ne')
  field_simp

theorem Expression.inBase_next (e : Expression) (b c : Base) :
    (e.inBase b).inBase c = e.inBase c := by
  cases e with
  | mk a t =>
    change (⟨c, b.changeTo c (a.changeTo b t)⟩ : Expression) =
      ⟨c, a.changeTo c t⟩
    rw [Base.changeTo_next]

/-- Any finite succession of base changes followed by the next one agrees
with the direct conversion. No infinite family or limit is used. -/
theorem Expression.inBase_after_steps (steps : List Base) (e : Expression) (b : Base) :
    ((steps.foldl Expression.inBase e).inBase b) = e.inBase b := by
  induction steps generalizing e with
  | nil => rfl
  | cons c steps ih =>
    simp only [List.foldl_cons]
    rw [ih, Expression.inBase_next]

theorem Expression.steps_preserve_distance (steps : List Base) (e : Expression) :
    DistanceEq e (steps.foldl Expression.inBase e) := by
  induction steps generalizing e with
  | nil => rfl
  | cons b steps ih =>
    exact (e.inBase_preserves_distance b).trans (ih (e.inBase b))

open scoped FTNSurfaceSyntax

theorem two_to_epsilon : (2^τ).inBase ε = ε^(2·τ) := by
  norm_num [Expression.inBase, Base.changeTo_apply, Base.period, HPow.hPow, HMul.hMul, ε]
  change (2 : ℝ) * 1 = 2
  norm_num

theorem epsilon_back_to_two :
    (ε^(2·τ)).inBase (.prime ⟨2, Nat.prime_two⟩) = 2^τ := by
  norm_num [Expression.inBase, Base.changeTo_apply, Base.period, HPow.hPow, HMul.hMul, ε]
  change (1 : ℝ) * 2 / 2 = 1
  norm_num

end FTNNative

#print axioms FTNNative.Base.changeTo_roundtrip
#print axioms FTNNative.Base.changeTo_preserves_addition
#print axioms FTNNative.Expression.inBase_preserves_distance
#print axioms FTNNative.Expression.inBase_roundtrip
#print axioms FTNNative.two_to_epsilon
#print axioms FTNNative.epsilon_back_to_two
#print axioms FTNNative.Base.changeTo_next
#print axioms FTNNative.Expression.inBase_after_steps
#print axioms FTNNative.Expression.steps_preserve_distance
