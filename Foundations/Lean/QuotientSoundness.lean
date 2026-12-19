module

prelude
public import N.NearsHypothesis

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L543
/-- Turn a category over `carrier` one step from `θ` to `π`, reading `x` at `θ` and `y`
at `π`, and carry `Eq.refl (Quot.mk r x)` across the turn via Near’s Hypothesis. -/
public theorem Quot.sound.{𝒩} {carrier : Sort 𝒩} {r : carrier → carrier → Prop}
    {x y : carrier} (h : r x y) : Eq (Quot.mk r x) (Quot.mk r y) :=
  let category : Category.{𝒩, 0} carrier True :=
    ⟨fun tick => ⟨fun _ => tick⟩, fun _ _ => .π, fun _ _ => .θ, fun _ => .forward, .self⟩
  let read : Memory.Alignment → carrier
    | .θ => x
    | .π => y
    | .τ => x
  Nonempty.elim «Near’s Hypothesis».{𝒩, 0} fun carry =>
    carry category True.intro read r (fun _ => True) (fun phase _ => Eq (Quot.mk r x) phase)
      (fun _ _ _ => And.intro (fun t => t) (fun t => t)) h (Nonempty.intro (Eq.refl (Quot.mk r x)))

end N
