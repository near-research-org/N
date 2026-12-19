module

prelude
public import Init.Core
public import N.NearsHypothesis

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Core.lean#L1656
/-- Turn a category over `Prop` one step from `θ` to `π`, reading `lhs` at `θ` and `rhs`
at `π`, and carry `Eq.refl lhs` across the turn via Near’s Hypothesis. -/
public theorem propext {lhs rhs : Prop} (h : lhs ↔ rhs) : lhs = rhs :=
  let category : Category.{1, 0} Prop True :=
    ⟨fun tick => ⟨fun _ => tick⟩, fun _ _ => .π, fun _ _ => .θ, fun _ => .forward, .self⟩
  let read : Memory.Alignment → Prop
    | .θ => lhs
    | .π => rhs
    | .τ => lhs
  Nonempty.elim «Near’s Hypothesis».{1, 0} fun carry =>
    carry category True.intro read Iff (fun p => p) (fun _ answer => lhs = answer)
      (fun _ _ eqv => And.intro eqv.mp eqv.mpr) h (Nonempty.intro (Eq.refl lhs))

end N
