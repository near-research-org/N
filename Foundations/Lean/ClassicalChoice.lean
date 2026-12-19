module

prelude
public import N
-- Choice returns data, so it uses the witness named inside Near’s Hypothesis.
import all N.NearsHypothesis

namespace N

-- https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean#L865
/-- Turn a level-0 category one step and carry an inhabitant of the constant family
`carrier` across the turn via Near’s Hypothesis. -/
public noncomputable def Classical.choice.{𝒩} {carrier : Sort 𝒩}
    (h : Nonempty carrier) : carrier :=
  let category : Category.{0, 0} True True :=
    ⟨fun tick => ⟨fun _ => tick⟩, fun _ _ => .π, fun _ _ => .θ, fun _ => .forward, .self⟩
  let read : Memory.Alignment → True
    | _ => True.intro
  «Near’s Hypothesis».carry.{0, 𝒩} category True.intro read
    (fun _ _ => True) (fun _ => True) (fun _ _ => carrier)
    (fun _ _ _ => And.intro (fun t => t) (fun t => t)) True.intro h

end N
