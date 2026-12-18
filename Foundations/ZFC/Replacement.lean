prelude
import Langlands.SetTheory.Cardinality

/-!
# Replacement

Pair each point of the memory prime with the whole tick that the
category yields at the same position.

The image collects those ticks. Several points can yield the same tick.

    frame ∈ image  ↔  ∃ point ∈ memory, tick (position point) = frame

The finite case uses the positions within `memory.width`.
The infinite case uses the full memory axis.
-/

proof replacement (memory category : Category) :=
  let tick (index : Nat) := (category.phase index).headD []
  let position (point : Nat) := point.casesOn (motive := fun _ => Nat) 0 id
  let law {indices points : Nat → Prop}
      (covers : ∀ point, points point → ∀ Q : Prop,
        (∀ index : Nat, indices index → Eq index.succ point → Q) → Q)
      (inside : ∀ index : Nat, indices index → points index.succ) :=
    let image (frame : Frame) :=
      ∀ Q : Prop, (∀ index, indices index → Eq (tick index) frame → Q) → Q
    let produced (frame : Frame) :=
      ∀ Q : Prop, (∀ point, points point → Eq (tick (position point)) frame → Q) → Q
    have members (frame : Frame) : And (image frame → produced frame) (produced frame → image frame) :=
      ⟨fun inImage Q give => inImage Q fun index inRange sameTick =>
         give index.succ (inside index inRange) sameTick,
       fun fromPoint Q give => fromPoint Q fun point inMemory sameTick =>
         covers point inMemory Q fun index inRange order =>
           give index inRange ((congrArg (fun p => tick (position p)) order).trans sameTick)⟩
    show ∀ Q : Prop, (∀ result : Frame → Prop,
        (∀ frame, And (result frame → produced frame) (produced frame → result frame)) → Q) → Q from
      fun _ give => give image members
  let finite := (cardinality.left memory.width).left.right
  let infinite := cardinality.right.left.right
  And.intro (law finite.right.right finite.left) (law infinite.right.right infinite.left)
