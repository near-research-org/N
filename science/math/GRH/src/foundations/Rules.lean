prelude
import Init.Core

set_option autoImplicit false

namespace FTM

universe u v

structure Spin (α : Type u) where
  forward : α → α
  backward : α → α
  backward_forward : ∀ x, backward (forward x) = x
  forward_backward : ∀ x, forward (backward x) = x

def Spin.together {α : Type u} {β : Type v} [decideEq : DecidableEq α]
    (a : Spin α) (b : Spin β) (origin : α) : Spin (α × β) where
  forward := fun (x, y) =>
    (a.forward x, if a.forward x = origin then b.forward y else y)
  backward := fun (x, y) =>
    (a.backward x, if x = origin then b.backward y else y)
  backward_forward := by
    intro (x, y)
    change (a.backward (a.forward x),
      if a.forward x = origin then
        b.backward (if a.forward x = origin then b.forward y else y)
      else (if a.forward x = origin then b.forward y else y)) = (x, y)
    cases decideEq (a.forward x) origin with
    | isTrue h => rw [ite_eq_left h, ite_eq_left h, b.backward_forward, a.backward_forward]
    | isFalse h => rw [ite_eq_right h, ite_eq_right h, a.backward_forward]
  forward_backward := by
    intro (x, y)
    change (a.forward (a.backward x),
      if a.forward (a.backward x) = origin then
        b.forward (if x = origin then b.backward y else y)
      else (if x = origin then b.backward y else y)) = (x, y)
    rw [a.forward_backward]
    cases decideEq x origin with
    | isTrue h => rw [ite_eq_left h, ite_eq_left h, b.forward_backward]
    | isFalse h => rw [ite_eq_right h, ite_eq_right h]

structure Isomorphism {α : Type u} {β : Type v}
    (a : Spin α) (b : Spin β) where
  forward : α → β
  backward : β → α
  backward_forward : ∀ x, backward (forward x) = x
  forward_backward : ∀ x, forward (backward x) = x
  preserves_spin : ∀ x, forward (a.forward x) = b.forward (forward x)

inductive Spin.Step {α : Type u} (s : Spin α) : α → α → Prop where
  | right (x : α) : s.Step x (s.forward x)
  | left (x : α) : s.Step x (s.backward x)

inductive Isomorphism.Step {α : Type u} {β : Type v}
    {a : Spin α} {b : Spin β} (e : Isomorphism a b) : α → β → Prop where
  | transport (x : α) : e.Step x (e.forward x)

namespace Notation

scoped macro:100 "→" noWs s:term:max : term => `(Spin.forward $s)
scoped macro:100 "←" noWs s:term:max : term => `(Spin.backward $s)
scoped infix:50 " ≅ " => Isomorphism

end Notation

end FTM
