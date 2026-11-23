prelude
import Rules

set_option autoImplicit false

namespace FTM

open scoped FTM.Notation

universe u

structure Axioms {α : Type u} (spin : Spin α) : Prop where
  inhabited : Nonempty α
  moves : ∀ x, (→spin) x ≠ x
  indivisible :
    ∀ (β : Type u) (other : Spin β)
      (project : α → β) (represent : β → α),
      (∀ y, project (represent y) = y) →
      (∀ x, project ((→spin) x) = (→other) (project x)) →
      (∀ y z : β, y = z) ∨
        Exists (fun iso : spin ≅ other =>
          iso.forward = project ∧ iso.backward = represent)

end FTM
