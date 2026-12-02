prelude
import ToN.Kernel
import ToN.Naturals

/-!
# Theory of N (`ToN`) — Standard Library: `Addition` (`ToN/Addition.lean`)

The `Addition` category & motion functor — deduced directly from `Naturals.fold`.
  - `add a b := Natural.fold a Natural.succ b`
  - Realized as a 1-object lossless `EquiCat` (`Addition`) where `id = 0` and `∘ = +`.
  - Registers its motion identities (`add_zero`, `zero_add`, `add_comm`, `add_assoc`)
    with `@[ton]`; all proving (`=`, `≤`, `<`, `≠`, ...) remains strictly in the Kernel.
-/

namespace ToN

/-- Addition deduced purely via `Naturals`' universal `fold` functor. -/
def add (a b : Natural) : Natural :=
  Natural.fold a Natural.succ b

instance : HAdd Natural Natural Natural where
  hAdd := add

/-- Pure motion laws of `Addition` (registered as category motion rules via `@[ton]`). -/
@[ton] theorem add_zero (a : Natural) : a + 0 = a := .refl

theorem zero_add_peq : (a : Natural) → PEq (add .zero a) a
  | .zero => .refl
  | .succ k => PEq.congr Natural.succ (zero_add_peq k)

@[ton] theorem zero_add (a : Natural) : 0 + a = a := zero_add_peq a

theorem succ_add_peq (a : Natural) : (b : Natural) → PEq (add (.succ a) b) (.succ (add a b))
  | .zero => .refl
  | .succ k => PEq.congr Natural.succ (succ_add_peq a k)

theorem add_comm_peq (a : Natural) : (b : Natural) → PEq (add a b) (add b a)
  | .zero => (zero_add_peq a).symm
  | .succ k => (PEq.congr Natural.succ (add_comm_peq a k)).trans (succ_add_peq k a).symm

@[ton] theorem add_comm (a b : Natural) : a + b = b + a := add_comm_peq a b

theorem add_assoc_peq (a b : Natural) : (c : Natural) → PEq (add (add a b) c) (add a (add b c))
  | .zero => .refl
  | .succ k => PEq.congr Natural.succ (add_assoc_peq a b k)

@[ton] theorem add_assoc (a b c : Natural) : (a + b) + c = a + (b + c) := add_assoc_peq a b c

/-- `Addition` as a 1-object lossless `EquiCat` (morphisms = `Natural`, `id = 0`, `∘ = +`). -/
def Addition : EquiCat :=
  { Obj := OneObj
    State := fun _ => OneObj
    phi := fun _ => qZero
    phi_nonneg := fun _ => qLe_refl qZero
    Hom := fun _ _ => Natural
    apply := fun _ s => s
    id := fun _ => .zero
    comp := fun g f => add f g
    id_apply := fun _ => .refl
    comp_apply := fun _ _ _ => .refl
    no_free_lunch := fun _ _ => qLe_refl qZero }

end ToN
