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

/-- Pure motion laws of `Addition` — ZERO proof bodies, auto-proved by the Kernel! -/
rule add_zero (a : Natural) : a + 0 = a
rule zero_add (a : Natural) : 0 + a = a
rule succ_add (a b : Natural) : Natural.succ a + b = Natural.succ (a + b)
rule add_comm (a b : Natural) : a + b = b + a
rule add_assoc (a b c : Natural) : (a + b) + c = a + (b + c)

/-- `Addition` as a 1-object lossless `EquiCat` (morphisms = `Natural`, `id = 0`, `∘ = +`). -/
def Addition : EquiCat :=
  { Obj := OneObj
    State := fun _ => OneObj
    phi := fun _ => qZero
    phi_nonneg := fun _ => ton!
    Hom := fun _ _ => Natural
    apply := fun _ s => s
    id := fun _ => .zero
    comp := fun g f => add f g
    id_apply := fun _ => ton!
    comp_apply := fun _ _ _ => ton!
    no_free_lunch := fun _ _ => ton! }

end ToN
