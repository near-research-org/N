module

prelude

namespace ToN

/-!
# FTN

"𝒩 is all that there is, from all that there can be"
-/

/-- Birth of a prime: every `Time : Prop` constructs the arrow `Time → Time`. -/
public protected theorem Prime.birth (Time : Prop) : Time → Time :=
  fun x => x

/-- Advance a prime by one quarter-turn in `Type` (`π = 1`): `(prev, cur) ↦ (cur, ¬prev)`.
Two ticks reach contradiction (`0`); four ticks complete the full cycle. -/
public protected def Prime.tick (prime : Prop → Prop → Prop) : Prop → Prop → Prop :=
  fun prev cur => prime cur (∀ (Q : Prop), prev → Q)

/-- A category over `Extent : Type` realizes a prime (`Prop → Prop → Prop`) at every slot
in `Extent`, living directly in `Prop` (`0`) via `imax`. -/
public protected def Category (Extent : Type) : Prop :=
  ∀ (Q : Prop), ((Extent → Prop → Prop → Prop) → Q) → Q

/-- Advance every prime in a category by one quarter-turn (`(prev, cur) ↦ (cur, ¬prev)`). -/
public protected theorem Category.tick {Extent : Type} (category : ToN.Category Extent) :
    ToN.Category Extent :=
  fun Q prove => category Q (fun primes => prove (fun slot => Prime.tick (primes slot)))

end ToN
