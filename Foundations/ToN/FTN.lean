module

prelude

public section

namespace ToN

/-!
# FTN

"𝒩 is all that there is, from all that there can be"
-/

/-- Birth of a prime: every `Time : Prop` constructs the arrow `Time → Time`. -/
theorem Prime.birth (Time : Prop) : Time → Time :=
  fun x => x

/-- Advance a prime by one quarter-turn in `Type` (`π = 1`): `(prev, cur) ↦ (cur, ¬prev)`.
Two ticks reach contradiction (`0`); four ticks complete the full cycle. -/
def Prime.tick (prime : Prop → Prop → Prop) : Prop → Prop → Prop :=
  fun prev cur => prime cur (∀ (Q : Prop), prev → Q)

/-- A category holds any collection of primes at `Type` (`π = 1`). -/
@[reducible, expose] def Category : Type :=
  (Prop → Prop → Prop) → Prop

/-- Advance every prime in a category by one quarter-turn in `Type` (`π = 1`):
`(prev, cur) ↦ (cur, ¬prev)`. -/
def Category.tick (category : Category) : Category :=
  fun prime => category (Prime.tick prime)

end ToN
