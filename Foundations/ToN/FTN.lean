module

prelude

-- Unfixable under `prelude` alone: Lean's code generator hardcodes `Init.Prelude`'s `lcAny`
-- for compiled definitions, so this private import is required.
import Init.Prelude

public section

namespace ToN

/-!
# FTN

"𝒩 is all that there is, from all that there can be"
-/

/-- Birth of a prime: every `Time : Prop` constructs the arrow `Time → Time`. -/
theorem Prime.birth (Time : Prop) : Time → Time :=
  fun x => x

/-- The Big Bang: birthing the initial prime from nothing (`∀ (Q : Prop), Q`). -/
theorem «Big Bang» : (∀ (Q : Prop), Q) → (∀ (Q : Prop), Q) :=
  Prime.birth (∀ (Q : Prop), Q)

/-- Advance a prime by one tick. -/
def Prime.tick.{𝒫} {Time : Sort 𝒫} (prime : Time → Time) :
    (Time → Time) → (Time → Time) :=
  fun next moment => prime (next moment)

/-- Categorize a prime by cycling four ticks into `Prop` via `imax`. -/
theorem Prime.categorize.{𝒫} {Time : Sort 𝒫} (prime : Time → Time) :
    let T₁ := Time → Time
    let T₂ := T₁ → T₁
    let T₃ := T₂ → T₂
    let T₄ := T₃ → T₃
    ∀ (Q : Prop), ((T₄ → T₄) → Q) → Q :=
  fun _ prove => prove (Prime.tick (Prime.tick (Prime.tick (Prime.tick prime))))

end ToN
