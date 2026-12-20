module

prelude

namespace ToN

/-!
# FTN

"𝒩 is all that there is, from all that there can be"
-/

/-- A prime lives in `Type` (`π = 1`) as a predicate on a quarter-turn oscillator
(`Prop → Prop → Prop`), resolving to proof or contradiction in `Prop` (`0`).

`@[expose]` is required on `Prime` alone so downstream `module`s see that `Prime`
returns `Prop` and stay consistent with Lean's erased codegen for `Prime.tick` and
`Prime.interact` (without it, Lean 4.37 fails with `ToImpure` on callers). -/
@[expose] public protected def Prime : Type :=
  (Prop → Prop → Prop) → Prop

/-- Advance a prime by one quarter-turn (`(prev, cur) ↦ (cur, ¬prev)`).
Two ticks reach its opposite (`0`); four ticks complete the full cycle. -/
public protected def Prime.tick : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) (slot : Prop → Prop → Prop) =>
    prime (fun (prev : Prop) (cur : Prop) =>
      slot cur (∀ (Q : Prop), prev → Q))

/-- Nest and interact two primes into one `ToN.Prime`.
Equals stay aligned, opposites (`Prime.tick (Prime.tick p)`) neutralize to empty on both
channels, neutral acts as identity, and `Prime.tick` distributes over `Prime.interact`
definitionally. -/
public protected def Prime.interact : ToN.Prime → ToN.Prime → ToN.Prime :=
  fun (left : ToN.Prime) (right : ToN.Prime) (slot : Prop → Prop → Prop) =>
    ∀ (Q : Prop),
      (left slot → (Prime.tick (Prime.tick right) slot → ∀ (R : Prop), R) → Q) →
      (right slot → (Prime.tick (Prime.tick left) slot → ∀ (R : Prop), R) → Q) →
      Q

end ToN
