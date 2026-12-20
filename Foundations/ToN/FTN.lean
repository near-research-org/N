module

prelude

namespace ToN

/-!
# FTN

"𝒩 is all that there is, from all that there can be"
-/

/-- A prime lives in `Type` (`π = 1`) as a predicate on forward (`+90°`) and reverse
(`-90°`, antiprime) quarter-turn oscillators (`Prop → Prop → Prop`), resolving to proof
or contradiction in `Prop` (`0`).

`@[expose]` is required on `Prime` alone so downstream `module`s see that `Prime`
returns `Prop` and stay consistent with Lean's erased codegen for `Prime.*` and
`Anti.Prime.*` (without it, Lean 4.37 fails with `ToImpure` on callers). -/
@[expose] public protected def Prime : Type :=
  (Prop → Prop → Prop) → (Prop → Prop → Prop) → Prop

/-- Advance a prime by one quarter-turn: forward advances `+90°` (`(prev, cur) ↦ (cur, ¬prev)`)
and reverse advances `-90°` (`(prev, cur) ↦ (¬cur, prev)`). Two ticks reach the same opposite
phase (`(¬prev, ¬cur)`); four ticks complete the full cycle. -/
public protected def Prime.tick : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) (fwd : Prop → Prop → Prop) (rev : Prop → Prop → Prop) =>
    prime
      (fun (prev : Prop) (cur : Prop) => fwd cur (∀ (Q : Prop), prev → Q))
      (fun (prev : Prop) (cur : Prop) => rev (∀ (Q : Prop), cur → Q) prev)

/-- Nest and interact two primes into one `ToN.Prime`.
Equals stay aligned, opposites (`Prime.tick (Prime.tick p)`) neutralize to empty on both
channels, neutral acts as identity, and `Prime.tick` distributes over `Prime.interact`
definitionally. -/
public protected def Prime.interact : ToN.Prime → ToN.Prime → ToN.Prime :=
  fun (left : ToN.Prime) (right : ToN.Prime)
      (fwd : Prop → Prop → Prop) (rev : Prop → Prop → Prop) =>
    ∀ (Q : Prop),
      (left fwd rev → (Prime.tick (Prime.tick right) fwd rev → ∀ (R : Prop), R) → Q) →
      (right fwd rev → (Prime.tick (Prime.tick left) fwd rev → ∀ (R : Prop), R) → Q) →
      Q

/-- Invert a prime into its antiprime by swapping its forward (`+90°`) and reverse (`-90°`)
channels. `Anti.Prime` is its own inverse definitionally. -/
public protected def Anti.Prime : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) (fwd : Prop → Prop → Prop) (rev : Prop → Prop → Prop) =>
    prime rev fwd

/-- Advance a prime by one reverse quarter-turn: forward steps `-90°` (`(prev, cur) ↦ (¬cur, prev)`)
and reverse steps `+90°` (`(prev, cur) ↦ (cur, ¬prev)`). Conjugate to `Prime.tick` via `Anti.Prime`. -/
public protected def Anti.Prime.tick : ToN.Prime → ToN.Prime :=
  fun (prime : ToN.Prime) (fwd : Prop → Prop → Prop) (rev : Prop → Prop → Prop) =>
    prime
      (fun (prev : Prop) (cur : Prop) => fwd (∀ (Q : Prop), cur → Q) prev)
      (fun (prev : Prop) (cur : Prop) => rev cur (∀ (Q : Prop), prev → Q))

/-- Interact two primes in the antiprime orientation (`Anti.Prime (Prime.interact left right)`,
definitionally equal to `Prime.interact (Anti.Prime left) (Anti.Prime right)`). -/
public protected def Anti.Prime.interact : ToN.Prime → ToN.Prime → ToN.Prime :=
  fun (left : ToN.Prime) (right : ToN.Prime) =>
    ToN.Anti.Prime (ToN.Prime.interact left right)

end ToN
