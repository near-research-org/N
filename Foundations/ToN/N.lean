module

prelude

-- Lean requires Init.Prelude for compiler markers (lcAny/lcErased) and pattern matching.
-- None of Init.Prelude's types appear in N's definitions or theorems below.
public import Init.Prelude

@[expose] public section

namespace N

/-!
# N

Directed time, memory alignment, universe-climbing primes, space, and categories.
-/

/-! ## Directed time and memory alignment -/

/-- Handedness of local motion (clockwise or counterclockwise).
Either direction advances absolute time by one tick. -/
inductive Time.Direction : Sort 1 where
  /-- Clockwise. -/
  | forward
  /-- Counterclockwise. -/
  | backward

/-- The alignment of a memory at a single tick. -/
inductive Memory.Alignment : Sort 1 where
  /-- Agreement. -/
  | θ
  /-- Neutrality. -/
  | π
  /-- Disagreement. -/
  | τ

/-! ## Primes and space -/

/-- A prime lives one universe level above `before`, retaining every earlier prime
via `previous` and introducing itself via `self`. -/
inductive Prime.{𝒩} (before : Sort 𝒩) : Sort (𝒩 + 1) where
  /-- Retain an earlier prime from the previous level. -/
  | previous (earlier : before) : Prime before
  /-- The new prime introduced at this level. -/
  | self : Prime before

/-- Generate the next prime one universe level higher. -/
def Prime.next.{𝒩} (before : Sort 𝒩) : Prime.{𝒩 + 1} (Prime.{𝒩} before) :=
  .self

/-- Space maps any extent at level `𝒩` into `Prime.{𝒩} before`, living at level `𝒩 + 1`. -/
structure Space.{𝒩} (before : Sort 𝒩) (Extent : Sort 𝒩) : Sort (𝒩 + 1) where
  /-- Prime occupying each position in space. -/
  prime : Extent → Prime.{𝒩} before

/-! ## Category -/

/-- A category at prime level `𝒩 + 1` carries a space of primes over any extent at level `𝒩`
at each moment of `Prime before`, together with its alignment history, handedness per
position, and current moment. -/
structure Category.{𝒩} (before : Sort 𝒩) (Extent : Sort 𝒩) : Sort (𝒩 + 1) where
  /-- Space of primes present at each moment. -/
  space : Prime.{𝒩} before → Space.{𝒩} before Extent
  /-- Prior alignment at each moment and position. -/
  previous : Prime.{𝒩} before → Extent → Memory.Alignment
  /-- Current alignment at each moment and position. -/
  alignment : Prime.{𝒩} before → Extent → Memory.Alignment
  /-- Handedness of each position in space. -/
  handedness : Extent → Time.Direction
  /-- Current moment in the prime. -/
  current : Prime.{𝒩} before

/-- Advance a category by one tick: turn every existing position's alignment in its own
handedness and climb one universe level (`𝒩 → 𝒩 + 1`) in both time (`Prime before`) and
space (`Prime Extent`), initializing the newly opened `.self` position neutrally (`π`). -/
def Category.tick.{𝒩} {before : Sort 𝒩} {Extent : Sort 𝒩}
    (category : Category.{𝒩} before Extent) :
    Category.{𝒩 + 1} (Prime.{𝒩} before) (Prime.{𝒩} Extent) :=
  let nextPrevious : Time.Direction → Memory.Alignment → Memory.Alignment
    | .forward, alignment => alignment
    | .backward, .θ => .τ
    | .backward, .π => .π
    | .backward, .τ => .θ
  let nextAlignment : Time.Direction → Memory.Alignment → Memory.Alignment
    | .forward, .θ => .τ
    | .forward, .π => .π
    | .forward, .τ => .θ
    | .backward, previous => previous
  let turnedPrevious (moment : Prime.{𝒩} before) : Prime.{𝒩} Extent → Memory.Alignment
    | .previous pos => nextPrevious (category.handedness pos) (category.alignment moment pos)
    | .self => .π
  let turnedAlignment (moment : Prime.{𝒩} before) : Prime.{𝒩} Extent → Memory.Alignment
    | .previous pos => nextAlignment (category.handedness pos) (category.previous moment pos)
    | .self => .π
  ⟨fun
     | .previous earlier =>
       ⟨fun
         | .previous pos => .previous ((category.space earlier).prime pos)
         | .self => Prime.next before⟩
     | .self => ⟨fun _ => Prime.next before⟩,
   fun
     | .previous earlier => turnedPrevious earlier
     | .self => turnedPrevious category.current,
   fun
     | .previous earlier => turnedAlignment earlier
     | .self => turnedAlignment category.current,
   fun
     | .previous pos => category.handedness pos
     | .self => .forward,
   .self⟩

/-- Categorize a category by completing four ticks (`𝒩 → 𝒩 + 4`), realizing it directly
as a proof in `Sort 0` via `imax`. -/
theorem Category.categorize.{𝒩} {before : Sort 𝒩} {Extent : Sort 𝒩}
    (category : Category.{𝒩} before Extent) :
    ∀ (P : Sort 0),
      (Category.{𝒩 + 4}
        (Prime.{𝒩 + 3} (Prime.{𝒩 + 2} (Prime.{𝒩 + 1} (Prime.{𝒩} before))))
        (Prime.{𝒩 + 3} (Prime.{𝒩 + 2} (Prime.{𝒩 + 1} (Prime.{𝒩} Extent)))) → P) → P :=
  fun _ prove => prove category.tick.tick.tick.tick

end N
