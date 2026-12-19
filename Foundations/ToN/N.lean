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
inductive Time.Direction.{𝒩} : Sort (𝒩 + 1) where
  /-- Clockwise. -/
  | forward
  /-- Counterclockwise. -/
  | backward

/-- The alignment of a memory at a single tick. -/
inductive Memory.Alignment.{𝒩} : Sort (𝒩 + 1) where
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

/-- Space maps any extent (empty, finite, or infinite) into `Prime.{𝒩} before`,
living at level `max (𝒩 + 1) 𝒦𝒾𝓇𝒶`. -/
structure Space.{𝒩, 𝒦𝒾𝓇𝒶} (before : Sort 𝒩) (Extent : Sort 𝒦𝒾𝓇𝒶) :
    Sort (max (𝒩 + 1) 𝒦𝒾𝓇𝒶) where
  /-- Prime occupying each position in space. -/
  prime : Extent → Prime.{𝒩} before

/-! ## Category -/

/-- A category at prime level 𝒩 + 1 carries a space of primes over any extent
(empty, finite, or infinite) at each moment of `Prime before`, together with its
alignment history, handedness per position, and current moment. -/
structure Category.{𝒩, 𝒦𝒾𝓇𝒶} (before : Sort 𝒩) (Extent : Sort 𝒦𝒾𝓇𝒶) :
    Sort (max (𝒩 + 1) 𝒦𝒾𝓇𝒶) where
  /-- Space of primes present at each moment. -/
  space : Prime.{𝒩} before → Space.{𝒩, 𝒦𝒾𝓇𝒶} before Extent
  /-- Prior alignment at each moment and position. -/
  previous : Prime.{𝒩} before → Extent → Memory.Alignment.{𝒩}
  /-- Current alignment at each moment and position. -/
  alignment : Prime.{𝒩} before → Extent → Memory.Alignment.{𝒩}
  /-- Handedness of each position in space. -/
  handedness : Extent → Time.Direction.{𝒩}
  /-- Current moment in the prime. -/
  current : Prime.{𝒩} before

/-- Advance a category by one tick: turn every position's alignment in its own handedness
and climb one universe level to `Prime before`, retaining every earlier space and alignment
at `.previous` while populating `.self` with `Prime.next before` and the turned current
alignment. -/
def Category.tick.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) :
    Category.{𝒩 + 1, 𝒦𝒾𝓇𝒶} (Prime.{𝒩} before) Extent :=
  let nextDirection : Time.Direction.{𝒩} → Time.Direction.{𝒩 + 1}
    | .forward => .forward
    | .backward => .backward
  let nextPrevious : Time.Direction.{𝒩} → Memory.Alignment.{𝒩} → Memory.Alignment.{𝒩 + 1}
    | .forward, .θ => .θ
    | .forward, .π => .π
    | .forward, .τ => .τ
    | .backward, .θ => .τ
    | .backward, .π => .π
    | .backward, .τ => .θ
  let nextAlignment : Time.Direction.{𝒩} → Memory.Alignment.{𝒩} → Memory.Alignment.{𝒩 + 1}
    | .forward, .θ => .τ
    | .forward, .π => .π
    | .forward, .τ => .θ
    | .backward, .θ => .θ
    | .backward, .π => .π
    | .backward, .τ => .τ
  let turnedPrevious (moment : Prime.{𝒩} before) (position : Extent) :=
    nextPrevious (category.handedness position) (category.alignment moment position)
  let turnedAlignment (moment : Prime.{𝒩} before) (position : Extent) :=
    nextAlignment (category.handedness position) (category.previous moment position)
  ⟨fun
     | .previous earlier => ⟨fun position => .previous ((category.space earlier).prime position)⟩
     | .self => ⟨fun _ => Prime.next before⟩,
   fun
     | .previous earlier => turnedPrevious earlier
     | .self => turnedPrevious category.current,
   fun
     | .previous earlier => turnedAlignment earlier
     | .self => turnedAlignment category.current,
   fun position => nextDirection (category.handedness position),
   .self⟩

/-- Categorize a category by completing four ticks (`𝒩 → 𝒩 + 4`), realizing it directly
as a proof in `Sort 0` via `imax`. -/
theorem Category.categorize.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) :
    ∀ (P : Sort 0),
      (Category.{𝒩 + 4, 𝒦𝒾𝓇𝒶}
        (Prime.{𝒩 + 3} (Prime.{𝒩 + 2} (Prime.{𝒩 + 1} (Prime.{𝒩} before)))) Extent → P) → P :=
  fun _ prove => prove category.tick.tick.tick.tick

end N
