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
inductive Time.Direction where
  /-- Clockwise. -/
  | forward
  /-- Counterclockwise. -/
  | backward

/-- The alignment of a memory at a single tick. -/
inductive Memory.Alignment where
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
(empty, finite, or infinite) at each tick of `Prime before`, together with its
alignment history, handedness per position, and current tick. -/
structure Category.{𝒩, 𝒦𝒾𝓇𝒶} (before : Sort 𝒩) (Extent : Sort 𝒦𝒾𝓇𝒶) :
    Sort (max (𝒩 + 1) 𝒦𝒾𝓇𝒶) where
  /-- Space of primes present at each tick. -/
  space : Prime.{𝒩} before → Space.{𝒩, 𝒦𝒾𝓇𝒶} before Extent
  /-- Prior alignment at each tick and position. -/
  previous : Prime.{𝒩} before → Extent → Memory.Alignment
  /-- Current alignment at each tick and position. -/
  alignment : Prime.{𝒩} before → Extent → Memory.Alignment
  /-- Handedness of each position in space. -/
  handedness : Extent → Time.Direction
  /-- Current tick in the prime. -/
  tick : Prime.{𝒩} before

/-- Next prior alignment produced by one tick in the given handedness. -/
def Category.nextPrevious : Time.Direction → Memory.Alignment → Memory.Alignment
  | .forward, alignment => alignment
  | .backward, .θ => .τ
  | .backward, .π => .π
  | .backward, .τ => .θ

/-- Next current alignment produced by one tick in the given handedness. -/
def Category.nextAlignment : Time.Direction → Memory.Alignment → Memory.Alignment
  | .forward, .θ => .τ
  | .forward, .π => .π
  | .forward, .τ => .θ
  | .backward, previous => previous

/-- Turn every position's alignment in the category by one tick in its own handedness
at the same universe level, leaving the underlying spaces of primes unchanged. -/
def Category.turn.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) :
    Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent :=
  { category with
    previous := fun tick position =>
      Category.nextPrevious (category.handedness position) (category.alignment tick position)
    alignment := fun tick position =>
      Category.nextAlignment (category.handedness position) (category.previous tick position) }

/-- Lift a category one universe level up to `Prime before`, retaining and turning every
earlier space and alignment while populating `self` with `Prime.next before`. -/
def Category.lift.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent)
    (previous alignment : Extent → Memory.Alignment) :
    Category.{𝒩 + 1, 𝒦𝒾𝓇𝒶} (Prime.{𝒩} before) Extent :=
  let turned := category.turn
  ⟨fun
     | .previous earlier => ⟨fun position => .previous ((turned.space earlier).prime position)⟩
     | .self => ⟨fun _ => Prime.next before⟩,
   fun
     | .previous earlier => turned.previous earlier
     | .self => previous,
   fun
     | .previous earlier => turned.alignment earlier
     | .self => alignment,
   category.handedness,
   .self⟩

/-- Resetting a category without generating a new prime collapses its prime level
`max (𝒩 + 1) 𝒦𝒾𝓇𝒶` back to universe zero (`Sort 0`), producing a proposition. -/
inductive Category.Cycle.{𝒩, 𝒦𝒾𝓇𝒶} (before : Sort 𝒩) (Extent : Sort 𝒦𝒾𝓇𝒶) : Sort 0 where
  /-- Close the cycle on a category and reset to `Sort 0`. -/
  | reset (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) : Category.Cycle before Extent

/-- Cycle a category by turning it once without generating a new prime,
generating a proof witness in `Sort 0`. -/
theorem Category.cycle.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) :
    Category.Cycle.{𝒩, 𝒦𝒾𝓇𝒶} before Extent :=
  .reset category.turn

/-- Close a category's turn into a target at level `𝒯`. By `imax`, cycling into
`Sort 0` (`𝒯 = 0`) collapses the whole type to `Sort 0` (a proof), whereas
continuing into a higher prime level (`𝒯 > 0`) climbs via `max`. -/
def Category.close.{𝒩, 𝒦𝒾𝓇𝒶, 𝒯} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (target : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent → Sort 𝒯) :
    Sort (imax (max (𝒩 + 1) 𝒦𝒾𝓇𝒶) 𝒯) :=
  ∀ category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent, target category.turn

end N
