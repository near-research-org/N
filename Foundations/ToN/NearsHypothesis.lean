module

prelude
public import N

namespace N

/-- An isolated tick preserves handedness and sets `current` to `.self`. -/
public theorem Category.tick_preserves_structure.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) :
    And (Eq category.tick.handedness category.handedness)
        (Eq category.tick.current .self) :=
  And.intro (Eq.refl _) (Eq.refl _)

/-- Pointwise four-tick closure of any category, proved in `Sort 0` with zero axioms.
Four ticks climb four prime levels and restore both `previous` and `alignment` at
`.self` for every position. -/
public theorem Category.tick_four.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) (position : Extent) :
    And (Eq (category.tick.tick.tick.tick.previous .self position)
            (category.previous category.current position))
        (Eq (category.tick.tick.tick.tick.alignment .self position)
            (category.alignment category.current position)) :=
  let recPrev (d : Time.Direction) (p : Memory.Alignment) :
      let np : Time.Direction → Memory.Alignment → Memory.Alignment
        | .forward, x => x
        | .backward, .θ => .τ | .backward, .π => .π | .backward, .τ => .θ
      let na : Time.Direction → Memory.Alignment → Memory.Alignment
        | .forward, .θ => .τ | .forward, .π => .π | .forward, .τ => .θ
        | .backward, x => x
      Eq (np d (na d (np d (na d p)))) p :=
    match d, p with
    | .forward, .θ | .forward, .π | .forward, .τ
    | .backward, .θ | .backward, .π | .backward, .τ => Eq.refl _
  let recAlign (d : Time.Direction) (a : Memory.Alignment) :
      let np : Time.Direction → Memory.Alignment → Memory.Alignment
        | .forward, x => x
        | .backward, .θ => .τ | .backward, .π => .π | .backward, .τ => .θ
      let na : Time.Direction → Memory.Alignment → Memory.Alignment
        | .forward, .θ => .τ | .forward, .π => .π | .forward, .τ => .θ
        | .backward, x => x
      Eq (na d (np d (na d (np d a)))) a :=
    match d, a with
    | .forward, .θ | .forward, .π | .forward, .τ
    | .backward, .θ | .backward, .π | .backward, .τ => Eq.refl _
  And.intro
    (recPrev (category.handedness position) (category.previous category.current position))
    (recAlign (category.handedness position) (category.alignment category.current position))

/-- Two isolated categories with the same alignments, handedness, and current moment
evolve identically on `.self` under `Category.tick`, regardless of their `space`s. -/
public theorem Category.tick_blind_to_space.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (first second : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent)
    (position : Extent)
    (samePrevious : Eq (first.previous first.current position) (second.previous second.current position))
    (sameAlignment : Eq (first.alignment first.current position) (second.alignment second.current position))
    (sameHandedness : Eq (first.handedness position) (second.handedness position)) :
    And (Eq (first.tick.previous .self position) (second.tick.previous .self position))
        (Eq (first.tick.alignment .self position) (second.tick.alignment .self position)) :=
  let np : Time.Direction → Memory.Alignment → Memory.Alignment
    | .forward, x => x
    | .backward, .θ => .τ | .backward, .π => .π | .backward, .τ => .θ
  let na : Time.Direction → Memory.Alignment → Memory.Alignment
    | .forward, .θ => .τ | .forward, .π => .π | .forward, .τ => .θ
    | .backward, x => x
  And.intro
    (Eq.subst (motive := fun h => Eq (first.tick.previous .self position)
        (np h (second.alignment second.current position)))
      sameHandedness
      (Eq.subst (motive := fun a => Eq (first.tick.previous .self position)
          (np (first.handedness position) a))
        sameAlignment (Eq.refl (first.tick.previous .self position))))
    (Eq.subst (motive := fun h => Eq (first.tick.alignment .self position)
        (na h (second.previous second.current position)))
      sameHandedness
      (Eq.subst (motive := fun p => Eq (first.tick.alignment .self position)
          (na (first.handedness position) p))
        samePrevious (Eq.refl (first.tick.alignment .self position))))

/-- Near’s Hypothesis across one tick of a category.
By Lean's `imax` rule on `∀`, when `𝒦𝒾𝓇𝒶 = 0` (`propext`, `Quot.sound`) the entire
hypothesis collapses into `Sort 0` (a proof); when `𝒦𝒾𝓇𝒶 > 0` (`Classical.choice`)
it climbs out of `Sort 0` via `max` to carry a witness into `Sort 𝒦𝒾𝓇𝒶`.
Because an isolated tick cannot observe `space` or couple positions (proved above),
the single open goal below isolates the coupling across one tick. -/
public def «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 0}
    (category : Category.{𝒩, 0} before Extent) (position : Extent)
    (read : Memory.Alignment → before)
    (relates : before → before → Prop) (observe : before → Prop)
    (family : Quot relates → Prop → Sort 𝒦𝒾𝓇𝒶)
    (respects : ∀ x y, relates x y → And (observe x → observe y) (observe y → observe x))
    (related : relates (read (category.alignment category.current position))
      (read (category.tick.alignment .self position)))
    (available : Nonempty (family (Quot.mk relates (read (category.alignment category.current position)))
      (observe (read (category.alignment category.current position))))) :
    family (Quot.mk relates (read (category.tick.alignment .self position)))
      (observe (read (category.tick.alignment .self position))) :=
  ?_

end N
