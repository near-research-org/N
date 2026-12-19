module

prelude
public import N

namespace N

/-- Carry an inhabitant across one turn of a category (`category` to `category.turn`),
between related readings of the alignment at a position, for any family indexed by the
quotient class and an invariant proposition. -/
public theorem «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} :
    Nonempty (
      ∀ {before : Sort 𝒩} {Extent : Sort 0}
        (category : Category.{𝒩, 0} before Extent) (position : Extent)
        (read : Memory.Alignment → before)
        (relates : before → before → Prop) (observe : before → Prop)
        (family : Quot relates → Prop → Sort 𝒦𝒾𝓇𝒶),
        let start := read (category.alignment category.tick position)
        let finish := read (category.turn.alignment category.turn.tick position)
        (∀ x y, relates x y → And (observe x → observe y) (observe y → observe x)) →
        relates start finish →
        Nonempty (family (Quot.mk relates start) (observe start)) →
        family (Quot.mk relates finish) (observe finish)) :=
  Nonempty.intro carry
where
  -- Single open obligation across one turn of a category.
  carry {before : Sort 𝒩} {Extent : Sort 0}
      (category : Category.{𝒩, 0} before Extent) (position : Extent)
      (read : Memory.Alignment → before)
      (relates : before → before → Prop) (observe : before → Prop)
      (family : Quot relates → Prop → Sort 𝒦𝒾𝓇𝒶)
      (respects : ∀ x y, relates x y → And (observe x → observe y) (observe y → observe x))
      (related : relates (read (category.alignment category.tick position))
        (read (category.turn.alignment category.turn.tick position)))
      (available : Nonempty (family (Quot.mk relates (read (category.alignment category.tick position)))
        (observe (read (category.alignment category.tick position))))) :
      family (Quot.mk relates (read (category.turn.alignment category.turn.tick position)))
        (observe (read (category.turn.alignment category.turn.tick position))) :=
    ?_

end N
