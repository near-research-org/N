module

prelude
public import N

namespace N

/-- An isolated turn leaves `space`, `tick`, and `handedness` unchanged. -/
public theorem Category.turn_preserves_structure.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (category : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) :
    And (Eq category.turn.space category.space)
      (And (Eq category.turn.tick category.tick)
           (Eq category.turn.handedness category.handedness)) :=
  And.intro (Eq.refl _) (And.intro (Eq.refl _) (Eq.refl _))

/-- Two isolated categories with the same alignments and handedness evolve identically
under `Category.turn`, regardless of how different their `space`s of primes are. -/
public theorem Category.turn_blind_to_space.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (first second : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent)
    (samePrevious : Eq first.previous second.previous)
    (sameAlignment : Eq first.alignment second.alignment)
    (sameHandedness : Eq first.handedness second.handedness) :
    And (Eq first.turn.previous second.turn.previous)
        (Eq first.turn.alignment second.turn.alignment) :=
  And.intro
    (Eq.subst
      (motive := fun (h : Extent → Time.Direction) => Eq first.turn.previous
        (fun tick position => Category.nextPrevious (h position) (second.alignment tick position)))
      sameHandedness
      (Eq.subst
        (motive := fun (a : Prime.{𝒩} before → Extent → Memory.Alignment) => Eq first.turn.previous
          (fun tick position => Category.nextPrevious (first.handedness position) (a tick position)))
        sameAlignment (Eq.refl first.turn.previous)))
    (Eq.subst
      (motive := fun (h : Extent → Time.Direction) => Eq first.turn.alignment
        (fun tick position => Category.nextAlignment (h position) (second.previous tick position)))
      sameHandedness
      (Eq.subst
        (motive := fun (p : Prime.{𝒩} before → Extent → Memory.Alignment) => Eq first.turn.alignment
          (fun tick position => Category.nextAlignment (first.handedness position) (p tick position)))
        samePrevious (Eq.refl first.turn.alignment)))

/-- An isolated turn is strictly position-local: what happens at `position` depends only
on that position's own handedness and alignments, never on any other position or category. -/
public theorem Category.turn_local.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (first second : Category.{𝒩, 𝒦𝒾𝓇𝒶} before Extent)
    (tick : Prime.{𝒩} before) (position : Extent)
    (samePrevious : Eq (first.previous tick position) (second.previous tick position))
    (sameAlignment : Eq (first.alignment tick position) (second.alignment tick position))
    (sameHandedness : Eq (first.handedness position) (second.handedness position)) :
    And (Eq (first.turn.previous tick position) (second.turn.previous tick position))
        (Eq (first.turn.alignment tick position) (second.turn.alignment tick position)) :=
  And.intro
    (Eq.subst (motive := fun h => Eq (first.turn.previous tick position)
        (Category.nextPrevious h (second.alignment tick position)))
      sameHandedness
      (Eq.subst (motive := fun a => Eq (first.turn.previous tick position)
          (Category.nextPrevious (first.handedness position) a))
        sameAlignment (Eq.refl (first.turn.previous tick position))))
    (Eq.subst (motive := fun h => Eq (first.turn.alignment tick position)
        (Category.nextAlignment h (second.previous tick position)))
      sameHandedness
      (Eq.subst (motive := fun p => Eq (first.turn.alignment tick position)
          (Category.nextAlignment (first.handedness position) p))
        samePrevious (Eq.refl (first.turn.alignment tick position))))

/-- Because an isolated turn cannot observe `space` or couple positions (proved above),
carrying a level-`𝒦𝒾𝓇𝒶` inhabitant across `category` to `category.turn` requires an
external coupling (`read`, `relates`, `observe`, `family`). This single open obligation
isolates that coupling until interaction is defined natively in `N`. -/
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
  -- Single open coupling obligation across one turn of a category.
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
