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

/-- Pointwise four-turn closure of any category, proved in `Sort 0` with zero axioms
via `Category.close`. Three more turns after `category.turn` therefore recover the
pre-turn alignment at every `(tick, position)`. -/
public theorem Category.turn_four.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    (tick : Prime.{𝒩} before) (position : Extent) :
    Category.close.{𝒩, 𝒦𝒾𝓇𝒶, 0} (before := before) (Extent := Extent) (fun turned =>
      And (Eq (turned.turn.turn.turn.turn.previous tick position) (turned.previous tick position))
          (Eq (turned.turn.turn.turn.turn.alignment tick position) (turned.alignment tick position))) :=
  fun category =>
    let stepPrev (d : Time.Direction) (a : Memory.Alignment) :
        Eq (Category.nextPrevious d (Category.nextAlignment d
             (Category.nextPrevious d (Category.nextAlignment d (Category.nextPrevious d a)))))
           (Category.nextPrevious d a) :=
      match d, a with
      | .forward, .θ | .forward, .π | .forward, .τ
      | .backward, .θ | .backward, .π | .backward, .τ => Eq.refl _
    let stepAlign (d : Time.Direction) (p : Memory.Alignment) :
        Eq (Category.nextAlignment d (Category.nextPrevious d
             (Category.nextAlignment d (Category.nextPrevious d (Category.nextAlignment d p)))))
           (Category.nextAlignment d p) :=
      match d, p with
      | .forward, .θ | .forward, .π | .forward, .τ
      | .backward, .θ | .backward, .π | .backward, .τ => Eq.refl _
    And.intro
      (stepPrev (category.handedness position) (category.alignment tick position))
      (stepAlign (category.handedness position) (category.previous tick position))

/-- Every `Category.close` into `Sort 0` transfers across a `Category.Cycle` reset
with zero axioms, because both the reset and the target live in `Sort 0`. -/
public theorem Category.cycle_elim.{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 𝒦𝒾𝓇𝒶}
    {target : Sort 0}
    (step : Category.close.{𝒩, 𝒦𝒾𝓇𝒶, 0} (before := before) (Extent := Extent) (fun _ => target))
    (reset : Category.Cycle.{𝒩, 𝒦𝒾𝓇𝒶} before Extent) :
    target :=
  Category.Cycle.rec (fun category => step category) reset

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

/-- Near’s Hypothesis stated directly via `Category.close` and `imax`.
When `𝒦𝒾𝓇𝒶 = 0` (`propext`, `Quot.sound`), `imax` collapses the entire hypothesis
into `Sort 0` (a proof). When `𝒦𝒾𝓇𝒶 > 0` (`Classical.choice`), `imax` climbs out of
`Sort 0` via `max` to carry a witness from a collapsed `Sort 0` proof into `Sort 𝒦𝒾𝓇𝒶`.
Because an isolated turn cannot observe `space` or couple positions (proved above),
the single open goal below isolates the coupling across one closed turn. -/
public def «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} {before : Sort 𝒩} {Extent : Sort 0} :
    Category.close (before := before) (Extent := Extent) (fun turned =>
        ∀ (position : Extent)
          (read : Memory.Alignment → before)
          (relates : before → before → Prop) (observe : before → Prop)
          (family : Quot relates → Prop → Sort 𝒦𝒾𝓇𝒶),
          let start := read (turned.turn.turn.turn.alignment turned.tick position)
          let finish := read (turned.alignment turned.tick position)
          (∀ x y, relates x y → And (observe x → observe y) (observe y → observe x)) →
          relates start finish →
          Nonempty (family (Quot.mk relates start) (observe start)) →
          family (Quot.mk relates finish) (observe finish)) :=
  ?_

end N
