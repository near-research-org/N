prelude

-- Lean uses the runtime marker lcAny when compiling Equal.refl and transport.
import Init.Prelude

namespace N

/-- Form a function type. At levels zero and zero, this is logical implication. -/
def implies.{α, β} :=
  -- Tick 0. Receive the source and target at independent levels.
  fun (source : Sort α) => -- Memory 1
  fun (target : Sort β) => -- Memory 2

    -- Tick 1. Bind a hypothetical input of the source type.
    -- We use `_` because `target` is independent of the input value.
    ((∀ (_ : source),

      -- Tick 2. Specify the output type. In N, we read β = 0 as a cycle.
      target) : Sort (imax α β))

/-- Two values are equal if every reflexive relation into Sort β relates them. -/
def Equal.{α, β} :=
  fun (carrier : Sort α) =>
  fun (lhs : carrier) =>
  fun (rhs : carrier) =>
    let Relation := implies carrier (implies carrier (Sort β))
    ∀ (relates : Relation),
      implies (∀ (value : carrier), relates value value) (relates lhs rhs)

/-- Every reflexive relation relates a value to itself. -/
def Equal.refl.{α, β} (carrier : Sort α) (value : carrier) :
    Equal.{α, β} carrier value value :=
  fun relates =>
  fun (reflexive : ∀ (point : carrier), relates point point) =>
    reflexive value

/-- The open principle that inverse maps yield equality of their types. -/
def RoundTripEquality.{α, β} :=
  -- Tick 0. Take two types at the same level.
  fun (lhs : Sort α) => -- Memory 1
  fun (rhs : Sort α) => -- Memory 2

    -- Tick 1. Receive both directions.
    ∀ (forward : implies.{α, α} lhs rhs),  -- Memory 1
    ∀ (backward : implies.{α, α} rhs lhs), -- Memory 2

      -- Tick 2. Start at lhs.
      let lhsRoundTrip : Sort (imax α (max α (β + 1)) (imax α β) β) := -- Memory 1
        ∀ (start : lhs),

          -- Tick 3. Cross to rhs.
          let atRhs : rhs := forward start

          -- Tick 4. Require the return to equal the start.
          Equal.{α, β} lhs (backward atRhs) start

      -- Tick 2. Start at rhs.
      let rhsRoundTrip : Sort (imax α (max α (β + 1)) (imax α β) β) := -- Memory 2
        ∀ (start : rhs),

          -- Tick 3. Cross to lhs.
          let atLhs : lhs := backward start

          -- Tick 4. Require the return to equal the start.
          Equal.{α, β} rhs (forward atLhs) start

      -- Tick 5. Require equality of the types whenever both round trips close.
      implies lhsRoundTrip (implies rhsRoundTrip (Equal.{α + 1, β} (Sort α) lhs rhs))

/-- Transport an observation along equality by taking maps as the relation. -/
def transport.{α, β} :=
  fun (carrier : Sort α) =>
  fun (lhs : carrier) =>
  fun (rhs : carrier) =>
  fun (equal : Equal.{α, β} carrier lhs rhs) =>

    -- Tick 6. Choose an observation and a value at lhs.
    let Observation := implies.{α, β + 1} carrier (Sort β)
    let Transport : Sort (imax (imax α (β + 1)) (imax β β)) :=
      ∀ (observe : Observation),
      implies.{β, β} (observe lhs) (observe rhs)

    show Transport from
      fun (observe : Observation) =>    -- Memory 1
      fun (valueAtLhs : observe lhs) => -- Memory 2

        -- Tick 7. The identity map witnesses reflexivity at every point.
        let maps := fun (source : carrier) => fun (target : carrier) =>
          implies.{β, β} (observe source) (observe target)
        let reflexive := fun (source : carrier) => fun (value : observe source) => value

        -- Tick 8. Apply the resulting map to obtain a value at rhs.
        equal maps reflexive valueAtLhs

/-- Every proposition about the images of related inputs admits proof transport
in both directions. Proof irrelevance makes each round trip recover its input. -/
def ObservationRoundTrips.{α, β} {source : Sort α} {target : Sort β}
    (relates : implies source (implies source Prop)) (project : implies source target) : Prop :=
  ∀ (lhs : source),
  ∀ (rhs : source),
    implies (relates lhs rhs)
      (∀ (observe : implies target Prop),
        And (implies (observe (project lhs)) (observe (project rhs)))
            (implies (observe (project rhs)) (observe (project lhs))))

/-- Observe equality to the first image. Transporting reflexivity forward suffices. -/
theorem ObservationRoundTrips.sound.{α, β} {source : Sort α} {target : Sort β}
    {relates : implies source (implies source Prop)} {project : implies source target}
    (roundTrips : ObservationRoundTrips relates project)
    {lhs rhs : source} (related : relates lhs rhs) : Eq (project lhs) (project rhs) :=
  let observe := fun (point : target) => Eq (project lhs) point
  let forward := (roundTrips lhs rhs related observe).left
  forward (Eq.refl (project lhs))

/-- Conversely, equality of related images transports every observation both ways. -/
theorem ObservationRoundTrips.ofSound.{α, β} {source : Sort α} {target : Sort β}
    {relates : implies source (implies source Prop)} {project : implies source target}
    (identify : ∀ (lhs : source), ∀ (rhs : source),
      implies (relates lhs rhs) (Eq (project lhs) (project rhs))) :
    ObservationRoundTrips relates project :=
  fun lhs rhs related observe =>
    let same := identify lhs rhs related
    And.intro
      (fun proof => Eq.subst (motive := observe) same proof)
      (fun proof => Eq.subst (motive := observe) (Eq.symm same) proof)

/-- The open principle that each reachable point admits a selected predecessor.
Projecting it must recover the point. The original predecessor may differ. -/
def SelectionRoundTrip.{α, β} {source : Sort α} {target : Sort β}
    (project : implies source target) :=
  -- Tick 0. Start at the observed point.
  ∀ (start : target),

    -- Tick 1. Consider any predecessor in the source.
    let Predecessor := Subtype fun (value : source) =>

      -- Tick 2. Project it back and require the original observation.
      (Equal target (project value) start : Prop)

    implies (Nonempty Predecessor) Predecessor

end N
