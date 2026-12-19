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

/-- A one-sided round trip. The return must recover what we observe at the start.
When closure is a proposition, imax keeps the entire condition in Prop. -/
def RoundTrip.{α, β, γ, δ} {source : Sort α} {via : Sort β} {result : Sort γ}
    (outward : implies source via) (inward : implies via result)
    (closes : implies result (implies source (Sort δ))) : Sort (imax α δ) :=
  -- Tick 0. Start at any point.
  ∀ (start : source),

    -- Tick 1. Travel outward.
    let across := outward start

    -- Tick 2. Compare the return with the starting point.
    closes (inward across) start

/-- A lossless encoding of the phases cannot merge distinct phases. Repeated
visits to the same phase need no distinct codes. -/
theorem RoundTrip.injective.{α, β} {phase : Sort α} {code : Sort β}
    {encode : implies phase code} {decode : implies code phase}
    (recovers : RoundTrip encode decode Eq)
    {lhs rhs : phase} (same : Eq (encode lhs) (encode rhs)) : Eq lhs rhs :=
  (recovers lhs).symm.trans ((congrArg decode same).trans (recovers rhs))

/-- The claim that two inverse maps identify their types. -/
def RoundTripEquality.{α, β} :=
  -- Tick 0. Take two types at the same level.
  fun (lhs : Sort α) => -- Memory 1
  fun (rhs : Sort α) => -- Memory 2

    -- Tick 1. Receive both directions.
    ∀ (forward : implies lhs rhs),  -- Memory 1
    ∀ (backward : implies rhs lhs), -- Memory 2

      -- Ticks 2–4. Start, cross, and return in each direction.
      let lhsRoundTrip := RoundTrip forward backward (Equal.{α, β} lhs)
      let rhsRoundTrip := RoundTrip backward forward (Equal.{α, β} rhs)

      -- Tick 5. Require equality of the types when both round trips close.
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

/-- An observation gives equivalent answers on related inputs. -/
def Respects.{α} {carrier : Sort α} (relates : implies carrier (implies carrier Prop))
    (observe : implies carrier Prop) : Prop :=
  ∀ (lhs : carrier),
  ∀ (rhs : carrier),
    implies (relates lhs rhs)
      (And (implies (observe lhs) (observe rhs)) (implies (observe rhs) (observe lhs)))

/-- A constant answer survives every step. -/
theorem Respects.constant.{α} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)} (answer : Prop) :
    Respects relates (fun _ => answer) :=
  fun _ _ _ => And.intro (fun proof => proof) (fun proof => proof)

/-- Near’s Hypothesis remains open. A phase and an invariant proposition determine a
type of possible inhabitants. Given evidence of inhabitation before a step,
produce an inhabitant after it. The output stays at its own level β. -/
def «Near’s Hypothesis».{α, β} {carrier : Sort α} (relates : implies carrier (implies carrier Prop)) :=
  -- Tick 0. Keep the phase and the local observation available to the family.
  ∀ (observe : implies carrier Prop),                          -- Memory 1
  ∀ (family : implies (Quot relates) (implies Prop (Sort β))), -- Memory 2
    let atPoint := fun point => family (Quot.mk relates point) (observe point)

    -- Tick 1. Move between related representatives.
    ∀ (lhs : carrier),
    ∀ (rhs : carrier),
      implies (Respects relates observe)
        (implies (relates lhs rhs)

          -- Tick 2. Local evidence lives in Prop. The result lives in Sort β.
          (implies (Nonempty (atPoint lhs)) (atPoint rhs)))

/-- A constant observation lets the family test equality to the initial phase. -/
theorem «Near’s Hypothesis».sound.{α} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{α, 0} relates)
    {lhs rhs : carrier} (related : relates lhs rhs) :
    Eq (Quot.mk relates lhs) (Quot.mk relates rhs) :=
  let start := Quot.mk relates lhs
  hypothesis (fun _ => True) (fun phase _ => Eq start phase) lhs rhs (Respects.constant True) related
    (Nonempty.intro (Eq.refl start))

/-- Fix the starting answer and let only the observed proposition vary. -/
theorem «Near’s Hypothesis».agree.{α} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{α, 0} relates)
    {observe : implies carrier Prop} (respects : Respects relates observe)
    {lhs rhs : carrier} (related : relates lhs rhs) : Eq (observe lhs) (observe rhs) :=
  hypothesis observe (fun _ answer => Eq (observe lhs) answer) lhs rhs respects related
    (Nonempty.intro (Eq.refl (observe lhs)))

/-- An observation respects the relation exactly when it can travel through
the quotient and recover its original answer at every representative. -/
def PredicateDescent.{α} {carrier : Sort α} (relates : implies carrier (implies carrier Prop)) : Prop :=
  ∀ (observe : implies carrier Prop),
    let Descends := Nonempty (Subtype fun read : implies (Quot relates) Prop =>
      RoundTrip (Quot.mk relates) read (fun answer start => Eq answer (observe start)))
    And (implies (Respects relates observe) Descends) (implies Descends (Respects relates observe))

/-- Agreement on related inputs permits a lift. Equality of the phases makes
every such lift invariant. -/
private theorem PredicateDescent.ofAgreement.{α} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)}
    (agree : ∀ (observe : implies carrier Prop), ∀ (lhs rhs : carrier),
      implies (Respects relates observe) (implies (relates lhs rhs) (Eq (observe lhs) (observe rhs))))
    (sound : ∀ (lhs rhs : carrier),
      implies (relates lhs rhs) (Eq (Quot.mk relates lhs) (Quot.mk relates rhs))) :
    PredicateDescent relates :=
  fun observe =>
    And.intro
      (fun respects =>
        let read := Quot.lift observe (fun lhs rhs => agree observe lhs rhs respects)
        Nonempty.intro (Subtype.mk read (fun point => Eq.refl (observe point))))
      (fun descends =>
        Nonempty.elim descends fun read =>
          fun lhs rhs related =>
            let same := (read.property lhs).symm.trans
              ((congrArg read.val (sound lhs rhs related)).trans (read.property rhs))
            And.intro
              (fun proof => Eq.subst (motive := fun answer => answer) same proof)
              (fun proof => Eq.subst (motive := fun answer => answer) same.symm proof))

/-- The two equality tests recover the full descent condition. -/
theorem «Near’s Hypothesis».descent.{α} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{α, 0} relates) :
    PredicateDescent relates :=
  PredicateDescent.ofAgreement
    (fun _ _ _ respects related => hypothesis.agree respects related)
    (fun _ _ related => hypothesis.sound related)

/-- An observation pulled back from the quotient already has its return map. -/
theorem PredicateDescent.roundTrips.{α} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)} (descent : PredicateDescent relates) :
    ObservationRoundTrips relates (Quot.mk relates) :=
  fun lhs rhs related observe =>
    let onSource := fun point => observe (Quot.mk relates point)
    (descent onSource).right
      (Nonempty.intro (Subtype.mk observe (fun point => Eq.refl (onSource point))))
      lhs rhs related

/-- Descent makes the two answers equal by reading them at the same phase. -/
theorem PredicateDescent.agree.{α} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)} (descent : PredicateDescent relates)
    {observe : implies carrier Prop} (respects : Respects relates observe)
    {lhs rhs : carrier} (related : relates lhs rhs) : Eq (observe lhs) (observe rhs) :=
  Nonempty.elim ((descent observe).left respects) fun read =>
    (read.property lhs).symm.trans
      ((congrArg read.val (descent.roundTrips.sound related)).trans (read.property rhs))

/-- Round-trip equality on propositions and observation round trips on the quotient
together imply predicate descent. -/
theorem PredicateDescent.ofRoundTrips.{α} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)}
    (equalityOfRoundTrips :
      ∀ (first : Prop), ∀ (second : Prop), (RoundTripEquality first second : Prop))
    (roundTrips : ObservationRoundTrips relates (Quot.mk relates)) :
    PredicateDescent relates :=
  PredicateDescent.ofAgreement
    (fun observe lhs rhs respects related =>
      let directions := respects lhs rhs related
      let equal := equalityOfRoundTrips (observe lhs) (observe rhs)
        directions.left directions.right
        (fun proof => Equal.refl (observe lhs) proof)
        (fun proof => Equal.refl (observe rhs) proof)
      transport Prop (observe lhs) (observe rhs) equal
        (fun answer => Eq (observe lhs) answer) (Eq.refl (observe lhs)))
    (fun _ _ related => roundTrips.sound related)

/-- A selection recovers a predecessor of every reachable point. Only the
projection back to the observed point has to close. -/
def SelectionRoundTrip.{α, β} {source : Sort α} {target : Sort β}
    (project : implies source target) :=
  let Reachable := Subtype fun point : target =>
    Nonempty (Subtype fun value : source => (Equal target (project value) point : Prop))
  Subtype fun select : implies Reachable source =>
    RoundTrip select project (fun returned start => (Equal target returned start.val : Prop))

/-- A constant family selects an inhabitant across any given step. -/
def «Near’s Hypothesis».choose.{α, β} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{α, β} relates)
    {lhs rhs : carrier} (related : relates lhs rhs)
    {result : Sort β} (available : Nonempty result) : result :=
  hypothesis (fun _ => Nonempty result) (fun _ _ => result) lhs rhs
    (Respects.constant (Nonempty result)) related available

/-- Select a predecessor together with the proof that it returns to the point.
The subtype of predecessors lives in Sort (max 1 β). -/
def «Near’s Hypothesis».selection.{α, β, γ} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{α, max 1 β} relates)
    {lhs rhs : carrier} (related : relates lhs rhs)
    {source : Sort β} {target : Sort γ} (project : implies source target) :
    SelectionRoundTrip project :=
  let pick := fun point : target =>
    let Fiber := Subtype fun value : source => (Equal target (project value) point : Prop)
    fun (reachable : Nonempty Fiber) => hypothesis.choose related reachable
  Subtype.mk (fun start => (pick start.val start.property).val)
    (fun start => (pick start.val start.property).property)

/-- Conversely, descent identifies both indices. Selection recovers an inhabitant
at the starting point, which we transport to the destination. -/
def «Near’s Hypothesis».ofDescent.{α, β} {carrier : Sort α}
    {relates : implies carrier (implies carrier Prop)}
    (descent : PredicateDescent relates)
    (recover : ∀ (result : Sort β), SelectionRoundTrip (@Nonempty.intro result)) :
    «Near’s Hypothesis».{α, β} relates :=
  fun observe family lhs rhs respects related available =>
    let Result := family (Quot.mk relates lhs) (observe lhs)
    let value := (recover Result).val (Subtype.mk available
      (Nonempty.elim available fun witness =>
        Nonempty.intro (Subtype.mk witness (Equal.refl (Nonempty Result) available))))
    let samePhase := descent.roundTrips.sound related
    let sameAnswer := descent.agree respects related
    let next := Eq.ndrec (motive := fun phase => family phase (observe lhs)) value samePhase
    Eq.ndrec (motive := family (Quot.mk relates rhs)) next sameAnswer

end N
