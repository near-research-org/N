module

prelude

-- Lean uses the runtime marker lcAny when compiling Equal.refl and transport.
public import Init.Prelude

@[expose] public section

namespace N

/-- Form a function type. At levels zero and zero, this is logical implication. -/
def implies.{𝒩, 𝒦𝒾𝓇𝒶} :=
  -- Tick 0. Receive the source and target at independent levels.
  fun (source : Sort 𝒩) =>    -- Memory 1
  fun (target : Sort 𝒦𝒾𝓇𝒶) => -- Memory 2

    -- Tick 1. Bind a hypothetical input of the source type.
    -- We use `_` because `target` is independent of the input value.
    ((∀ (_ : source),

      -- Tick 2. Specify the output type. In N, we read 𝒦𝒾𝓇𝒶 = 0 as a cycle.
      target) : Sort (imax 𝒩 𝒦𝒾𝓇𝒶))

/-- Two values are equal if every reflexive relation into Sort 𝒦𝒾𝓇𝒶 relates them. -/
def Equal.{𝒩, 𝒦𝒾𝓇𝒶} :=
  fun (carrier : Sort 𝒩) =>
  fun (lhs : carrier) =>
  fun (rhs : carrier) =>
    let Relation := implies carrier (implies carrier (Sort 𝒦𝒾𝓇𝒶))
    ∀ (relates : Relation),
      implies (∀ (value : carrier), relates value value) (relates lhs rhs)

/-- Every reflexive relation relates a value to itself. -/
def Equal.refl.{𝒩, 𝒦𝒾𝓇𝒶} (carrier : Sort 𝒩) (value : carrier) :
    Equal.{𝒩, 𝒦𝒾𝓇𝒶} carrier value value :=
  fun relates =>
  fun (reflexive : ∀ (point : carrier), relates point point) =>
    reflexive value

/-- A one-sided round trip. The return must recover what we observe at the start.
When closure is a proposition, imax keeps the entire condition in Prop. -/
def RoundTrip.{𝒩, 𝒦𝒾𝓇𝒶, γ, δ} {source : Sort 𝒩} {via : Sort 𝒦𝒾𝓇𝒶} {result : Sort γ}
    (outward : implies source via) (inward : implies via result)
    (closes : implies result (implies source (Sort δ))) : Sort (imax 𝒩 δ) :=
  -- Tick 0. Start at any point.
  ∀ (start : source),

    -- Tick 1. Travel outward.
    let across := outward start

    -- Tick 2. Compare the return with the starting point.
    closes (inward across) start

/-- A lossless encoding of the phases cannot merge distinct phases. Repeated
visits to the same phase need no distinct codes. -/
theorem RoundTrip.injective.{𝒩, 𝒦𝒾𝓇𝒶} {phase : Sort 𝒩} {code : Sort 𝒦𝒾𝓇𝒶}
    {encode : implies phase code} {decode : implies code phase}
    (recovers : RoundTrip encode decode Eq)
    {lhs rhs : phase} (same : Eq (encode lhs) (encode rhs)) : Eq lhs rhs :=
  (recovers lhs).symm.trans ((congrArg decode same).trans (recovers rhs))

/-- The claim that two inverse maps identify their types. -/
def RoundTripEquality.{𝒩, 𝒦𝒾𝓇𝒶} :=
  -- Tick 0. Take two types at the same level.
  fun (lhs : Sort 𝒩) => -- Memory 1
  fun (rhs : Sort 𝒩) => -- Memory 2

    -- Tick 1. Receive both directions.
    ∀ (forward : implies lhs rhs),  -- Memory 1
    ∀ (backward : implies rhs lhs), -- Memory 2

      -- Ticks 2–4. Start, cross, and return in each direction.
      let lhsRoundTrip := RoundTrip forward backward (Equal.{𝒩, 𝒦𝒾𝓇𝒶} lhs)
      let rhsRoundTrip := RoundTrip backward forward (Equal.{𝒩, 𝒦𝒾𝓇𝒶} rhs)

      -- Tick 5. Require equality of the types when both round trips close.
      implies lhsRoundTrip (implies rhsRoundTrip (Equal.{𝒩 + 1, 𝒦𝒾𝓇𝒶} (Sort 𝒩) lhs rhs))

/-- Transport an observation along equality by taking maps as the relation. -/
def transport.{𝒩, 𝒦𝒾𝓇𝒶} :=
  fun (carrier : Sort 𝒩) =>
  fun (lhs : carrier) =>
  fun (rhs : carrier) =>
  fun (equal : Equal.{𝒩, 𝒦𝒾𝓇𝒶} carrier lhs rhs) =>

    -- Tick 6. Choose an observation and a value at lhs.
    let Observation := implies.{𝒩, 𝒦𝒾𝓇𝒶 + 1} carrier (Sort 𝒦𝒾𝓇𝒶)
    let Transport : Sort (imax (imax 𝒩 (𝒦𝒾𝓇𝒶 + 1)) (imax 𝒦𝒾𝓇𝒶 𝒦𝒾𝓇𝒶)) :=
      ∀ (observe : Observation),
      implies.{𝒦𝒾𝓇𝒶, 𝒦𝒾𝓇𝒶} (observe lhs) (observe rhs)

    show Transport from
      fun (observe : Observation) =>    -- Memory 1
      fun (valueAtLhs : observe lhs) => -- Memory 2

        -- Tick 7. The identity map witnesses reflexivity at every point.
        let maps := fun (source : carrier) => fun (target : carrier) =>
          implies.{𝒦𝒾𝓇𝒶, 𝒦𝒾𝓇𝒶} (observe source) (observe target)
        let reflexive := fun (source : carrier) => fun (value : observe source) => value

        -- Tick 8. Apply the resulting map to obtain a value at rhs.
        equal maps reflexive valueAtLhs

/-- Every proposition about the images of related inputs admits proof transport
in both directions. Proof irrelevance makes each round trip recover its input. -/
def ObservationRoundTrips.{𝒩, 𝒦𝒾𝓇𝒶} {source : Sort 𝒩} {target : Sort 𝒦𝒾𝓇𝒶}
    (relates : implies source (implies source Prop)) (project : implies source target) : Prop :=
  ∀ (lhs : source),
  ∀ (rhs : source),
    implies (relates lhs rhs)
      (∀ (observe : implies target Prop),
        And (implies (observe (project lhs)) (observe (project rhs)))
            (implies (observe (project rhs)) (observe (project lhs))))

/-- Observe equality to the first image. Transporting reflexivity forward suffices. -/
theorem ObservationRoundTrips.sound.{𝒩, 𝒦𝒾𝓇𝒶} {source : Sort 𝒩} {target : Sort 𝒦𝒾𝓇𝒶}
    {relates : implies source (implies source Prop)} {project : implies source target}
    (roundTrips : ObservationRoundTrips relates project)
    {lhs rhs : source} (related : relates lhs rhs) : Eq (project lhs) (project rhs) :=
  let observe := fun (point : target) => Eq (project lhs) point
  let forward := (roundTrips lhs rhs related observe).left
  forward (Eq.refl (project lhs))

/-- Conversely, equality of related images transports every observation both ways. -/
theorem ObservationRoundTrips.ofSound.{𝒩, 𝒦𝒾𝓇𝒶} {source : Sort 𝒩} {target : Sort 𝒦𝒾𝓇𝒶}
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
def Respects.{𝒩} {carrier : Sort 𝒩} (relates : implies carrier (implies carrier Prop))
    (observe : implies carrier Prop) : Prop :=
  ∀ (lhs : carrier),
  ∀ (rhs : carrier),
    implies (relates lhs rhs)
      (And (implies (observe lhs) (observe rhs)) (implies (observe rhs) (observe lhs)))

/-- A constant answer survives every step. -/
theorem Respects.constant.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)} (answer : Prop) :
    Respects relates (fun _ => answer) :=
  fun _ _ _ => And.intro (fun proof => proof) (fun proof => proof)

/-- An observation respects the relation exactly when it can travel through
the quotient and recover its original answer at every representative. -/
def PredicateDescent.{𝒩} {carrier : Sort 𝒩} (relates : implies carrier (implies carrier Prop)) : Prop :=
  ∀ (observe : implies carrier Prop),
    let Descends := Nonempty (Subtype fun read : implies (Quot relates) Prop =>
      RoundTrip (Quot.mk relates) read (fun answer start => Eq answer (observe start)))
    And (implies (Respects relates observe) Descends) (implies Descends (Respects relates observe))

/-- Agreement on related inputs permits a lift. Equality of the phases makes
every such lift invariant. -/
theorem PredicateDescent.ofAgreement.{𝒩} {carrier : Sort 𝒩}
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

/-- An observation pulled back from the quotient already has its return map. -/
theorem PredicateDescent.roundTrips.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)} (descent : PredicateDescent relates) :
    ObservationRoundTrips relates (Quot.mk relates) :=
  fun lhs rhs related observe =>
    let onSource := fun point => observe (Quot.mk relates point)
    (descent onSource).right
      (Nonempty.intro (Subtype.mk observe (fun point => Eq.refl (onSource point))))
      lhs rhs related

/-- Descent makes the two answers equal by reading them at the same phase. -/
theorem PredicateDescent.agree.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)} (descent : PredicateDescent relates)
    {observe : implies carrier Prop} (respects : Respects relates observe)
    {lhs rhs : carrier} (related : relates lhs rhs) : Eq (observe lhs) (observe rhs) :=
  Nonempty.elim ((descent observe).left respects) fun read =>
    (read.property lhs).symm.trans
      ((congrArg read.val (descent.roundTrips.sound related)).trans (read.property rhs))

/-- Round-trip equality on propositions and observation round trips on the quotient
together imply predicate descent. -/
theorem PredicateDescent.ofRoundTrips.{𝒩} {carrier : Sort 𝒩}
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
def SelectionRoundTrip.{𝒩, 𝒦𝒾𝓇𝒶} {source : Sort 𝒩} {target : Sort 𝒦𝒾𝓇𝒶}
    (project : implies source target) :=
  let Reachable := Subtype fun point : target =>
    Nonempty (Subtype fun value : source => (Equal target (project value) point : Prop))
  Subtype fun select : implies Reachable source =>
    RoundTrip select project (fun returned start => (Equal target returned start.val : Prop))

/-! ## Phase transport -/

/-- A phase and an invariant proposition determine a
type of possible inhabitants. Given evidence of inhabitation before a step,
produce an inhabitant after it. The output stays at its own level 𝒦𝒾𝓇𝒶. -/
def PhaseTransport.{𝒩, 𝒦𝒾𝓇𝒶} {carrier : Sort 𝒩}
    (relates : implies carrier (implies carrier Prop)) :=
  -- Tick 0. Keep the phase and the local observation available to the family.
  ∀ (observe : implies carrier Prop),                             -- Memory 1
  ∀ (family : implies (Quot relates) (implies Prop (Sort 𝒦𝒾𝓇𝒶))), -- Memory 2
    let atPoint := fun point => family (Quot.mk relates point) (observe point)

    -- Tick 1. Move between related representatives.
    ∀ (lhs : carrier),
    ∀ (rhs : carrier),
      implies (Respects relates observe)
        (implies (relates lhs rhs)

          -- Tick 2. Local evidence lives in Prop. The result lives in Sort 𝒦𝒾𝓇𝒶.
          (implies (Nonempty (atPoint lhs)) (atPoint rhs)))

/-- A constant observation lets the family test equality to the initial phase. -/
theorem PhaseTransport.sound.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : PhaseTransport.{𝒩, 0} relates)
    {lhs rhs : carrier} (related : relates lhs rhs) :
    Eq (Quot.mk relates lhs) (Quot.mk relates rhs) :=
  let start := Quot.mk relates lhs
  hypothesis (fun _ => True) (fun phase _ => Eq start phase) lhs rhs (Respects.constant True) related
    (Nonempty.intro (Eq.refl start))

/-- Fix the starting answer and let only the observed proposition vary. -/
theorem PhaseTransport.agree.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : PhaseTransport.{𝒩, 0} relates)
    {observe : implies carrier Prop} (respects : Respects relates observe)
    {lhs rhs : carrier} (related : relates lhs rhs) : Eq (observe lhs) (observe rhs) :=
  hypothesis observe (fun _ answer => Eq (observe lhs) answer) lhs rhs respects related
    (Nonempty.intro (Eq.refl (observe lhs)))

/-- The two equality tests recover the full descent condition. -/
theorem PhaseTransport.descent.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : PhaseTransport.{𝒩, 0} relates) :
    PredicateDescent relates :=
  PredicateDescent.ofAgreement
    (fun _ _ _ respects related => hypothesis.agree respects related)
    (fun _ _ related => hypothesis.sound related)

/-- A constant family selects an inhabitant across any given step. -/
def PhaseTransport.choose.{𝒩, 𝒦𝒾𝓇𝒶} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : PhaseTransport.{𝒩, 𝒦𝒾𝓇𝒶} relates)
    {lhs rhs : carrier} (related : relates lhs rhs)
    {result : Sort 𝒦𝒾𝓇𝒶} (available : Nonempty result) : result :=
  hypothesis (fun _ => Nonempty result) (fun _ _ => result) lhs rhs
    (Respects.constant (Nonempty result)) related available

/-- Select a predecessor together with the proof that it returns to the point.
The subtype of predecessors lives in Sort (max 1 𝒦𝒾𝓇𝒶). -/
def PhaseTransport.selection.{𝒩, 𝒦𝒾𝓇𝒶, γ} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : PhaseTransport.{𝒩, max 1 𝒦𝒾𝓇𝒶} relates)
    {lhs rhs : carrier} (related : relates lhs rhs)
    {source : Sort 𝒦𝒾𝓇𝒶} {target : Sort γ} (project : implies source target) :
    SelectionRoundTrip project :=
  let pick := fun point : target =>
    let Fiber := Subtype fun value : source => (Equal target (project value) point : Prop)
    fun (reachable : Nonempty Fiber) => hypothesis.choose related reachable
  Subtype.mk (fun start => (pick start.val start.property).val)
    (fun start => (pick start.val start.property).property)

/-- Conversely, descent identifies both indices. Selection recovers an inhabitant
at the starting point, which we transport to the destination. -/
def PhaseTransport.ofDescent.{𝒩, 𝒦𝒾𝓇𝒶} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (descent : PredicateDescent relates)
    (recover : ∀ (result : Sort 𝒦𝒾𝓇𝒶), SelectionRoundTrip (@Nonempty.intro result)) :
    PhaseTransport.{𝒩, 𝒦𝒾𝓇𝒶} relates :=
  fun observe family lhs rhs respects related available =>
    let Result := family (Quot.mk relates lhs) (observe lhs)
    let value := (recover Result).val (Subtype.mk available
      (Nonempty.elim available fun witness =>
        Nonempty.intro (Subtype.mk witness (Equal.refl (Nonempty Result) available))))
    let samePhase := descent.roundTrips.sound related
    let sameAnswer := descent.agree respects related
    let next := Eq.ndrec (motive := fun phase => family phase (observe lhs)) value samePhase
    Eq.ndrec (motive := family (Quot.mk relates rhs)) next sameAnswer

/-! ## A single marked step -/

/-- Restrict phase transport to one step and families that only read the answer.
The family has no access to the quotient or the underlying clock. -/
def ObservationStep.{𝒩, 𝒦𝒾𝓇𝒶} {clock : Sort 𝒩}
    (step : clock → clock → Prop) (start finish : clock) :=
  ∀ (read : clock → Prop), ∀ (family : Prop → Sort 𝒦𝒾𝓇𝒶),
    Respects step read → Nonempty (family (read start)) → family (read finish)

/-- Forget the quotient coordinate at a given step. -/
def PhaseTransport.observationStep.{𝒩, 𝒦𝒾𝓇𝒶} {clock : Sort 𝒩}
    {step : clock → clock → Prop} {start finish : clock}
    (hypothesis : PhaseTransport.{𝒩, 𝒦𝒾𝓇𝒶} step) (edge : step start finish) :
    ObservationStep.{𝒩, 𝒦𝒾𝓇𝒶} step start finish :=
  fun read family => fun respects =>
    hypothesis read (fun _ => family) start finish respects edge

/-- A single marked edge can encode any pair of logically equivalent answers. -/
def ObservationStep.transport.{γ, 𝒦𝒾𝓇𝒶} {clock : Sort γ}
    {step : clock → clock → Prop} {start finish : clock}
    (mark : clock → Bool) (first : Eq (mark start) false) (last : Eq (mark finish) true)
    (cross : ObservationStep.{γ, 𝒦𝒾𝓇𝒶} step start finish)
    {lhs rhs : Prop} (directions : And (lhs → rhs) (rhs → lhs))
    (family : Prop → Sort 𝒦𝒾𝓇𝒶) (available : Nonempty (family lhs)) : family rhs :=
    -- Tick 0. Label the clock with the two equivalent answers.
    let answer := fun flag => Bool.rec (motive := fun _ => Prop) (lhs) (rhs) flag
    let read := fun point => answer (mark point)
    let same : ∀ (a b : Bool), answer a → answer b :=
      fun a b => match a, b with
        | false, false => fun proof => proof
        | false, true => directions.left
        | true, false => directions.right
        | true, true => fun proof => proof
    let invariant : Respects step read := fun x y _ =>
      And.intro (same (mark x) (mark y)) (same (mark y) (mark x))

    -- Tick 1. Change the answer while the quotient image stays fixed.
    let input := Eq.ndrec (a := false) (motive := fun b => Nonempty (family (answer b)))
      available first.symm
    let output := cross read family invariant input
    Eq.ndrec (a := mark finish) (motive := fun b => family (answer b)) output last

/-- Testing equality to the initial answer recovers propositional extensionality. -/
theorem ObservationStep.agree.{γ} {clock : Sort γ}
    {step : clock → clock → Prop} {start finish : clock}
    (mark : clock → Bool) (first : Eq (mark start) false) (last : Eq (mark finish) true)
    (cross : ObservationStep.{γ, 0} step start finish)
    {lhs rhs : Prop} (directions : And (lhs → rhs) (rhs → lhs)) : Eq lhs rhs :=
  cross.transport mark first last directions (Eq lhs) (Nonempty.intro (Eq.refl lhs))

/-- A constant family still requires unrestricted selection at the output level. -/
def ObservationStep.choose.{γ, 𝒦𝒾𝓇𝒶} {clock : Sort γ}
    {step : clock → clock → Prop} {start finish : clock}
    (cross : ObservationStep.{γ, 𝒦𝒾𝓇𝒶} step start finish)
    {result : Sort 𝒦𝒾𝓇𝒶} (available : Nonempty result) : result :=
  cross (fun _ => True) (fun _ => result) (Respects.constant True) available

/-- One distinguishable clock step handles all changes of invariant answer.
Identifying the two quotient images remains a separate obligation. -/
def PhaseTransport.ofClock.{𝒩, 𝒦𝒾𝓇𝒶, γ} {carrier : Sort 𝒩} {clock : Sort γ}
    {relates : carrier → carrier → Prop} {step : clock → clock → Prop} {start finish : clock}
    (mark : clock → Bool) (first : Eq (mark start) false) (last : Eq (mark finish) true)
    (cross : ObservationStep.{γ, 𝒦𝒾𝓇𝒶} step start finish)
    (identify : ∀ (x y : carrier), relates x y → Eq (Quot.mk relates x) (Quot.mk relates y)) :
    PhaseTransport.{𝒩, 𝒦𝒾𝓇𝒶} relates :=
  fun observe family lhs rhs respects related available =>
    let value := cross.transport mark first last (respects lhs rhs related)
      (family (Quot.mk relates lhs)) available
    -- Tick 2. Change the quotient image while the answer stays fixed.
    Eq.ndrec (motive := fun point => family point (observe rhs)) value (identify lhs rhs related)

/-! ## Directed time and signed memory -/

/-- Either handedness advances absolute time by one tick. -/
inductive Time.Direction where
  /-- Clockwise. -/
  | forward
  /-- Counterclockwise. -/
  | backward

/-- Reverse the local motion. -/
def Time.Direction.reverse : Time.Direction → Time.Direction
  | .forward => .backward
  | .backward => .forward

/-- The sign visible at a single tick. -/
inductive Memory.Sign where
  /-- Agreement. -/
  | θ
  /-- Orthogonality. -/
  | π
  /-- Disagreement. -/
  | τ

/-- A half turn exchanges agreement with disagreement. -/
def Memory.Sign.opposite : Memory.Sign → Memory.Sign
  | .θ => .τ
  | .π => .π
  | .τ => .θ

/-- The two neutral phases have the same sign and different successors. -/
inductive Memory.Phase where
  /-- Agreement. -/
  | θ
  /-- Neutral on the clockwise path from θ to τ. -/
  | π₁
  /-- Disagreement. -/
  | τ
  /-- Neutral on the clockwise path from τ to θ. -/
  | π₂

/-- Forget which visit to neutral we are on. -/
def Memory.Phase.sign : Memory.Phase → Memory.Sign
  | .θ => .θ
  | .π₁ => .π
  | .τ => .τ
  | .π₂ => .π

/-- Take one local step with the chosen handedness. -/
def Time.Direction.step : Time.Direction → Memory.Phase → Memory.Phase
  | .forward, .θ => .π₁
  | .forward, .π₁ => .τ
  | .forward, .τ => .π₂
  | .forward, .π₂ => .θ
  | .backward, .θ => .π₂
  | .backward, .π₂ => .τ
  | .backward, .τ => .π₁
  | .backward, .π₁ => .θ

/-- A backward tick undoes a forward tick and conversely. -/
theorem Time.Direction.roundTrip (direction : Time.Direction) :
    RoundTrip direction.step direction.reverse.step Eq :=
  fun phase => match direction, phase with
    | .forward, .θ | .forward, .π₁ | .forward, .τ | .forward, .π₂ => Eq.refl _
    | .backward, .θ | .backward, .π₁ | .backward, .τ | .backward, .π₂ => Eq.refl _

/-- Either direction reaches the opposite sign after two ticks. -/
theorem Time.Direction.halfTurn (direction : Time.Direction) (phase : Memory.Phase) :
    Eq (direction.step (direction.step phase)).sign phase.sign.opposite :=
  match direction, phase with
  | .forward, .θ | .forward, .π₁ | .forward, .τ | .forward, .π₂ => Eq.refl _
  | .backward, .θ | .backward, .π₁ | .backward, .τ | .backward, .π₂ => Eq.refl _

/-- Four ticks recover the complete phase, including which neutral visit it is. -/
theorem Time.Direction.fullTurn (direction : Time.Direction) (phase : Memory.Phase) :
    Eq (direction.step (direction.step (direction.step (direction.step phase)))) phase :=
  match direction, phase with
  | .forward, .θ | .forward, .π₁ | .forward, .τ | .forward, .π₂ => Eq.refl _
  | .backward, .θ | .backward, .π₁ | .backward, .τ | .backward, .π₂ => Eq.refl _

/-- Each memory stores a value and the phase that determines its sign. -/
structure Memory.{𝒩} (Value : Sort 𝒩) where
  /-- Turning the memory preserves this value. -/
  value : Value
  /-- The two neutral visits have different phases. -/
  phase : Memory.Phase

/-- The visible sign belongs to the memory. -/
def Memory.sign.{𝒩} {Value : Sort 𝒩} (memory : Memory Value) : Memory.Sign :=
  memory.phase.sign

/-- Time chooses the handedness. Only the phase of the memory changes. -/
def Memory.turn.{𝒩} {Value : Sort 𝒩} (memory : Memory Value) (direction : Time.Direction) :
    Memory Value :=
  ⟨memory.value, direction.step memory.phase⟩

/-- Changing direction undoes the turn, including at either neutral phase. -/
theorem Memory.roundTrip.{𝒩} {Value : Sort 𝒩} (memory : Memory Value)
    (direction : Time.Direction) : Eq ((memory.turn direction).turn direction.reverse) memory :=
  congrArg (Memory.mk memory.value) (direction.roundTrip memory.phase)

/-- After four turns the entire memory is restored. -/
theorem Memory.fullTurn.{𝒩} {Value : Sort 𝒩} (memory : Memory Value)
    (direction : Time.Direction) :
    Eq ((((memory.turn direction).turn direction).turn direction).turn direction) memory :=
  congrArg (Memory.mk memory.value) (direction.fullTurn memory.phase)

/-- A turn read relative to its starting position. θ names the origin of this
sequence. The underlying memories keep their own signs. -/
structure Memory.Turn.{𝒩} where
  /-- What can be read from memory. -/
  Value : Sort 𝒩
  /-- The two visits to π can be distinguished by their positions. -/
  read : Memory.Phase → Value

/-- A reading has a quotient image and an observable answer. -/
def Memory.index.{𝒩} {value : Sort 𝒩} (relates : value → value → Prop)
    (observe : value → Prop) (reading : value) : PProd (Quot relates) Prop :=
  ⟨Quot.mk relates reading, observe reading⟩

/-- From θ to π₁, produce an inhabitant of the stored type and show that both
readings have the same quotient image and observed proposition. -/
def Memory.Turn.Restore.{𝒩, 𝒦𝒾𝓇𝒶} (memory : Memory.Turn.{𝒩}) :=
  let start := memory.read .θ
  let finish := memory.read (Time.Direction.forward.step .θ)
  ∀ (relates : memory.Value → memory.Value → Prop),
  ∀ (observe : memory.Value → Prop),
    Respects relates observe → relates start finish →
    ∀ (stored : Sort 𝒦𝒾𝓇𝒶), Nonempty stored →
      PProd stored (Eq (index relates observe start) (index relates observe finish))

/-- A single restored record suffices for every family of types indexed by
the observation. Rewrite its index using the equality on the record. -/
def Memory.Turn.Restore.transport.{𝒩, 𝒦𝒾𝓇𝒶} {memory : Memory.Turn.{𝒩}}
    (restore : memory.Restore.{𝒩, 𝒦𝒾𝓇𝒶})
    (relates : memory.Value → memory.Value → Prop) (observe : memory.Value → Prop)
    (family : Quot relates → Prop → Sort 𝒦𝒾𝓇𝒶)
    (respects : Respects relates observe)
    (related : relates (memory.read .θ) (memory.read .π₁)) :
    let here := fun phase => family (Quot.mk relates (memory.read phase)) (observe (memory.read phase))
    Nonempty (here .θ) → here .π₁ :=
  fun available =>
    let start := memory.read .θ
    let stored := family (Quot.mk relates start) (observe start)
    let saved := restore relates observe respects related stored available
    Eq.ndrec (a := Memory.index relates observe (memory.read .θ))
      (motive := fun index => family index.fst index.snd) saved.fst saved.snd

/-! ## Primes -/

/-- Time starts with one phase. Each new prime retains all previous phases. -/
inductive Time.Prime where
  /-- One phase. -/
  | one
  /-- One more phase. -/
  | next (previous : Time.Prime)

/-- In an extended prime, `some` retains an earlier phase and `none` is the new phase. -/
def Time.Prime.Phase : Time.Prime → Type :=
  Time.Prime.rec (motive := fun _ => Type) Unit (fun _ earlier => Option earlier)

/-- The first phase survives each extension. -/
def Time.Prime.first : ∀ (prime : Time.Prime), prime.Phase
  | .one => Unit.unit
  | .next earlier => some earlier.first

/-- At the end of the earlier sequence, visit the new phase. -/
def Time.Prime.advance : ∀ (prime : Time.Prime), prime.Phase → Option prime.Phase
  | .one, _ => none
  | .next earlier, phase =>
    match (phase : Option earlier.Phase) with
    | some prior => some (earlier.advance prior)
    | none => none

/-- A tick at the last phase returns to the first. -/
def Time.Prime.tick (prime : Time.Prime) (phase : prime.Phase) : prime.Phase :=
  (prime.advance phase).getD prime.first

/-- Each phase of a time prime retains its own memory. -/
structure Prime.{𝒩} where
  /-- The order in which time visits the memories. -/
  time : Time.Prime
  /-- The type of the stored values. -/
  Value : Sort 𝒩
  /-- Each stored value has its own phase and sign. -/
  memory : time.Phase → Memory Value

/-- Extend the prime by one memory, preserving every earlier one. -/
def Prime.next.{𝒩} (prime : Prime.{𝒩}) (entry : Memory prime.Value) : Prime.{𝒩} :=
  ⟨prime.time.next, prime.Value, fun phase =>
    match (phase : Option prime.time.Phase) with
    | some previous => prime.memory previous
    | none => entry⟩

/-- A lift retains both the earlier value and its phase. -/
theorem Prime.retained.{𝒩} (prime : Prime.{𝒩}) (entry : Memory prime.Value)
    (phase : prime.time.Phase) : Eq ((prime.next entry).memory (some phase)) (prime.memory phase) :=
  Eq.refl _

/-- All memories turn with the chosen handedness, independently of the time index. -/
def Prime.turn.{𝒩} (prime : Prime.{𝒩}) (direction : Time.Direction) : Prime.{𝒩} :=
  { prime with memory := fun phase => (prime.memory phase).turn direction }

/-- Local reversal restores each memory. Absolute time still advances. -/
theorem Prime.memoryRoundTrip.{𝒩} (prime : Prime.{𝒩}) (direction : Time.Direction)
    (phase : prime.time.Phase) :
    Eq (((prime.turn direction).turn direction.reverse).memory phase) (prime.memory phase) :=
  (prime.memory phase).roundTrip direction

/-- Use the current visit as the origin and record the following visits in order.
The time index always advances. Handedness acts only on the memories. -/
def Prime.readTurn.{𝒩} (prime : Prime.{𝒩}) (direction : Time.Direction)
    (start : prime.time.Phase) (read : prime.Value → Memory.Sign → prime.Value) : Memory.Turn.{𝒩} :=
  let tick := prime.time.tick
  let first := prime.memory start
  let second := (prime.turn direction).memory (tick start)
  let third := ((prime.turn direction).turn direction).memory (tick (tick start))
  let fourth := (((prime.turn direction).turn direction).turn direction).memory (tick (tick (tick start)))
  ⟨prime.Value, fun
    | .θ => read first.value first.sign
    | .π₁ => read second.value second.sign
    | .τ => read third.value third.sign
    | .π₂ => read fourth.value fourth.sign⟩

/-- For either direction and at any visit, transport an inhabitant between
related readings of the memory. -/
def Prime.Carry.{𝒩, 𝒦𝒾𝓇𝒶} (prime : Prime.{𝒩}) :=
  ∀ (direction : Time.Direction),
  ∀ (phase : prime.time.Phase),
  ∀ (read : prime.Value → Memory.Sign → prime.Value),
  ∀ (relates : prime.Value → prime.Value → Prop),
  ∀ (observe : prime.Value → Prop),
  ∀ (family : Quot relates → Prop → Sort 𝒦𝒾𝓇𝒶),
    let atReading := fun value => family (Quot.mk relates value) (observe value)
    let before := prime.memory phase
    let after := (prime.turn direction).memory (prime.time.tick phase)
    let start := read before.value before.sign
    let finish := read after.value after.sign
    Respects relates observe → relates start finish → Nonempty (atReading start) → atReading finish

/-- Read any chosen visit as the start of a turn. Only the first transition
of this turn is needed for the general construction. -/
def Prime.carryOfRestore.{𝒩, 𝒦𝒾𝓇𝒶}
    (restore : ∀ (turn : Memory.Turn.{𝒩}), turn.Restore.{𝒩, 𝒦𝒾𝓇𝒶})
    (prime : Prime.{𝒩}) : prime.Carry.{𝒩, 𝒦𝒾𝓇𝒶} :=
  fun direction phase read => (restore (prime.readTurn direction phase read)).transport

/-- One memory suffices. Read its value at agreement and rhs at neutrality. -/
def PhaseTransport.ofPrime.{𝒩, 𝒦𝒾𝓇𝒶}
    (carry : ∀ (prime : Prime.{𝒩}), prime.Carry.{𝒩, 𝒦𝒾𝓇𝒶})
    {values : Sort 𝒩} (relates : values → values → Prop) :
    PhaseTransport.{𝒩, 𝒦𝒾𝓇𝒶} relates :=
  fun observe family lhs rhs respects related available =>
    let one : Prime.{𝒩} := ⟨.one, values, fun _ => ⟨lhs, .θ⟩⟩
    let read : values → Memory.Sign → values := fun value sign =>
      match sign with
      | .θ => value
      | .π => rhs
      | .τ => value
    carry one .forward Unit.unit read relates observe family respects related available

/-- Conversely, test carry on just the stored record. Its first component inhabits
`stored` and the second certifies that both readings have the same index.
The pair lives at level `max 1 𝒦𝒾𝓇𝒶` even when the stored value is a proof. -/
def Memory.Turn.restoreOfCarry.{𝒩, 𝒦𝒾𝓇𝒶}
    (carry : ∀ (prime : Prime.{𝒩}), prime.Carry.{𝒩, max 1 𝒦𝒾𝓇𝒶})
    (memory : Memory.Turn.{𝒩}) : memory.Restore.{𝒩, 𝒦𝒾𝓇𝒶} :=
  fun relates observe respects related stored available =>
    let start := memory.read .θ
    let finish := memory.read .π₁
    let original := Memory.index relates observe start
    let record := fun image answer =>
      PProd stored (Eq original (PProd.mk image answer))
    let initial := Nonempty.elim available fun value =>
      Nonempty.intro (PProd.mk value (Eq.refl original))
    PhaseTransport.ofPrime carry relates observe record start finish respects related initial

end N
