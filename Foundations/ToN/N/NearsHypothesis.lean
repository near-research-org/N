module

prelude
public import N

@[expose] public section

namespace N

/-- Near’s Hypothesis remains open. A phase and an invariant proposition determine a
type of possible inhabitants. Given evidence of inhabitation before a step,
produce an inhabitant after it. The output stays at its own level 𝒦𝒾𝓇𝒶. -/
def «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} {carrier : Sort 𝒩}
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
theorem «Near’s Hypothesis».sound.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{𝒩, 0} relates)
    {lhs rhs : carrier} (related : relates lhs rhs) :
    Eq (Quot.mk relates lhs) (Quot.mk relates rhs) :=
  let start := Quot.mk relates lhs
  hypothesis (fun _ => True) (fun phase _ => Eq start phase) lhs rhs (Respects.constant True) related
    (Nonempty.intro (Eq.refl start))

/-- Fix the starting answer and let only the observed proposition vary. -/
theorem «Near’s Hypothesis».agree.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{𝒩, 0} relates)
    {observe : implies carrier Prop} (respects : Respects relates observe)
    {lhs rhs : carrier} (related : relates lhs rhs) : Eq (observe lhs) (observe rhs) :=
  hypothesis observe (fun _ answer => Eq (observe lhs) answer) lhs rhs respects related
    (Nonempty.intro (Eq.refl (observe lhs)))

/-- The two equality tests recover the full descent condition. -/
theorem «Near’s Hypothesis».descent.{𝒩} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{𝒩, 0} relates) :
    PredicateDescent relates :=
  PredicateDescent.ofAgreement
    (fun _ _ _ respects related => hypothesis.agree respects related)
    (fun _ _ related => hypothesis.sound related)

/-- A constant family selects an inhabitant across any given step. -/
def «Near’s Hypothesis».choose.{𝒩, 𝒦𝒾𝓇𝒶} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} relates)
    {lhs rhs : carrier} (related : relates lhs rhs)
    {result : Sort 𝒦𝒾𝓇𝒶} (available : Nonempty result) : result :=
  hypothesis (fun _ => Nonempty result) (fun _ _ => result) lhs rhs
    (Respects.constant (Nonempty result)) related available

/-- Select a predecessor together with the proof that it returns to the point.
The subtype of predecessors lives in Sort (max 1 𝒦𝒾𝓇𝒶). -/
def «Near’s Hypothesis».selection.{𝒩, 𝒦𝒾𝓇𝒶, γ} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (hypothesis : «Near’s Hypothesis».{𝒩, max 1 𝒦𝒾𝓇𝒶} relates)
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
def «Near’s Hypothesis».ofDescent.{𝒩, 𝒦𝒾𝓇𝒶} {carrier : Sort 𝒩}
    {relates : implies carrier (implies carrier Prop)}
    (descent : PredicateDescent relates)
    (recover : ∀ (result : Sort 𝒦𝒾𝓇𝒶), SelectionRoundTrip (@Nonempty.intro result)) :
    «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} relates :=
  fun observe family lhs rhs respects related available =>
    let Result := family (Quot.mk relates lhs) (observe lhs)
    let value := (recover Result).val (Subtype.mk available
      (Nonempty.elim available fun witness =>
        Nonempty.intro (Subtype.mk witness (Equal.refl (Nonempty Result) available))))
    let samePhase := descent.roundTrips.sound related
    let sameAnswer := descent.agree respects related
    let next := Eq.ndrec (motive := fun phase => family phase (observe lhs)) value samePhase
    Eq.ndrec (motive := family (Quot.mk relates rhs)) next sameAnswer

/-- Restrict Near’s Hypothesis to one step and families that only read the answer.
The family has no access to the quotient or the underlying clock. -/
def ObservationStep.{𝒩, 𝒦𝒾𝓇𝒶} {clock : Sort 𝒩}
    (step : clock → clock → Prop) (start finish : clock) :=
  ∀ (read : clock → Prop), ∀ (family : Prop → Sort 𝒦𝒾𝓇𝒶),
    Respects step read → Nonempty (family (read start)) → family (read finish)

/-- Forget the quotient coordinate at a given step. -/
def «Near’s Hypothesis».observationStep.{𝒩, 𝒦𝒾𝓇𝒶} {clock : Sort 𝒩}
    {step : clock → clock → Prop} {start finish : clock}
    (hypothesis : «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} step) (edge : step start finish) :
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
def «Near’s Hypothesis».ofClock.{𝒩, 𝒦𝒾𝓇𝒶, γ} {carrier : Sort 𝒩} {clock : Sort γ}
    {relates : carrier → carrier → Prop} {step : clock → clock → Prop} {start finish : clock}
    (mark : clock → Bool) (first : Eq (mark start) false) (last : Eq (mark finish) true)
    (cross : ObservationStep.{γ, 𝒦𝒾𝓇𝒶} step start finish)
    (identify : ∀ (x y : carrier), relates x y → Eq (Quot.mk relates x) (Quot.mk relates y)) :
    «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} relates :=
  fun observe family lhs rhs respects related available =>
    let value := cross.transport mark first last (respects lhs rhs related)
      (family (Quot.mk relates lhs)) available
    -- Tick 2. Change the quotient image while the answer stays fixed.
    Eq.ndrec (motive := fun point => family point (observe rhs)) value (identify lhs rhs related)

end N
