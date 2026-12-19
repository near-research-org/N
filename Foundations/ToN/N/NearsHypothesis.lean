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

end N
