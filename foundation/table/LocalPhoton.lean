import SignedSteps
import HurwitzTable

/-!
# Comparing the finite actions with the free photon

The bijection below uses the previous 96 comparisons, including their
source-to-target order. A position can be any integral grid site.
"Back" requests a previous site and phase. It does not decrement the
age in N.Timed.State or postulate a physical device that reverses a clock.
-/
namespace ToN.LocalPhoton
open FTN.Hamilton FTN.Hamilton.Scalar ToN.Motion ToN.Time.Glider
open Quarks MatterTable SignedSteps SignedSteps.Order
attribute [local instance] phaseDecEq phaseMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

def asEntry (s : State) : Entry :=
  let h := s.h
  let a := s.src
  let b := s.dst
  let c := s.rest
  match s.order with
  | xyz => (⟨h,a,b,c⟩,.a,.b)
  | yzx => (⟨h,c,a,b⟩,.b,.c)
  | zxy => (⟨h,b,c,a⟩,.c,.a)
  | yxz => (⟨h,b,a,c⟩,.b,.a)
  | xzy => (⟨h,a,c,b⟩,.a,.c)
  | zyx => (⟨h,c,b,a⟩,.c,.b)

def toState (e : Entry) : State :=
  let s := e.1
  match e.2 with
  | (.a,.b) => ⟨xyz,s.h,s.r,s.g,s.b⟩
  | (.b,.c) => ⟨yzx,s.h,s.g,s.b,s.r⟩
  | (.c,.a) => ⟨zxy,s.h,s.b,s.r,s.g⟩
  | (.b,.a) => ⟨yxz,s.h,s.g,s.r,s.b⟩
  | (.a,.c) => ⟨xzy,s.h,s.r,s.b,s.g⟩
  | (.c,.b) => ⟨zyx,s.h,s.b,s.g,s.r⟩
  | (.a,.a) | (.b,.b) | (.c,.c) => base -- outside the comparison table

theorem fromState (s : State) : asEntry s ∈ entries ∧ toState (asEntry s) = s := by
  rcases s with ⟨o,h,x,y,z⟩
  cases o <;> exact ⟨(allComparisons _ _ _).mpr (by decide),rfl⟩

private theorem each {α : Type} {f : α → Bool} {l : List α}
    (h : l.all f = true) {x : α} (m : x ∈ l) : f x = true := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    have split (p q : Bool) : (p && q) = true → p = true ∧ q = true := by
      cases p <;> cases q <;> decide
    cases m with
    | head => exact (split _ _ h).1
    | tail _ t => exact ih (split _ _ h).2 t

theorem fromEntry {e : Entry} (h : e ∈ entries) : asEntry (toState e) = e := by
  have t : entries.all (fun z => decide (asEntry (toState z) = z)) = true := by decide
  exact of_decide_eq_true (each t h)

theorem moves (s : State) :
    asEntry (step s .tick) = tick (asEntry s) ∧
    asEntry (step s .partner) = (Particle.Charge.partner (asEntry s).1,(asEntry s).2) ∧
    asEntry (step s .anti) = (Particle.Charge.anti (asEntry s).1,(asEntry s).2) ∧
    (asEntry (step s .around)).1 = (asEntry s).1 ∧
    (asEntry (step s .around)).2.1 = (asEntry s).2.2 ∧
    (asEntry (step s .around)).2.2 ≠ (asEntry s).2.1 := by
  rcases s with ⟨o,h,x,y,z⟩
  cases o <;> exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +revert⟩

def readFrame (s : State) := frame (asEntry s)
def heading (s : State) := (readFrame s).1
def arm (s : State) := (readFrame s).2
def forward (s : State) := step s .tick
def back (s : State) : State := ⟨swap s.order,s.h,!s.dst,s.src,s.rest⟩

theorem onePerFrame :
    (turns.map readFrame).Nodup ∧
    frameList.all (fun f => decide (f ∈ turns.map readFrame)) = true ∧
    turns.all (fun s => decide (readFrame s ∈ frameList)) = true := by decide

theorem frameUpdate (s : State) :
    heading (forward s) = heading s ∧
    arm (forward s) = neg (cross (heading s) (arm s)) ∧
    heading (back s) = heading s ∧
    edge (asEntry (back s)) = BirthCube.backward (edge (asEntry s)) := by
  have t : allStates.all (fun z => decide (
    heading (forward z) = heading z ∧
    arm (forward z) = neg (cross (heading z) (arm z)) ∧
    heading (back z) = heading z ∧
    edge (asEntry (back z)) = BirthCube.backward (edge (asEntry z)))) = true := by decide
  exact of_decide_eq_true (each t (sizes.2.2.1 s))

-- The inputs to PhotonParity.timeReversal are a displacement and
-- consecutive transverse samples. In reverse order both factors in
-- the handedness test change sign.
theorem reversedSegment (s : State) :
    PhotonParity.Step (neg (heading s)) (arm (forward s)) (arm s) ∧
    PhotonParity.handed (neg (heading s)) (arm (forward s)) (arm s) =
      PhotonParity.handed (heading s) (arm s) (arm (forward s)) := by
  have ok : PhotonParity.Step (heading s) (arm s) (arm (forward s)) :=
    PhotonParity.alternatives.mpr
      ⟨(readout (fromState s).1).1,.inl (frameUpdate s).2.1⟩
  have tr := PhotonParity.timeReversal ok
  exact ⟨tr.1,tr.2.2.2.2⟩

theorem undoPhase (s : State) :
    back (forward s) = s ∧ forward (back s) = s ∧
    back s = forward (forward (forward s)) := by
  rcases s with ⟨o,h,x,y,z⟩
  cases o <;> cases x <;> cases y <;> exact ⟨rfl,rfl,rfl⟩

abbrev Site := Q Int
abbrev Free := Site × State
def later (x : Free) : Free := (add x.1 (heading x.2),forward x.2)
def earlier (x : Free) : Free := (add x.1 (neg (heading x.2)),back x.2)

private theorem plusMinus (p d : Site) : add (add p d) (neg d) = p := by
  have c (a b : Int) : a+b+ -b = a := by rw [add_assoc,add_neg,add_zero]
  exact Q.eq (c _ _) (c _ _) (c _ _) (c _ _)
private theorem minusPlus (p d : Site) : add (add p (neg d)) d = p := by
  have c (a b : Int) : a+ -b+b = a := by rw [add_assoc,neg_add_self,add_zero]
  exact Q.eq (c _ _) (c _ _) (c _ _) (c _ _)

theorem freeInverse (x : Free) : earlier (later x) = x ∧ later (earlier x) = x := by
  rcases x with ⟨p,s⟩
  change (add (add p (heading s)) (neg (heading (forward s))),back (forward s)) = (p,s) ∧
    (add (add p (neg (heading s))) (heading (back s)),forward (back s)) = (p,s)
  rw [(frameUpdate s).1,(frameUpdate s).2.2.1,plusMinus,minusPlus,
      (undoPhase s).1,(undoPhase s).2.1]
  exact ⟨rfl,rfl⟩

-- At a single event retain the first arm and negate the second.
-- This is the frame transformation in PhotonParity.timeReversal.
def reflectState (s : State) := {s with dst := !s.dst}
def reflectAt (x : Free) : Free := (x.1,reflectState x.2)

theorem reflection (s : State) :
    reflectState (reflectState s) = s ∧
    arm (reflectState s) = arm s ∧ heading (reflectState s) = neg (heading s) ∧
    forward (reflectState s) = reflectState (back s) := by
  have t : allStates.all (fun z => decide (
    reflectState (reflectState z) = z ∧
    arm (reflectState z) = arm z ∧ heading (reflectState z) = neg (heading z) ∧
    forward (reflectState z) = reflectState (back z))) = true := by decide
  exact of_decide_eq_true (each t (sizes.2.2.1 s))

theorem swapTime (x : Free) : later (reflectAt x) = reflectAt (earlier x) := by
  rcases x with ⟨p,s⟩
  change (add p (heading (reflectState s)),forward (reflectState s)) =
    (add p (neg (heading s)),reflectState (back s))
  rw [(reflection s).2.2.1,(reflection s).2.2.2]

def repeatStep (f : Free → Free) (x : Free) : Nat → Free
  | 0 => x
  | n+1 => f (repeatStep f x n)

-- For any duration the position and first transverse sample of the
-- reversed run agree with those of a forward run from the reflected state.
theorem anyDuration (x : Free) (n : Nat) :
    repeatStep later (reflectAt x) n = reflectAt (repeatStep earlier x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatStep,ih,swapTime,repeatStep]

theorem retrace (x : Free) (n : Nat) :
    repeatStep earlier (repeatStep later x n) n = x := by
  have commuteRun (y : Free) (m : Nat) :
      repeatStep earlier (earlier y) m = earlier (repeatStep earlier y m) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [repeatStep,ih,repeatStep]
  induction n with
  | zero => rfl
  | succ n ih =>
    change earlier (repeatStep earlier (later (repeatStep later x n)) n) = x
    rw [← commuteRun,(freeInverse _).1,ih]

-- A simple multiplication invariant separates these equally large sets.
-- Count the identity together with all elements of order two.
theorem differentProducts :
    (turns.filter (fun s => decide (applyCode s s = base))).length = 10 ∧
    (HurwitzShells.units.filter (fun q => decide (mul q q = scalar 4))).length = 2 := by
  decide

-- Local playback on independent factors. No interaction is assumed.
def onLeft (p : Free × Free) := (earlier p.1,p.2)
def onRight (p : Free × Free) := (p.1,later p.2)

theorem separate (x y : Free) :
    onLeft (onRight (x,y)) = onRight (onLeft (x,y)) ∧
    (later (onLeft (onRight (x,y))).1,earlier (onLeft (onRight (x,y))).2) = (x,y) :=
  ⟨rfl,congr (congrArg Prod.mk (freeInverse x).2) (freeInverse y).1⟩

#print axioms fromState
#print axioms fromEntry
#print axioms moves
#print axioms onePerFrame
#print axioms frameUpdate
#print axioms reversedSegment
#print axioms undoPhase
#print axioms freeInverse
#print axioms reflection
#print axioms swapTime
#print axioms anyDuration
#print axioms retrace
#print axioms differentProducts
#print axioms separate
end ToN.LocalPhoton
