/-!
# Reversible comparisons

This file runs with the Lean prelude alone. Its state and moves use only
finite choices. The order lists the source, target and unused axis. The
three imaginary signs travel with those axes. The fourth sign is h.
false is negative and true positive in a state. When interpreting a state
as an instruction relative to base, true means to reverse a sign.

The word length is unrestricted. Counting the resulting operations is
separate from implementing the moves or composing them.
-/
namespace SignedSteps
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

inductive Order where
  | xyz | yzx | zxy | yxz | xzy | zyx
  deriving DecidableEq
open Order

def swap : Order → Order
  | xyz => yxz | yzx => zyx | zxy => xzy
  | yxz => xyz | zyx => yzx | xzy => zxy

def roll : Order → Order
  | xyz => yzx | yzx => zxy | zxy => xyz
  | yxz => xzy | xzy => zyx | zyx => yxz

structure State where
  order : Order
  h : Bool
  src : Bool
  dst : Bool
  rest : Bool
  deriving DecidableEq

def base : State := ⟨xyz,false,false,false,false⟩

inductive Move where
  | tick | around | partner | anti
  deriving DecidableEq
open Move

-- 'around' is the proposed extra operation: continue through the third
-- member of the same ordered triangle. It is not elapsed physical time.
def step (s : State) : Move → State
  | tick => ⟨swap s.order, s.h, s.dst, !s.src, s.rest⟩
  | around => ⟨roll s.order, s.h, s.dst, s.rest, s.src⟩
  | partner => {s with h := !s.h}
  | anti => ⟨s.order, !s.h, !s.src, !s.dst, !s.rest⟩

def run (s : State) : List Move → State
  | [] => s
  | m :: ms => run (step s m) ms

theorem append (s : State) (p q : List Move) :
    run s (p ++ q) = run (run s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons m p ih => exact ih (step s m)

-- Reorder the roles of the current state as specified by the instruction.
def reorder (s : State) : Order → State
  | xyz => s
  | yzx => step s around
  | zxy => step (step s around) around
  | yxz => ⟨swap s.order, s.h, s.dst, s.src, s.rest⟩
  | xzy => ⟨roll (swap s.order), s.h, s.src, s.rest, s.dst⟩
  | zyx => ⟨roll (roll (swap s.order)), s.h, s.rest, s.dst, s.src⟩

def applyCode (s code : State) : State :=
  let r := reorder s code.order
  ⟨r.order, r.h != code.h, r.src != code.src, r.dst != code.dst, r.rest != code.rest⟩

theorem neutral (s : State) : applyCode s base = s ∧ applyCode base s = s := by
  rcases s with ⟨o,h,a,b,c⟩
  cases o <;> cases h <;> cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl⟩

-- Check the two local orders and the move. The sign bits remain arbitrary.
theorem commute (s z : State) (m : Move) :
    step (applyCode s z) m = applyCode s (step z m) := by
  have xs (a b : Bool) : (!(a != b)) = (a != (!b)) := by cases a <;> cases b <;> rfl
  rcases z with ⟨o,h,a,b,c⟩
  cases o <;> cases m <;> dsimp only [step,applyCode,reorder,swap,roll]
  all_goals try rfl
  all_goals repeat rw [xs]
  all_goals cases s.order <;> rfl

theorem transport (s z : State) (p : List Move) :
    run (applyCode s z) p = applyCode s (run z p) := by
  induction p generalizing z with
  | nil => rfl
  | cons m ms ih => rw [run,commute,ih,run]

theorem effect (s : State) (p : List Move) :
    run s p = applyCode s (run base p) := by
  have e := transport s base p
  rw [(neutral s).1] at e
  exact e

-- Construct a word for any desired effect. First line up the axes.
-- Double ticks flip the first two signs. Conjugating this move by the
-- triangle cycle gives a flip of the last two. The remaining two moves
-- set the parity and the real sign independently.
def align : Order → List Move
  | xyz => [] | yzx => [around] | zxy => [around,around]
  | yxz => [tick] | xzy => [tick,around] | zyx => [tick,around,around]

def odd : Order → Bool
  | xyz | yzx | zxy => false
  | yxz | xzy | zyx => true

def parity (s : State) : Bool := ((s.src != s.dst) != s.rest) != odd s.order

def program (s : State) : List Move :=
  let start := align s.order
  let p := parity s
  let middle := start ++ (if p then [anti] else []) ++ (if s.h != p then [partner] else [])
  let y := run base middle
  middle ++ (if s.src != y.src then [tick,tick] else []) ++
    (if s.rest != y.rest then [around,tick,tick,around,around] else [])

local instance {P : Order → Prop} [DecidablePred P] : Decidable (∀ o, P o) :=
  decidable_of_iff (P xyz ∧ P yzx ∧ P zxy ∧ P yxz ∧ P xzy ∧ P zyx) (by
    constructor
    · rintro ⟨a,b,c,d,e,f⟩ o
      cases o <;> assumption
    · exact fun h => ⟨h _,h _,h _,h _,h _,h _⟩)
local instance {P : State → Prop} [DecidablePred P] : Decidable (∀ s, P s) :=
  decidable_of_iff (∀ o h a b c, P ⟨o,h,a,b,c⟩)
    ⟨fun f ⟨o,h,a,b,c⟩ => f o h a b c,fun f o h a b c => f ⟨o,h,a,b,c⟩⟩

theorem generate : ∀ s, run base (program s) = s := by decide

theorem execute (s z : State) : run s (program z) = applyCode s z := by
  rw [effect,generate]

theorem associative (s x y : State) :
    applyCode (applyCode s x) y = applyCode s (applyCode x y) := by
  rw [← execute, transport,execute]

def reverseStep : Move → List Move
  | tick => [tick,tick,tick] | around => [around,around]
  | partner => [partner] | anti => [anti]

def undo : List Move → List Move
  | [] => []
  | m :: ms => undo ms ++ reverseStep m

theorem cancelMove (m : Move) : ∀ s,
    run (step s m) (reverseStep m) = s ∧ step (run s (reverseStep m)) m = s := by
  cases m <;> decide

theorem cancel (s : State) (p : List Move) :
    run (run s p) (undo p) = s ∧ run (run s (undo p)) p = s := by
  induction p generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons m p ih =>
    simp only [undo,run,append]
    rw [(ih (step s m)).1,(cancelMove m s).1,(cancelMove m _).2,(ih s).2]
    exact ⟨rfl,rfl⟩

def inverse (s : State) := run base (undo (program s))

theorem inverseLaw (s : State) :
    applyCode s (inverse s) = base ∧ applyCode (inverse s) s = base := by
  constructor
  · unfold inverse
    rw [← effect]
    have h := (cancel base (program s)).1
    rwa [generate] at h
  · rw [← execute]
    exact (cancel base (program s)).2

-- Any two states determine a unique effect. The witness is computed,
-- and two different words with this effect can still have different lengths.
def between (s t : State) := applyCode (inverse s) t

theorem exactAction (s t x : State) : applyCode s x = t ↔ x = between s t := by
  unfold between
  constructor
  · rintro rfl
    rw [← associative,(inverseLaw s).2,(neutral x).2]
  · rintro rfl
    rw [← associative,(inverseLaw s).1,(neutral t).2]

theorem oneInput (p q : List Move) (s : State) (h : run s p = run s q) (t : State) :
    run t p = run t q := by
  rw [effect s p, effect s q] at h
  have eq := (exactAction s _ _).mp h
  have eq' := (exactAction s _ _).mp (Eq.refl (applyCode s (run base q)))
  rw [effect t p,effect t q,eq,← eq']

def allStates : List State :=
  [xyz,yzx,zxy,yxz,xzy,zyx].flatMap fun o =>
  [false,true].flatMap fun h => [false,true].flatMap fun a =>
  [false,true].flatMap fun b => [false,true].map fun c => ⟨o,h,a,b,c⟩

def proper (s : State) := !s.h && !parity s
def turns := allStates.filter proper
def localMove : Move → Bool | tick | around => true | partner | anti => false

private def onList (x : State) (l : List State) : Decidable (x ∈ l) :=
  match l with
  | [] => isFalse fun h => nomatch h
  | a::t => if e : x = a then isTrue (e ▸ List.Mem.head _) else
    match onList x t with
    | isTrue h => isTrue (.tail _ h)
    | isFalse n => isFalse fun h => match h with
      | .head _ => e rfl
      | .tail _ m => n m

local instance (x : State) (l : List State) : Decidable (x ∈ l) := onList x l

theorem sizes : allStates.length = 96 ∧ allStates.Nodup ∧
    (∀ s, s ∈ allStates) ∧ turns.length = 24 ∧ turns.Nodup := by decide

theorem turnWords (p : List Move) (hp : p.all localMove = true) (s : State)
    (hs : proper s = true) : proper (run s p) = true := by
  induction p generalizing s with
  | nil => exact hs
  | cons m p ih =>
    have part (x y : Bool) : (x && y) = true → x = true ∧ y = true := by
      cases x <;> cases y <;> decide
    have h := part _ _ hp
    have pres (z : Move) : ∀ q, localMove z = true → proper q = true →
        proper (step q z) = true := by cases z <;> decide
    exact ih h.2 _ (pres m s h.1 hs)

theorem turnCriterion : ∀ s, proper s = true ↔ (program s).all localMove = true := by decide
#print axioms neutral
#print axioms commute
#print axioms generate
#print axioms effect
#print axioms execute
#print axioms associative
#print axioms cancel
#print axioms inverseLaw
#print axioms exactAction
#print axioms oneInput
#print axioms sizes
#print axioms turnWords
#print axioms turnCriterion
end SignedSteps
