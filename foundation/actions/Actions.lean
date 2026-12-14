import FTN

/-!
# A number as an instruction on any evolution

The input is a local transition and a state. A uniform instruction respects
every map carrying steps to steps. No duration is supplied to the instruction.
All characterizations here are pointwise, so they need no function extensionality.
-/
namespace FTN.Actions
open Natural
open ToN.HurwitzReturn ToN.HurwitzReturn.Division
attribute [local instance] instMulD

abbrev Instruction := (A : Type) → (A → A) → A → A

def Uniform (p : Instruction) : Prop :=
  ∀ {A B : Type} (s : A → A) (t : B → B) (h : A → B),
    (∀ a, h (s a) = t (h a)) → ∀ a, h (p A s a) = p B t (h a)

def run (n : Carrier) : Instruction := fun _ s x => Natural.iterate x s n
def duration (p : Instruction) := p Carrier next origin

theorem eval (n : Nat) {A : Type} (s : A → A) (x : A) :
    run (Natural.numeral n) A s x = Nat.rec (motive := fun _ => A) x (fun _ y => s y) n := by
  unfold run Natural.iterate
  rw [fromNat]

theorem start {A : Type} (s : A → A) (x : A) : run origin A s x = x := rfl

theorem advance (n : Carrier) {A : Type} (s : A → A) (x : A) :
    run (next n) A s x = s (run n A s x) := by
  obtain ⟨n,rfl⟩ := onto n
  rw [step,eval,eval]

theorem preserves (n : Carrier) : Uniform (run n) := by
  intro A B s t h law a
  induction n using Natural.inductionOn with
  | z => rfl
  | s n ih => rw [advance,advance,law,ih]

theorem recover (n : Carrier) : duration (run n) = n := by
  unfold duration
  induction n using Natural.inductionOn with
  | z => rfl
  | s n ih => rw [advance,ih]

theorem forced (p : Instruction) (hp : Uniform p) (A : Type) (s : A → A) (x : A) :
    run (duration p) A s x = p A s x :=
  hp next s (fun n => run n A s x) (fun n => advance n s x) origin

/-- This condition mentions neither durations nor the arithmetic of a clock. -/
theorem classify (p : Instruction) :
    Uniform p ↔ ∃ n : Carrier, (∀ A s x, run n A s x = p A s x) ∧
      ∀ m : Carrier, (∀ A s x, run m A s x = p A s x) → m = n := by
  constructor
  · intro hp
    refine ⟨duration p,forced p hp,fun m hm => ?_⟩
    exact (recover m).symm.trans (hm Carrier next origin)
  · rintro ⟨n,h,_⟩ A B s t g e x
    rw [← h,← h]
    exact preserves n s t g e x

/-- A representative need not be unique. Its norm is the unique duration. -/
def count (q : D) : Carrier := ⟨_,q,rfl⟩
theorem count_eq (q : D) : count q = Natural.numeral (weight q) := Subtype.ext (normIdentity q)

theorem allDurations (n : Carrier) : ∃ q : D, n = count q := by
  obtain ⟨q,h⟩ := n.property
  exact ⟨q,Subtype.ext h⟩

theorem indistinguishable (q r : D) :
    (∀ A s x, run (count q) A s x = run (count r) A s x) ↔ weight q = weight r := by
  rw [count_eq,count_eq]
  constructor
  · intro h
    have e := (recover _).symm.trans ((h Carrier next origin).trans (recover _))
    exact (fromNat _).symm.trans ((congrArg read e).trans (fromNat _))
  · rintro e
    rw [e]
    exact fun _ _ _ => rfl

theorem chain (m n : Carrier) (A : Type) (s : A → A) (x : A) :
    run (plus m n) A s x = run n A s (run m A s x) := by
  obtain ⟨i,rfl⟩ := onto m
  obtain ⟨j,rfl⟩ := onto n
  rw [sum]
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,← step,advance,ih,← step,advance]

theorem repeatBlock (m n : Carrier) (A : Type) (s : A → A) (x : A) :
    run (times m n) A s x = run n A (run m A s) x := by
  obtain ⟨i,rfl⟩ := onto m
  obtain ⟨j,rfl⟩ := onto n
  rw [product]
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,← sum,chain,ih,← step,advance]

theorem multiply (q r : D) (A : Type) (s : A → A) (x : A) :
    run (count (q*r)) A s x = run (count r) A (run (count q) A s) x := by
  rw [count_eq,count_eq,count_eq,sizeProduct,← product,repeatBlock]

/-- On the actual FTN histories, the duration agrees with elapsed ticks
from *any* supplied initial state, including a nonzero starting age. -/
theorem elapsed (q : D) (x : N.Category) :
    ToN.Time.ticks x (run (count q) N.Category (N.Timed.atTime 1) x) = weight q := by
  have trace (n : Nat) :
      run (Natural.numeral n) N.Category (N.Timed.atTime 1) x = N.Timed.atTime n x := by
    induction n with
    | zero => exact (N.Timed.atZero x).symm
    | succ n ih => rw [← step,advance,ih,N.Timed.plus]
  rw [count_eq,trace,N.Timed.measured]

/-- The very same duration can update an already interacting state. -/
theorem interact (n : Carrier) (r x : N.Category) :
    run n N.Category (N.Timed.atTime 1) (N.act r x) =
    N.act r (run n N.Category (N.Timed.atTime 1) x) :=
  (preserves n _ _ (N.act r) (fun x => (N.Timed.throughAction 1 r x).symm) x).symm

#print axioms classify
#print axioms allDurations
#print axioms indistinguishable
#print axioms chain
#print axioms repeatBlock
#print axioms multiply
#print axioms elapsed
#print axioms interact
end FTN.Actions

/-!
## Reversible local evolution

The same test with a smaller class of systems. Only the forward map must
be preserved explicitly. A map commuting with a bijection also commutes
with its inverse.
-/
namespace FTN.Actions.Reversible
open Natural

structure Step (A : Type) where
  go : A → A
  back : A → A
  cancel : ∀ a, back (go a) = a
  undo : ∀ a, go (back a) = a

abbrev Instruction := (A : Type) → Step A → A → A

def Uniform (p : Instruction) : Prop :=
  ∀ {A B : Type} (s : Step A) (t : Step B) (h : A → B),
    (∀ a, h (s.go a) = t.go (h a)) → ∀ a, h (p A s a) = p B t (h a)

theorem respectsBack {A B} (s : Step A) (t : Step B) (h : A → B)
    (e : ∀ a, h (s.go a) = t.go (h a)) (a : A) : h (s.back a) = t.back (h a) := by
  have u := congrArg t.back (e (s.back a))
  rw [s.undo,t.cancel] at u
  exact u.symm

/-- The zero displacement has a single spelling. Past n means −(n+1). -/
inductive Offset where
  | future (n : Carrier)
  | past (n : Carrier)
open Offset

def asInt : Offset → Int
  | future n => .ofNat (read n)
  | past n => .negSucc (read n)

def ofInt : Int → Offset
  | .ofNat n => future (Natural.numeral n)
  | .negSucc n => past (Natural.numeral n)

theorem toFrom (i : Int) : asInt (ofInt i) = i := by
  cases i with
  | ofNat n => exact congrArg Int.ofNat (fromNat n)
  | negSucc n => exact congrArg Int.negSucc (fromNat n)

theorem fromTo (i : Offset) : ofInt (asInt i) = i := by
  cases i with
  | future n => exact congrArg future (toNat n)
  | past n => exact congrArg past (toNat n)

def forward : Offset → Offset
  | future n => future (next n)
  | past n => match read n with
    | 0 => future origin
    | k+1 => past (Natural.numeral k)

def backward : Offset → Offset
  | past n => past (next n)
  | future n => match read n with
    | 0 => past origin
    | k+1 => future (Natural.numeral k)

theorem fPast (k : Nat) : forward (past (Natural.numeral (k+1))) = past (Natural.numeral k) := by
  rw [forward]
  rw [fromNat]

theorem bFuture (k : Nat) : backward (future (Natural.numeral (k+1))) = future (Natural.numeral k) := by
  rw [backward]
  rw [fromNat]

def line : Step Offset where
  go := forward
  back := backward
  cancel := by
    intro i
    cases i with
    | future n =>
      obtain ⟨k,rfl⟩ := onto n
      change backward (future (next _)) = _
      rw [step,bFuture]
    | past n =>
      obtain ⟨k,rfl⟩ := onto n
      cases k with
      | zero => rfl
      | succ k => rw [fPast,← step]; rfl
  undo := by
    intro i
    cases i with
    | past n =>
      obtain ⟨k,rfl⟩ := onto n
      change forward (past (next _)) = _
      rw [step,fPast]
    | future n =>
      obtain ⟨k,rfl⟩ := onto n
      cases k with
      | zero => rfl
      | succ k => rw [bFuture,← step]; rfl

def run : Offset → Instruction
  | future n => fun A s x => Actions.run n A s.go x
  | past n => fun A s x => Actions.run n A s.back (s.back x)

def offset (p : Instruction) := p Offset line (future origin)

theorem advances (i : Offset) (A : Type) (s : Step A) (x : A) :
    run (line.go i) A s x = s.go (run i A s x) := by
  cases i with
  | future n => exact advance n s.go x
  | past n =>
    obtain ⟨k,rfl⟩ := onto n
    cases k with
    | zero => exact (s.undo x).symm
    | succ k =>
      change run (forward (past (Natural.numeral (k+1)))) A s x = _
      rw [fPast,← step]
      change Actions.run (Natural.numeral k) A s.back (s.back x) =
        s.go (Actions.run (next (Natural.numeral k)) A s.back (s.back x))
      rw [advance,s.undo]

theorem preserves (i : Offset) : Uniform (run i) := by
  intro A B s t h e x
  cases i with
  | future n => exact Actions.preserves n _ _ h e x
  | past n =>
    have b := respectsBack s t h e
    unfold run
    rw [Actions.preserves n _ _ h b,b]

theorem recover (i : Offset) : offset (run i) = i := by
  unfold offset
  cases i with
  | future n =>
    change Actions.run n Offset line.go (future origin) = _
    induction n using Natural.inductionOn with
    | z => rfl
    | s n ih => rw [advance,ih]; rfl
  | past n =>
    change Actions.run n Offset line.back (past origin) = _
    induction n using Natural.inductionOn with
    | z => rfl
    | s n ih => rw [advance,ih]; rfl

theorem classify (p : Instruction) :
    Uniform p ↔ ∃ i : Offset, (∀ A s x, run i A s x = p A s x) ∧
      ∀ j : Offset, (∀ A s x, run j A s x = p A s x) → j = i := by
  constructor
  · intro hp
    refine ⟨offset p,fun A s x => ?_,fun j hj => ?_⟩
    · exact hp line s (fun i => run i A s x) (fun i => advances i A s x) (future origin)
    · exact (recover j).symm.trans (hj Offset line (future origin))
  · rintro ⟨i,h,_⟩ A B s t g e x
    rw [← h,← h]
    exact preserves i s t g e x

#print axioms toFrom
#print axioms fromTo
#print axioms classify
end FTN.Actions.Reversible
