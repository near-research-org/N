prelude

noncomputable section

universe tick1 tick2 tick3

inductive PUnit : Type tick1 where
  | unit : PUnit

def Unit : Type := PUnit
@[match_pattern] def Unit.unit : Unit := PUnit.unit

def lcErased : Type := Unit
def lcAny : Type := Unit
def lcVoid : Type := Unit

@[inline, implicit_reducible] def id {alpha : Sort tick1} (a : alpha) : alpha := a

inductive Eq {alpha : Sort tick1} : alpha -> alpha -> Prop where
  | refl (a : alpha) : Eq a a

def Eq.ndrec.{motiveTick, indexTick} {alpha : Sort indexTick} {a : alpha} {motive : alpha -> Sort motiveTick} (m : motive a) {b : alpha} (h : Eq a b) : motive b :=
  h.rec m

theorem Eq.subst {alpha : Sort tick1} {motive : alpha -> Prop} {a b : alpha} (h1 : Eq a b) (h2 : motive a) : motive b :=
  Eq.ndrec h2 h1

def cast {alpha beta : Sort tick1} (h : Eq alpha beta) (a : alpha) : beta :=
  @Eq.ndrec (Sort tick1) alpha (fun x => x) a beta h

theorem Eq.symm {alpha : Sort tick1} {a b : alpha} (h : Eq a b) : Eq b a :=
  h.rec (Eq.refl a)

theorem Eq.trans {alpha : Sort tick1} {a b c : alpha} (h1 : Eq a b) (h2 : Eq b c) : Eq a c :=
  h2.rec h1

theorem congrArg {alpha : Sort tick1} {beta : Sort tick2} {a1 a2 : alpha} (f : alpha -> beta) (h : Eq a1 a2) : Eq (f a1) (f a2) :=
  h.rec (Eq.refl (f a1))

theorem congr {alpha : Sort tick1} {beta : Sort tick2} {f1 f2 : alpha -> beta} {a1 a2 : alpha} (h1 : Eq f1 f2) (h2 : Eq a1 a2) : Eq (f1 a1) (f2 a2) :=
  h1.rec (h2.rec (Eq.refl (f1 a1)))

inductive HEq : {alpha : Sort tick1} -> alpha -> {beta : Sort tick1} -> beta -> Prop where
  | refl {alpha : Sort tick1} (a : alpha) : HEq a a

theorem eq_of_heq {alpha : Sort tick1} {a a' : alpha} (h : HEq a a') : Eq a a' :=
  have : (alpha beta : Sort tick1) -> (a : alpha) -> (b : beta) -> HEq a b -> (h : Eq alpha beta) -> Eq (cast h a) b :=
    fun _ _ _ _ h1 => h1.rec (fun _ => Eq.refl _)
  this alpha alpha a a' h (Eq.refl _)

theorem heq_of_eq {alpha : Sort tick1} {a a' : alpha} (h : Eq a a') : HEq a a' :=
  Eq.subst h (HEq.refl a)

inductive True : Prop where
  | intro : True

inductive False : Prop where

def False.elim {C : Sort tick1} (h : False) : C :=
  h.rec

structure And (a b : Prop) : Prop where
  intro ::
  left : a
  right : b

structure Iff (P Q : Prop) : Prop where
  intro ::
  mp : P → Q
  mpr : Q → P

inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b

def Not (a : Prop) : Prop := a -> False

def Ne {alpha : Sort tick1} (a b : alpha) : Prop := Not (Eq a b)

structure Sigma (α : Type tick1) (β : α → Sort tick2) where
  fst : α
  snd : β fst

inductive Nat where
  | zero
  | succ (n : Nat)

inductive Bool where
  | false
  | true

export Bool (true false)

inductive List (α : Type tick1) where
  | nil
  | cons (head : α) (tail : List α)

inductive Option (α : Type tick1) where
  | none
  | some (val : α)
export Option (none some)

def Prod (α : Type tick1) (β : Type tick2) := Sigma α (fun _ => β)
@[match_pattern] def Prod.mk {α : Type tick1} {β : Type tick2} (x : α) (y : β) : Prod α β := ⟨x, y⟩

structure PProd (alpha : Sort tick1) (beta : Sort tick2) where
  fst : alpha
  snd : beta

structure Char where
  val : Nat

def Char.ofNat (n : Nat) : Char := ⟨n⟩

structure String where
  data : List Char

@[extern "lean_string_mk"] def String.ofList (l : List Char) : String := ⟨l⟩
@[extern "lean_string_data"] def String.toList (s : @& String) : List Char := s.data

class OfNat (α : Type tick1) (n : Nat) where
  ofNat : α
@[default_instance] instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n

@[extern "lean_nat_dec_eq"] def Nat.beq (a b : Nat) : Bool :=
  a.recOn (motive := fun _ => Nat → Bool)
    (fun m => m.casesOn true (fun _ => false))
    (fun _ eq m => m.casesOn false eq) b

def cond {α : Sort tick1} (b : Bool) (yes no : α) : α := b.casesOn no yes

theorem rfl {α : Sort tick1} {x : α} : Eq x x := Eq.refl x

def Option.map {α : Type tick1} {β : Type tick2} (f : α → β) : Option α → Option β
  | .none => .none
  | .some a => .some (f a)

def Option.isNone {α : Type tick1} : Option α → Bool
  | .none => true
  | .some _ => false

def List.map {α : Type tick1} {β : Type tick2} (f : α → β) : List α → List β :=
  List.rec .nil (fun x _ tail => .cons (f x) tail)

def Function.comp {α : Type tick1} {β : Type tick2} {γ : Type tick3} (f : β → γ) (g : α → β) (a : α) := f (g a)

@[extern "lean_nat_add"] def Nat.add (n m : Nat) : Nat := Nat.rec n (fun _ k => k.succ) m

def List.length {α : Type tick1} : List α → Nat :=
  List.rec 0 (fun _ _ n => n.succ)

def Bool.and (a b : Bool) : Bool := a.casesOn false b
def Bool.not (a : Bool) : Bool := a.casesOn true false

def List.append {α : Type tick1} : List α → List α → List α :=
  List.rec (fun ys => ys) (fun x _ append ys => .cons x (append ys))

def List.flatten {α : Type tick1} : List (List α) → List α :=
  List.rec .nil (fun xs _ tail => xs.append tail)
def List.headD {α : Type tick1} (xs : List α) (d : α) : α := xs.casesOn d (fun x _ => x)
def List.rotate {α : Type tick1} (xs : List α) : List α := xs.casesOn .nil (fun x rest => rest.append (.cons x .nil))
def List.equalBy {α : Type tick1} (eq : α → α → Bool) : List α → List α → Bool :=
  List.rec (motive := fun _ => List α → Bool)
    (fun ys => ys.casesOn true (fun _ _ => false))
    (fun x _ same ys => ys.casesOn false (fun y rest => (eq x y).and (same rest)))

def Char.beq (x y : Char) : Bool := x.val.beq y.val

@[extern "lean_nat_dec_lt"] def Nat.blt : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun y => y.casesOn false (fun _ => true))
    (fun _ lt y => y.casesOn false lt)

def Fin (n : Nat) := Sigma Nat (fun i => Eq (i.blt n) true)
def Fin.val {n : Nat} (i : Fin n) : Nat := i.1
theorem Fin.isLt {n : Nat} (i : Fin n) : Eq (i.val.blt n) true := i.2

def List.get {α : Type tick1} : (xs : List α) → Fin xs.length → α :=
  List.rec (motive := fun xs => Fin xs.length → α)
    (fun i => False.elim (@Eq.ndrec Bool false
      (fun b => match b with | false => True | true => False) True.intro true
      (i.val.casesOn (motive := fun n => Eq (Nat.blt n 0) true → Eq false true)
        id (fun _ => id) i.2)))
    (fun x xs get i => i.val.casesOn
      (motive := fun n => Eq (Nat.blt n xs.length.succ) true → α)
      (fun _ => x) (fun n h => get ⟨n, h⟩) i.2)

def Option.get {α : Type tick1} : (o : Option α) → Eq o.isNone false → α
  | .some a, _ => a
  | .none, h => False.elim (@Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h.symm)

namespace N

abbrev Frame := List (List Char)

abbrev Category := List Frame

namespace Category

def period (c : Category) : Nat := List.length c

def row (frame : Frame) := frame.headD .nil

def widest : Category → List Char :=
  List.rec (motive := fun _ => List Char) .nil fun f _ rest =>
    let here := row f
    cond (here.length.blt rest.length) rest here

def width (c : Category) := c.widest.length

private def indexOf (x : Char) : List Char → Option Nat :=
  List.rec none fun y _ found => cond (x.beq y) (some 0) (Option.map Nat.succ found)

def order (x : Char) := indexOf x "0123i5ζ7".toList

private def identityFrom (n : Nat) : List Char → Bool :=
  fun xs => List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ tail expected => match order x with
      | some k => (k.beq expected).and (tail expected.succ)
      | none => false) xs n

def primeOrders (xs : List Char) : Bool := (Nat.blt 0 xs.length).and (identityFrom 1 xs)

private def ordered (previous : Nat) : List Char → Bool :=
  fun xs => List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ tail lower => match order x with
      | none => false
      | some n => (n.blt lower).not.and (tail n)) xs previous

def monotone : Category → Bool :=
  List.rec true fun frame _ rest => match frame with
    | .cons xs .nil => (ordered 0 xs).and rest
    | _ => false

def phase (c : Category) (n : Nat) : Category :=
  Nat.rec c (fun _ current => current.rotate) n

private def reverseOnto : Category → Category → Category :=
  List.rec (motive := fun _ => Category → Category)
    id (fun f _ reverse tail => reverse (.cons f tail))

def backward : Category → Category
  | .nil => .nil
  | .cons f fs => .cons f (reverseOnto fs .nil)

private def distinctRotations (c : Category) : Category → Category → Bool :=
  List.rec (motive := fun _ => Category → Bool) (fun _ => true) fun _ _ rest current =>
    let shifted := current.rotate
    let same := List.equalBy (List.equalBy (List.equalBy Char.beq)) c shifted
    same.not.and (rest shifted)

def antiperiodic : Category → Bool
  | .nil => false
  | .cons f fs => distinctRotations (.cons f fs) fs (.cons f fs)

def valid (c : Category) := c.monotone.and c.antiperiodic

private def prependRow : List Char → Category → Option Category :=
  List.rec (motive := fun _ => Category → Option Category)
    (fun cs => cs.casesOn (some .nil) (fun _ _ => none))
    (fun x _ prepend cs =>
      let add (ys : List Char) (tail : Category) :=
        (prepend tail).map (fun cols => .cons (.cons (.cons x ys) .nil) cols)
      cs.casesOn (add .nil .nil) (fun col cols => add (row col) cols))

private def columns : Category → Option Category :=
  List.rec (motive := fun _ => Option Category) (some .nil) fun f _ rest =>
    match f, rest with
    | .cons .nil .nil, _ => none
    | _, none => none
    | _, some cs => prependRow (row f) cs

def transpose (c : Category) : Option Category :=
  match columns c with
  | none => none
  | some t => cond (c.valid.and t.valid) (some t) none

end Category
end N

end
