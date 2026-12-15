prelude

/-! # Theory of 𝒩 -/

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option genCtorIdx false
set_option bootstrap.genMatcherCode false

/-! ## Exact arithmetic and staged proof terms -/

universe u v w

noncomputable section

/-! ## 0. Raw CIC Bootstrap (Zero Imports, Zero `Init`, Zero Mathlib, Zero Axioms) -/

set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit

def lcErased : Type := PUnit
def lcAny : Type := PUnit
def lcVoid : Type := PUnit

abbrev Unit : Type := PUnit
@[match_pattern] abbrev Unit.unit : Unit := PUnit.unit

@[inline, implicit_reducible] def id {alpha : Sort u} (a : alpha) : alpha := a

inductive Empty : Type where

inductive Eq : alpha -> alpha -> Prop where
  | refl (a : alpha) : Eq a a

abbrev Eq.ndrec.{u1, u2} {alpha : Sort u2} {a : alpha} {motive : alpha -> Sort u1} (m : motive a) {b : alpha} (h : Eq a b) : motive b :=
  h.rec m

abbrev Eq.subst {alpha : Sort u} {motive : alpha -> Prop} {a b : alpha} (h1 : Eq a b) (h2 : motive a) : motive b :=
  Eq.ndrec h2 h1

abbrev cast {alpha beta : Sort u} (h : Eq alpha beta) (a : alpha) : beta :=
  @Eq.ndrec (Sort u) alpha (fun x => x) a beta h

theorem Eq.symm {alpha : Sort u} {a b : alpha} (h : Eq a b) : Eq b a :=
  h.rec (Eq.refl a)

theorem Eq.trans {alpha : Sort u} {a b c : alpha} (h1 : Eq a b) (h2 : Eq b c) : Eq a c :=
  h2.rec h1

theorem congrArg {alpha : Sort u} {beta : Sort v} {a1 a2 : alpha} (f : alpha -> beta) (h : Eq a1 a2) : Eq (f a1) (f a2) :=
  h.rec (Eq.refl (f a1))

theorem congr {alpha : Sort u} {beta : Sort v} {f1 f2 : alpha -> beta} {a1 a2 : alpha} (h1 : Eq f1 f2) (h2 : Eq a1 a2) : Eq (f1 a1) (f2 a2) :=
  h1.rec (h2.rec (Eq.refl (f1 a1)))

theorem congrArg2 {alpha : Sort u} {beta : Sort v} {gamma : Sort w} {a1 a2 : alpha} {b1 b2 : beta}
    (f : alpha -> beta -> gamma) (ha : Eq a1 a2) (hb : Eq b1 b2) : Eq (f a1 b1) (f a2 b2) :=
  congr (congrArg f ha) hb

inductive HEq : {alpha : Sort u} -> alpha -> {beta : Sort u} -> beta -> Prop where
  | refl (a : alpha) : HEq a a

theorem eq_of_heq {alpha : Sort u} {a a' : alpha} (h : HEq a a') : Eq a a' :=
  have : (alpha beta : Sort u) -> (a : alpha) -> (b : beta) -> HEq a b -> (h : Eq alpha beta) -> Eq (cast h a) b :=
    fun _ _ _ _ h1 => h1.rec (fun _ => Eq.refl _)
  this alpha alpha a a' h (Eq.refl _)

theorem heq_of_eq {alpha : Sort u} {a a' : alpha} (h : Eq a a') : HEq a a' :=
  Eq.subst h (HEq.refl a)

inductive Bool : Type where
  | false : Bool
  | true : Bool

inductive Ordering : Type where
  | lt : Ordering
  | eq : Ordering
  | gt : Ordering

inductive True : Prop where
  | intro : True

inductive False : Prop where

def False.elim {C : Sort u} (h : False) : C :=
  h.rec

structure And (a b : Prop) : Prop where
  intro ::
  left : a
  right : b

inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b

def Not (a : Prop) : Prop := a -> False

def Ne {alpha : Sort u} (a b : alpha) : Prop := Not (Eq a b)

structure Prod (alpha : Type u) (beta : Type v) where
  fst : alpha
  snd : beta

set_option bootstrap.inductiveCheckResultingUniverse false in
structure PProd (alpha : Sort u) (beta : Sort v) where
  fst : alpha
  snd : beta

inductive PSigma {alpha : Sort u} (beta : alpha -> Sort v) : Sort (max 1 u v) where
  | mk (fst : alpha) (snd : beta fst) : PSigma beta

inductive PSum (alpha : Sort u) (beta : Sort v) : Sort (max 1 u v) where
  | inl (val : alpha) : PSum alpha beta
  | inr (val : beta) : PSum alpha beta

def cond {alpha : Type u} (b : Bool) (a c : alpha) : alpha :=
  Bool.casesOn b c a

inductive PNat : Type where
  | zero : PNat
  | succ (n : PNat) : PNat

inductive List (alpha : Type u) : Type u where
  | nil : List alpha
  | cons (head : alpha) (tail : List alpha) : List alpha

/-! ## 1. `Bool` & `PNat` Helpers -/

namespace NCLean

def boolAnd : Bool -> Bool -> Bool
  | Bool.true, b => b
  | Bool.false, _ => Bool.false

theorem bool_false_ne_true (h : Eq Bool.false Bool.true) : False :=
  @Eq.ndrec Bool Bool.false (fun b => match b with | Bool.false => True | Bool.true => False) True.intro Bool.true h

theorem bool_and_left {a b : Bool} (h : Eq (boolAnd a b) Bool.true) : Eq a Bool.true :=
  match a, h with
  | Bool.true, _ => Eq.refl Bool.true
  | Bool.false, h => False.elim (bool_false_ne_true h)

theorem bool_and_right {a b : Bool} (h : Eq (boolAnd a b) Bool.true) : Eq b Bool.true :=
  match a, h with
  | Bool.true, h => h
  | Bool.false, h => False.elim (bool_false_ne_true h)

def PNat.add : PNat -> PNat -> PNat
  | a, PNat.zero => a
  | a, PNat.succ b => PNat.succ (PNat.add a b)

def PNat.mul : PNat -> PNat -> PNat
  | _, PNat.zero => PNat.zero
  | a, PNat.succ b => PNat.add (PNat.mul a b) a

def PNat.cmp : PNat -> PNat -> Ordering
  | PNat.zero, PNat.zero => Ordering.eq
  | PNat.zero, PNat.succ _ => Ordering.lt
  | PNat.succ _, PNat.zero => Ordering.gt
  | PNat.succ a, PNat.succ b => PNat.cmp a b

def PNat.beq : PNat -> PNat -> Bool
  | PNat.zero, PNat.zero => Bool.true
  | PNat.succ a, PNat.succ b => PNat.beq a b
  | _, _ => Bool.false

inductive PNat.le (a : PNat) : PNat -> Prop where
  | refl : PNat.le a a
  | step {b : PNat} : PNat.le a b -> PNat.le a (PNat.succ b)

def PNat.lt (a b : PNat) : Prop := PNat.le (PNat.succ a) b

def List.length {alpha : Type u} : List alpha -> PNat
  | List.nil => PNat.zero
  | List.cons _ xs => PNat.succ (List.length xs)

theorem nat_zero_ne_succ {n : PNat} (h : Eq PNat.zero (PNat.succ n)) : False :=
  @Eq.ndrec PNat PNat.zero (fun k => match k with | PNat.zero => True | PNat.succ _ => False) True.intro (PNat.succ n) h

def natPred : PNat -> PNat
  | PNat.zero => PNat.zero
  | PNat.succ n => n

theorem nat_succ_inj {a b : PNat} (h : Eq (PNat.succ a) (PNat.succ b)) : Eq a b :=
  congrArg natPred h

theorem ord_lt_ne_eq (h : Eq Ordering.lt Ordering.eq) : False :=
  @Eq.ndrec Ordering Ordering.lt (fun o => match o with | Ordering.lt => True | Ordering.eq => False | Ordering.gt => False) True.intro Ordering.eq h

theorem ord_gt_ne_eq (h : Eq Ordering.gt Ordering.eq) : False :=
  @Eq.ndrec Ordering Ordering.gt (fun o => match o with | Ordering.gt => True | Ordering.eq => False | Ordering.lt => False) True.intro Ordering.eq h

theorem nat_cmp_eq : forall (a b : PNat), Eq (PNat.cmp a b) Ordering.eq -> Eq a b
  | PNat.zero, PNat.zero, _ => Eq.refl PNat.zero
  | PNat.zero, PNat.succ _, h => False.elim (ord_lt_ne_eq h)
  | PNat.succ _, PNat.zero, h => False.elim (ord_gt_ne_eq h)
  | PNat.succ a, PNat.succ b, h => congrArg PNat.succ (nat_cmp_eq a b h)

theorem nat_beq_eq : forall (a b : PNat), Eq (PNat.beq a b) Bool.true -> Eq a b
  | PNat.zero, PNat.zero, _ => Eq.refl PNat.zero
  | PNat.zero, PNat.succ _, h => False.elim (bool_false_ne_true h)
  | PNat.succ _, PNat.zero, h => False.elim (bool_false_ne_true h)
  | PNat.succ a, PNat.succ b, h => congrArg PNat.succ (nat_beq_eq a b h)

theorem nat_zero_add : forall n : PNat, Eq (PNat.add PNat.zero n) n
  | PNat.zero => Eq.refl PNat.zero
  | PNat.succ n => congrArg PNat.succ (nat_zero_add n)

theorem nat_succ_add (m : PNat) : forall n : PNat, Eq (PNat.add (PNat.succ m) n) (PNat.succ (PNat.add m n))
  | PNat.zero => Eq.refl (PNat.succ m)
  | PNat.succ n => congrArg PNat.succ (nat_succ_add m n)

theorem nat_add_comm (m : PNat) : forall n : PNat, Eq (PNat.add m n) (PNat.add n m)
  | PNat.zero => Eq.symm (nat_zero_add m)
  | PNat.succ n => Eq.trans (congrArg PNat.succ (nat_add_comm m n)) (Eq.symm (nat_succ_add n m))

theorem nat_add_assoc (a b : PNat) : forall c : PNat, Eq (PNat.add (PNat.add a b) c) (PNat.add a (PNat.add b c))
  | PNat.zero => Eq.refl (PNat.add a b)
  | PNat.succ c => congrArg PNat.succ (nat_add_assoc a b c)

theorem nat_add_left_cancel : forall (k a b : PNat), Eq (PNat.add k a) (PNat.add k b) -> Eq a b
  | PNat.zero, a, b, h => Eq.trans (Eq.symm (nat_zero_add a)) (Eq.trans h (nat_zero_add b))
  | PNat.succ k, a, b, h =>
    nat_add_left_cancel k a b
      (nat_succ_inj (Eq.trans (Eq.symm (nat_succ_add k a)) (Eq.trans h (nat_succ_add k b))))

theorem nat_add_right_cancel {k a b : PNat} (h : Eq (PNat.add a k) (PNat.add b k)) : Eq a b :=
  nat_add_left_cancel k a b (Eq.trans (nat_add_comm k a) (Eq.trans h (nat_add_comm b k)))

theorem nat_add_rearr4 (w x y z : PNat) :
    Eq (PNat.add (PNat.add w x) (PNat.add y z)) (PNat.add (PNat.add w y) (PNat.add x z)) :=
  Eq.trans (nat_add_assoc w x (PNat.add y z))
    (Eq.trans
      (congrArg (PNat.add w)
        (Eq.trans (Eq.symm (nat_add_assoc x y z))
          (Eq.trans (congrArg (fun t => PNat.add t z) (nat_add_comm x y))
            (nat_add_assoc y x z))))
      (Eq.symm (nat_add_assoc w y (PNat.add x z))))

theorem nat_zero_mul : forall n : PNat, Eq (PNat.mul PNat.zero n) PNat.zero
  | PNat.zero => Eq.refl PNat.zero
  | PNat.succ n => nat_zero_mul n

theorem nat_mul_one (n : PNat) : Eq (PNat.mul n (PNat.succ PNat.zero)) n := nat_zero_add n

theorem nat_succ_mul (m : PNat) : forall n : PNat, Eq (PNat.mul (PNat.succ m) n) (PNat.add (PNat.mul m n) n)
  | PNat.zero => Eq.refl PNat.zero
  | PNat.succ n =>
    Eq.trans (congrArg (fun x => PNat.add x (PNat.succ m)) (nat_succ_mul m n))
      (Eq.trans (nat_add_assoc (PNat.mul m n) n (PNat.succ m))
        (Eq.trans
          (congrArg (PNat.add (PNat.mul m n))
            (Eq.trans (congrArg PNat.succ (nat_add_comm n m))
              (Eq.symm (nat_succ_add m n))))
          (Eq.trans
            (congrArg (PNat.add (PNat.mul m n))
              (Eq.trans (nat_succ_add m n) (Eq.refl _)))
            (Eq.symm (nat_add_assoc (PNat.mul m n) m (PNat.succ n))))))

theorem nat_one_mul (n : PNat) : Eq (PNat.mul (PNat.succ PNat.zero) n) n :=
  Eq.trans (nat_succ_mul PNat.zero n)
    (Eq.trans (congrArg (fun x => PNat.add x n) (nat_zero_mul n)) (nat_zero_add n))

theorem nat_mul_comm (m : PNat) : forall n : PNat, Eq (PNat.mul m n) (PNat.mul n m)
  | PNat.zero => Eq.symm (nat_zero_mul m)
  | PNat.succ n => Eq.trans (congrArg (fun x => PNat.add x m) (nat_mul_comm m n)) (Eq.symm (nat_succ_mul n m))

theorem nat_left_distrib (a b : PNat) : forall c : PNat, Eq (PNat.mul a (PNat.add b c)) (PNat.add (PNat.mul a b) (PNat.mul a c))
  | PNat.zero => Eq.refl (PNat.mul a b)
  | PNat.succ c =>
    Eq.trans (congrArg (fun x => PNat.add x a) (nat_left_distrib a b c))
      (nat_add_assoc (PNat.mul a b) (PNat.mul a c) a)

theorem nat_right_distrib (a b c : PNat) : Eq (PNat.mul (PNat.add a b) c) (PNat.add (PNat.mul a c) (PNat.mul b c)) :=
  Eq.trans (nat_mul_comm (PNat.add a b) c)
    (Eq.trans (nat_left_distrib c a b)
      (congrArg2 PNat.add (nat_mul_comm c a) (nat_mul_comm c b)))

theorem nat_mul_assoc (a b : PNat) : forall c : PNat, Eq (PNat.mul (PNat.mul a b) c) (PNat.mul a (PNat.mul b c))
  | PNat.zero => Eq.refl PNat.zero
  | PNat.succ c =>
    Eq.trans (congrArg (fun x => PNat.add x (PNat.mul a b)) (nat_mul_assoc a b c))
      (Eq.symm (nat_left_distrib a (PNat.mul b c) b))

theorem nat_one_add (n : PNat) : Eq (PNat.add (PNat.succ PNat.zero) n) (PNat.succ n) :=
  Eq.trans (nat_succ_add PNat.zero n) (congrArg PNat.succ (nat_zero_add n))

theorem nat_double_inj : forall (a b : PNat), Eq (PNat.add a a) (PNat.add b b) -> Eq a b
  | PNat.zero, PNat.zero, _ => Eq.refl PNat.zero
  | PNat.zero, PNat.succ b, h => False.elim (nat_zero_ne_succ h)
  | PNat.succ a, PNat.zero, h => False.elim (nat_zero_ne_succ (Eq.symm h))
  | PNat.succ a, PNat.succ b, h =>
    have ha : Eq (PNat.add (PNat.succ a) (PNat.succ a)) (PNat.succ (PNat.succ (PNat.add a a))) :=
      congrArg PNat.succ (nat_succ_add a a)
    have hb : Eq (PNat.add (PNat.succ b) (PNat.succ b)) (PNat.succ (PNat.succ (PNat.add b b))) :=
      congrArg PNat.succ (nat_succ_add b b)
    have h1 : Eq (PNat.succ (PNat.succ (PNat.add a a))) (PNat.succ (PNat.succ (PNat.add b b))) :=
      Eq.trans (Eq.symm ha) (Eq.trans h hb)
    congrArg PNat.succ (nat_double_inj a b (nat_succ_inj (nat_succ_inj h1)))

theorem nat_double_ne_double_succ : forall (a b : PNat), Eq (PNat.add a a) (PNat.succ (PNat.add b b)) -> False
  | PNat.zero, _, h => nat_zero_ne_succ h
  | PNat.succ a, PNat.zero, h =>
    have ha : Eq (PNat.add (PNat.succ a) (PNat.succ a)) (PNat.succ (PNat.succ (PNat.add a a))) :=
      congrArg PNat.succ (nat_succ_add a a)
    have h1 : Eq (PNat.succ (PNat.add a a)) PNat.zero :=
      nat_succ_inj (Eq.trans (Eq.symm ha) h)
    nat_zero_ne_succ (Eq.symm h1)
  | PNat.succ a, PNat.succ b, h =>
    have ha : Eq (PNat.add (PNat.succ a) (PNat.succ a)) (PNat.succ (PNat.succ (PNat.add a a))) :=
      congrArg PNat.succ (nat_succ_add a a)
    have hb : Eq (PNat.succ (PNat.add (PNat.succ b) (PNat.succ b))) (PNat.succ (PNat.succ (PNat.succ (PNat.add b b)))) :=
      congrArg PNat.succ (congrArg PNat.succ (nat_succ_add b b))
    nat_double_ne_double_succ a b (nat_succ_inj (nat_succ_inj (Eq.trans (Eq.symm ha) (Eq.trans h hb))))

/-! ## 2. Binary Positive Integers (`Pos`) & Signed Binary Integers (`ZInt`) -/

inductive Pos : Type where
  | xH : Pos
  | xO (p : Pos) : Pos
  | xI (p : Pos) : Pos

namespace Pos

def succ : Pos -> Pos
  | Pos.xH => Pos.xO Pos.xH
  | Pos.xO p => Pos.xI p
  | Pos.xI p => Pos.xO (succ p)

mutual
def add : Pos -> Pos -> Pos
  | Pos.xH, y => succ y
  | Pos.xO x, Pos.xH => Pos.xI x
  | Pos.xI x, Pos.xH => Pos.xO (succ x)
  | Pos.xO x, Pos.xO y => Pos.xO (add x y)
  | Pos.xO x, Pos.xI y => Pos.xI (add x y)
  | Pos.xI x, Pos.xO y => Pos.xI (add x y)
  | Pos.xI x, Pos.xI y => Pos.xO (addCarry x y)

def addCarry : Pos -> Pos -> Pos
  | Pos.xH, y => succ (succ y)
  | Pos.xO x, Pos.xH => succ (Pos.xI x)
  | Pos.xI x, Pos.xH => succ (Pos.xO (succ x))
  | Pos.xO x, Pos.xO y => Pos.xI (add x y)
  | Pos.xO x, Pos.xI y => Pos.xO (addCarry x y)
  | Pos.xI x, Pos.xO y => Pos.xO (addCarry x y)
  | Pos.xI x, Pos.xI y => Pos.xI (addCarry x y)
end

def mul : Pos -> Pos -> Pos
  | Pos.xH, y => y
  | Pos.xO x, y => Pos.xO (mul x y)
  | Pos.xI x, y => add y (Pos.xO (mul x y))

def predDouble : Pos -> Pos
  | Pos.xH => Pos.xH
  | Pos.xO p => Pos.xI (predDouble p)
  | Pos.xI p => Pos.xI (Pos.xO p)

def beq : Pos -> Pos -> Bool
  | Pos.xH, Pos.xH => Bool.true
  | Pos.xO x, Pos.xO y => beq x y
  | Pos.xI x, Pos.xI y => beq x y
  | _, _ => Bool.false

theorem beq_eq : forall (x y : Pos), Eq (beq x y) Bool.true -> Eq x y
  | Pos.xH, Pos.xH, _ => Eq.refl Pos.xH
  | Pos.xO x, Pos.xO y, h => congrArg Pos.xO (beq_eq x y h)
  | Pos.xI x, Pos.xI y, h => congrArg Pos.xI (beq_eq x y h)
  | Pos.xH, Pos.xO _, h => False.elim (bool_false_ne_true h)
  | Pos.xH, Pos.xI _, h => False.elim (bool_false_ne_true h)
  | Pos.xO _, Pos.xH, h => False.elim (bool_false_ne_true h)
  | Pos.xO _, Pos.xI _, h => False.elim (bool_false_ne_true h)
  | Pos.xI _, Pos.xH, h => False.elim (bool_false_ne_true h)
  | Pos.xI _, Pos.xO _, h => False.elim (bool_false_ne_true h)

/- Proof-only unary bridge `toNat` (NEVER called during computation) -/

def toNat : Pos -> PNat
  | Pos.xH => PNat.succ PNat.zero
  | Pos.xO p => PNat.add (toNat p) (toNat p)
  | Pos.xI p => PNat.succ (PNat.add (toNat p) (toNat p))

theorem toNat_ne_zero : forall p : Pos, Eq (toNat p) PNat.zero -> False
  | Pos.xH, h => nat_zero_ne_succ (Eq.symm h)
  | Pos.xI _, h => nat_zero_ne_succ (Eq.symm h)
  | Pos.xO p, h =>
    have hp : forall a : PNat, Eq (PNat.add a a) PNat.zero -> Eq a PNat.zero := fun a ha =>
      match a, ha with
      | PNat.zero, _ => Eq.refl PNat.zero
      | PNat.succ _, ha => False.elim (nat_zero_ne_succ (Eq.symm ha))
    toNat_ne_zero p (hp (toNat p) h)

theorem toNat_inj : forall (p q : Pos), Eq (toNat p) (toNat q) -> Eq p q
  | Pos.xH, Pos.xH, _ => Eq.refl Pos.xH
  | Pos.xH, Pos.xO q, h => False.elim (nat_double_ne_double_succ (toNat q) PNat.zero (Eq.symm h))
  | Pos.xO p, Pos.xH, h => False.elim (nat_double_ne_double_succ (toNat p) PNat.zero h)
  | Pos.xH, Pos.xI q, h =>
    have hq0 : Eq (PNat.add (toNat q) (toNat q)) PNat.zero := Eq.symm (nat_succ_inj h)
    False.elim (toNat_ne_zero (Pos.xO q) hq0)
  | Pos.xI p, Pos.xH, h =>
    have hp0 : Eq (PNat.add (toNat p) (toNat p)) PNat.zero := nat_succ_inj h
    False.elim (toNat_ne_zero (Pos.xO p) hp0)
  | Pos.xO p, Pos.xO q, h => congrArg Pos.xO (toNat_inj p q (nat_double_inj (toNat p) (toNat q) h))
  | Pos.xI p, Pos.xI q, h => congrArg Pos.xI (toNat_inj p q (nat_double_inj (toNat p) (toNat q) (nat_succ_inj h)))
  | Pos.xO p, Pos.xI q, h => False.elim (nat_double_ne_double_succ (toNat p) (toNat q) h)
  | Pos.xI p, Pos.xO q, h => False.elim (nat_double_ne_double_succ (toNat q) (toNat p) (Eq.symm h))

theorem toNat_succ : forall p : Pos, Eq (toNat (succ p)) (PNat.succ (toNat p))
  | Pos.xH => Eq.refl (PNat.succ (PNat.succ PNat.zero))
  | Pos.xO _ => Eq.refl _
  | Pos.xI p =>
    Eq.trans (congrArg2 PNat.add (toNat_succ p) (toNat_succ p))
      (congrArg PNat.succ (nat_succ_add (toNat p) (toNat p)))

theorem toNat_predDouble : forall p : Pos,
    Eq (PNat.succ (toNat (predDouble p))) (PNat.add (toNat p) (toNat p))
  | Pos.xH => Eq.refl _
  | Pos.xO p =>
    Eq.trans
      (Eq.symm (congrArg PNat.succ (nat_succ_add (toNat (predDouble p)) (toNat (predDouble p)))))
      (congrArg2 PNat.add (toNat_predDouble p) (toNat_predDouble p))
  | Pos.xI p =>
    Eq.symm (congrArg PNat.succ (nat_succ_add (PNat.add (toNat p) (toNat p)) (PNat.add (toNat p) (toNat p))))

mutual
theorem toNat_add : forall (x y : Pos), Eq (toNat (add x y)) (PNat.add (toNat x) (toNat y))
  | Pos.xH, y => Eq.trans (toNat_succ y) (Eq.symm (nat_one_add (toNat y)))
  | Pos.xO x, Pos.xH => Eq.refl _
  | Pos.xI x, Pos.xH =>
    Eq.trans (congrArg2 PNat.add (toNat_succ x) (toNat_succ x))
      (congrArg PNat.succ (nat_succ_add (toNat x) (toNat x)))
  | Pos.xO x, Pos.xO y =>
    Eq.trans (congrArg2 PNat.add (toNat_add x y) (toNat_add x y))
      (nat_add_rearr4 (toNat x) (toNat y) (toNat x) (toNat y))
  | Pos.xO x, Pos.xI y =>
    congrArg PNat.succ
      (Eq.trans (congrArg2 PNat.add (toNat_add x y) (toNat_add x y))
        (nat_add_rearr4 (toNat x) (toNat y) (toNat x) (toNat y)))
  | Pos.xI x, Pos.xO y =>
    Eq.trans
      (congrArg PNat.succ
        (Eq.trans (congrArg2 PNat.add (toNat_add x y) (toNat_add x y))
          (nat_add_rearr4 (toNat x) (toNat y) (toNat x) (toNat y))))
      (Eq.symm (nat_succ_add (PNat.add (toNat x) (toNat x)) (PNat.add (toNat y) (toNat y))))
  | Pos.xI x, Pos.xI y =>
    Eq.trans (congrArg2 PNat.add (toNat_addCarry x y) (toNat_addCarry x y))
      (Eq.trans (congrArg PNat.succ (nat_succ_add (PNat.add (toNat x) (toNat y)) (PNat.add (toNat x) (toNat y))))
        (Eq.trans (congrArg PNat.succ (congrArg PNat.succ (nat_add_rearr4 (toNat x) (toNat y) (toNat x) (toNat y))))
          (congrArg PNat.succ (Eq.symm (nat_succ_add (PNat.add (toNat x) (toNat x)) (PNat.add (toNat y) (toNat y)))))))

theorem toNat_addCarry : forall (x y : Pos), Eq (toNat (addCarry x y)) (PNat.succ (PNat.add (toNat x) (toNat y)))
  | Pos.xH, y =>
    Eq.trans (toNat_succ (succ y))
      (congrArg PNat.succ (Eq.trans (toNat_succ y) (Eq.symm (nat_one_add (toNat y)))))
  | Pos.xO x, Pos.xH => toNat_succ (Pos.xI x)
  | Pos.xI x, Pos.xH =>
    Eq.trans (toNat_succ (Pos.xO (succ x)))
      (congrArg PNat.succ
        (Eq.trans (congrArg2 PNat.add (toNat_succ x) (toNat_succ x))
          (congrArg PNat.succ (nat_succ_add (toNat x) (toNat x)))))
  | Pos.xO x, Pos.xO y =>
    congrArg PNat.succ
      (Eq.trans (congrArg2 PNat.add (toNat_add x y) (toNat_add x y))
        (nat_add_rearr4 (toNat x) (toNat y) (toNat x) (toNat y)))
  | Pos.xO x, Pos.xI y =>
    Eq.trans (congrArg2 PNat.add (toNat_addCarry x y) (toNat_addCarry x y))
      (Eq.trans (congrArg PNat.succ (nat_succ_add (PNat.add (toNat x) (toNat y)) (PNat.add (toNat x) (toNat y))))
        (congrArg PNat.succ (congrArg PNat.succ (nat_add_rearr4 (toNat x) (toNat y) (toNat x) (toNat y)))))
  | Pos.xI x, Pos.xO y =>
    Eq.trans (congrArg2 PNat.add (toNat_addCarry x y) (toNat_addCarry x y))
      (Eq.trans (congrArg PNat.succ (nat_succ_add (PNat.add (toNat x) (toNat y)) (PNat.add (toNat x) (toNat y))))
        (Eq.trans (congrArg PNat.succ (congrArg PNat.succ (nat_add_rearr4 (toNat x) (toNat y) (toNat x) (toNat y))))
          (congrArg PNat.succ (Eq.symm (nat_succ_add (PNat.add (toNat x) (toNat x)) (PNat.add (toNat y) (toNat y)))))))
  | Pos.xI x, Pos.xI y =>
    Eq.trans (congrArg PNat.succ (congrArg2 PNat.add (toNat_addCarry x y) (toNat_addCarry x y)))
      (Eq.trans (congrArg PNat.succ (congrArg PNat.succ (nat_succ_add (PNat.add (toNat x) (toNat y)) (PNat.add (toNat x) (toNat y)))))
        (Eq.trans (congrArg PNat.succ (congrArg PNat.succ (congrArg PNat.succ (nat_add_rearr4 (toNat x) (toNat y) (toNat x) (toNat y)))))
          (congrArg PNat.succ (congrArg PNat.succ (Eq.symm (nat_succ_add (PNat.add (toNat x) (toNat x)) (PNat.add (toNat y) (toNat y))))))))
end

theorem toNat_mul : forall (x y : Pos), Eq (toNat (mul x y)) (PNat.mul (toNat x) (toNat y))
  | Pos.xH, y => Eq.symm (nat_one_mul (toNat y))
  | Pos.xO x, y =>
    Eq.trans (congrArg2 PNat.add (toNat_mul x y) (toNat_mul x y))
      (Eq.symm (nat_right_distrib (toNat x) (toNat x) (toNat y)))
  | Pos.xI x, y =>
    Eq.trans (toNat_add y (Pos.xO (mul x y)))
      (Eq.trans (congrArg (PNat.add (toNat y)) (congrArg2 PNat.add (toNat_mul x y) (toNat_mul x y)))
        (Eq.trans (nat_add_comm (toNat y) (PNat.add (PNat.mul (toNat x) (toNat y)) (PNat.mul (toNat x) (toNat y))))
          (Eq.trans (congrArg (fun t => PNat.add t (toNat y)) (Eq.symm (nat_right_distrib (toNat x) (toNat x) (toNat y))))
            (Eq.symm (nat_succ_mul (PNat.add (toNat x) (toNat x)) (toNat y))))))

end Pos

inductive ZInt : Type where
  | zero : ZInt
  | pos (p : Pos) : ZInt
  | neg (p : Pos) : ZInt

namespace ZInt

def negOp : ZInt -> ZInt
  | ZInt.zero => ZInt.zero
  | ZInt.pos p => ZInt.neg p
  | ZInt.neg p => ZInt.pos p

def double : ZInt -> ZInt
  | ZInt.zero => ZInt.zero
  | ZInt.pos p => ZInt.pos (Pos.xO p)
  | ZInt.neg p => ZInt.neg (Pos.xO p)

def doublePred : ZInt -> ZInt
  | ZInt.zero => ZInt.neg Pos.xH
  | ZInt.pos p => ZInt.pos (Pos.predDouble p)
  | ZInt.neg p => ZInt.neg (Pos.xI p)

def doubleSucc : ZInt -> ZInt
  | ZInt.zero => ZInt.pos Pos.xH
  | ZInt.pos p => ZInt.pos (Pos.xI p)
  | ZInt.neg p => ZInt.neg (Pos.predDouble p)

def subPos : Pos -> Pos -> ZInt
  | Pos.xH, Pos.xH => ZInt.zero
  | Pos.xH, Pos.xO q => ZInt.neg (Pos.predDouble q)
  | Pos.xH, Pos.xI q => ZInt.neg (Pos.xO q)
  | Pos.xO p, Pos.xH => ZInt.pos (Pos.predDouble p)
  | Pos.xI p, Pos.xH => ZInt.pos (Pos.xO p)
  | Pos.xO p, Pos.xO q => double (subPos p q)
  | Pos.xO p, Pos.xI q => doublePred (subPos p q)
  | Pos.xI p, Pos.xO q => doubleSucc (subPos p q)
  | Pos.xI p, Pos.xI q => double (subPos p q)

def add : ZInt -> ZInt -> ZInt
  | ZInt.zero, y => y
  | x, ZInt.zero => x
  | ZInt.pos p, ZInt.pos q => ZInt.pos (Pos.add p q)
  | ZInt.pos p, ZInt.neg q => subPos p q
  | ZInt.neg p, ZInt.pos q => subPos q p
  | ZInt.neg p, ZInt.neg q => ZInt.neg (Pos.add p q)

def sub (a b : ZInt) : ZInt := add a (negOp b)

def mul : ZInt -> ZInt -> ZInt
  | ZInt.zero, _ => ZInt.zero
  | _, ZInt.zero => ZInt.zero
  | ZInt.pos p, ZInt.pos q => ZInt.pos (Pos.mul p q)
  | ZInt.pos p, ZInt.neg q => ZInt.neg (Pos.mul p q)
  | ZInt.neg p, ZInt.pos q => ZInt.neg (Pos.mul p q)
  | ZInt.neg p, ZInt.neg q => ZInt.pos (Pos.mul p q)

def beq : ZInt -> ZInt -> Bool
  | ZInt.zero, ZInt.zero => Bool.true
  | ZInt.pos p, ZInt.pos q => Pos.beq p q
  | ZInt.neg p, ZInt.neg q => Pos.beq p q
  | _, _ => Bool.false

def isPosBool : ZInt -> Bool
  | ZInt.pos _ => Bool.true
  | _ => Bool.false

def isNonNegBool : ZInt -> Bool
  | ZInt.zero => Bool.true
  | ZInt.pos _ => Bool.true
  | ZInt.neg _ => Bool.false

inductive NonNeg : ZInt -> Prop where
  | zero : NonNeg ZInt.zero
  | pos (p : Pos) : NonNeg (ZInt.pos p)

inductive IsPos : ZInt -> Prop where
  | pos (p : Pos) : IsPos (ZInt.pos p)

def le (a b : ZInt) : Prop := NonNeg (sub b a)
def lt (a b : ZInt) : Prop := IsPos (sub b a)

theorem beq_eq : forall (x y : ZInt), Eq (beq x y) Bool.true -> Eq x y
  | ZInt.zero, ZInt.zero, _ => Eq.refl ZInt.zero
  | ZInt.pos p, ZInt.pos q, h => congrArg ZInt.pos (Pos.beq_eq p q h)
  | ZInt.neg p, ZInt.neg q, h => congrArg ZInt.neg (Pos.beq_eq p q h)
  | ZInt.zero, ZInt.pos _, h => False.elim (bool_false_ne_true h)
  | ZInt.zero, ZInt.neg _, h => False.elim (bool_false_ne_true h)
  | ZInt.pos _, ZInt.zero, h => False.elim (bool_false_ne_true h)
  | ZInt.pos _, ZInt.neg _, h => False.elim (bool_false_ne_true h)
  | ZInt.neg _, ZInt.zero, h => False.elim (bool_false_ne_true h)
  | ZInt.neg _, ZInt.pos _, h => False.elim (bool_false_ne_true h)

theorem isPos_of_bool : forall z : ZInt, Eq (isPosBool z) Bool.true -> IsPos z
  | ZInt.pos p, _ => IsPos.pos p
  | ZInt.zero, h => False.elim (bool_false_ne_true h)
  | ZInt.neg _, h => False.elim (bool_false_ne_true h)

theorem isNonNeg_of_bool : forall z : ZInt, Eq (isNonNegBool z) Bool.true -> NonNeg z
  | ZInt.zero, _ => NonNeg.zero
  | ZInt.pos p, _ => NonNeg.pos p
  | ZInt.neg _, h => False.elim (bool_false_ne_true h)

/- Proof-only pair interpretation `toPair : ZInt -> Prod PNat PNat` -/

def toPair : ZInt -> Prod PNat PNat
  | ZInt.zero => Prod.mk PNat.zero PNat.zero
  | ZInt.pos p => Prod.mk (Pos.toNat p) PNat.zero
  | ZInt.neg p => Prod.mk PNat.zero (Pos.toNat p)

def pairEq (a b : Prod PNat PNat) : Prop :=
  Eq (PNat.add a.fst b.snd) (PNat.add b.fst a.snd)

theorem eq_of_pairEq : forall (a b : ZInt), pairEq (toPair a) (toPair b) -> Eq a b
  | ZInt.zero, ZInt.zero, _ => Eq.refl ZInt.zero
  | ZInt.zero, ZInt.pos q, h =>
    False.elim (Pos.toNat_ne_zero q (Eq.symm h))
  | ZInt.zero, ZInt.neg q, h =>
    False.elim (Pos.toNat_ne_zero q (Eq.trans (Eq.symm (nat_zero_add (Pos.toNat q))) h))
  | ZInt.pos p, ZInt.zero, h =>
    False.elim (Pos.toNat_ne_zero p h)
  | ZInt.neg p, ZInt.zero, h =>
    False.elim (Pos.toNat_ne_zero p (Eq.trans (Eq.symm (nat_zero_add (Pos.toNat p))) (Eq.symm h)))
  | ZInt.pos p, ZInt.pos q, h => congrArg ZInt.pos (Pos.toNat_inj p q h)
  | ZInt.neg p, ZInt.neg q, h =>
    congrArg ZInt.neg (Pos.toNat_inj p q (Eq.symm (Eq.trans (Eq.symm (nat_zero_add (Pos.toNat q))) (Eq.trans h (nat_zero_add (Pos.toNat p))))))
  | ZInt.pos p, ZInt.neg q, h =>
    have h0 : Eq (PNat.add (Pos.toNat p) (Pos.toNat q)) PNat.zero := h
    have hq0 : Eq (Pos.toNat q) PNat.zero :=
      match Pos.toNat q, h0 with
      | PNat.zero, _ => Eq.refl PNat.zero
      | PNat.succ _, h0 => False.elim (nat_zero_ne_succ (Eq.symm h0))
    False.elim (Pos.toNat_ne_zero q hq0)
  | ZInt.neg p, ZInt.pos q, h =>
    have h0 : Eq (PNat.add (Pos.toNat q) (Pos.toNat p)) PNat.zero := Eq.symm h
    have hp0 : Eq (Pos.toNat p) PNat.zero :=
      match Pos.toNat p, h0 with
      | PNat.zero, _ => Eq.refl PNat.zero
      | PNat.succ _, h0 => False.elim (nat_zero_ne_succ (Eq.symm h0))
    False.elim (Pos.toNat_ne_zero p hp0)

theorem double_pair : forall (z : ZInt) (p q : PNat),
    pairEq (toPair z) (Prod.mk p q) -> pairEq (toPair (double z)) (Prod.mk (PNat.add p p) (PNat.add q q))
  | ZInt.zero, p, q, h =>
    have hpq : Eq q p := Eq.trans (Eq.symm (nat_zero_add q)) h
    have h2 : Eq (PNat.add q q) (PNat.add p p) := congrArg2 PNat.add hpq hpq
    Eq.trans (nat_zero_add (PNat.add q q)) h2
  | ZInt.pos r, p, q, h =>
    have h2 : Eq (PNat.add (PNat.add (Pos.toNat r) q) (PNat.add (Pos.toNat r) q)) (PNat.add p p) :=
      congrArg2 PNat.add h h
    Eq.trans (nat_add_rearr4 (Pos.toNat r) (Pos.toNat r) q q) h2
  | ZInt.neg r, p, q, h =>
    have h1 : Eq q (PNat.add p (Pos.toNat r)) := Eq.trans (Eq.symm (nat_zero_add q)) h
    Eq.trans (nat_zero_add (PNat.add q q))
      (Eq.trans (congrArg2 PNat.add h1 h1) (nat_add_rearr4 p (Pos.toNat r) p (Pos.toNat r)))

theorem doublePred_pair : forall (z : ZInt) (p q : PNat),
    pairEq (toPair z) (Prod.mk p q) -> pairEq (toPair (doublePred z)) (Prod.mk (PNat.add p p) (PNat.succ (PNat.add q q)))
  | ZInt.zero, p, q, h =>
    have hpq : Eq q p := Eq.trans (Eq.symm (nat_zero_add q)) h
    have h2 : Eq (PNat.add q q) (PNat.add p p) := congrArg2 PNat.add hpq hpq
    Eq.trans (nat_zero_add (PNat.succ (PNat.add q q))) (congrArg PNat.succ h2)
  | ZInt.pos r, p, q, h =>
    have h1 : Eq (PNat.succ (PNat.add (Pos.toNat (Pos.predDouble r)) (PNat.add q q)))
                 (PNat.add (PNat.add (Pos.toNat r) (Pos.toNat r)) (PNat.add q q)) :=
      Eq.trans (Eq.symm (nat_succ_add (Pos.toNat (Pos.predDouble r)) (PNat.add q q)))
        (congrArg (fun t => PNat.add t (PNat.add q q)) (Pos.toNat_predDouble r))
    have h2 : Eq (PNat.add (PNat.add (Pos.toNat r) q) (PNat.add (Pos.toNat r) q)) (PNat.add p p) :=
      congrArg2 PNat.add h h
    Eq.trans h1 (Eq.trans (nat_add_rearr4 (Pos.toNat r) (Pos.toNat r) q q) h2)
  | ZInt.neg r, p, q, h =>
    have h1 : Eq q (PNat.add p (Pos.toNat r)) := Eq.trans (Eq.symm (nat_zero_add q)) h
    Eq.trans (nat_zero_add (PNat.succ (PNat.add q q)))
      (congrArg PNat.succ (Eq.trans (congrArg2 PNat.add h1 h1) (nat_add_rearr4 p (Pos.toNat r) p (Pos.toNat r))))

theorem doubleSucc_pair : forall (z : ZInt) (p q : PNat),
    pairEq (toPair z) (Prod.mk p q) -> pairEq (toPair (doubleSucc z)) (Prod.mk (PNat.succ (PNat.add p p)) (PNat.add q q))
  | ZInt.zero, p, q, h =>
    have hpq : Eq q p := Eq.trans (Eq.symm (nat_zero_add q)) h
    Eq.trans (nat_one_add (PNat.add q q))
      (congrArg PNat.succ (congrArg2 PNat.add hpq hpq))
  | ZInt.pos r, p, q, h =>
    Eq.trans (nat_succ_add (PNat.add (Pos.toNat r) (Pos.toNat r)) (PNat.add q q))
      (congrArg PNat.succ (Eq.trans (nat_add_rearr4 (Pos.toNat r) (Pos.toNat r) q q) (congrArg2 PNat.add h h)))
  | ZInt.neg r, p, q, h =>
    have h1 : Eq q (PNat.add p (Pos.toNat r)) := Eq.trans (Eq.symm (nat_zero_add q)) h
    Eq.trans (nat_zero_add (PNat.add q q))
      (Eq.trans (congrArg2 PNat.add h1 h1)
        (Eq.trans (nat_add_rearr4 p (Pos.toNat r) p (Pos.toNat r))
          (Eq.trans (congrArg (PNat.add (PNat.add p p)) (Eq.symm (Pos.toNat_predDouble r)))
            (Eq.symm (nat_succ_add (PNat.add p p) (Pos.toNat (Pos.predDouble r)))))))

theorem subPos_pair : forall (p q : Pos),
    pairEq (toPair (subPos p q)) (Prod.mk (Pos.toNat p) (Pos.toNat q))
  | Pos.xH, Pos.xH => Eq.refl _
  | Pos.xH, Pos.xO q =>
    Eq.trans (nat_zero_add (PNat.add (Pos.toNat q) (Pos.toNat q)))
      (Eq.trans (Eq.symm (Pos.toNat_predDouble q))
        (Eq.symm (nat_one_add (Pos.toNat (Pos.predDouble q)))))
  | Pos.xH, Pos.xI q =>
    Eq.trans (nat_zero_add (PNat.succ (PNat.add (Pos.toNat q) (Pos.toNat q))))
      (Eq.symm (nat_one_add (PNat.add (Pos.toNat q) (Pos.toNat q))))
  | Pos.xO p, Pos.xH => Pos.toNat_predDouble p
  | Pos.xI _, Pos.xH => Eq.refl _
  | Pos.xO p, Pos.xO q => double_pair (subPos p q) (Pos.toNat p) (Pos.toNat q) (subPos_pair p q)
  | Pos.xO p, Pos.xI q => doublePred_pair (subPos p q) (Pos.toNat p) (Pos.toNat q) (subPos_pair p q)
  | Pos.xI p, Pos.xO q => doubleSucc_pair (subPos p q) (Pos.toNat p) (Pos.toNat q) (subPos_pair p q)
  | Pos.xI p, Pos.xI q =>
    have hd := double_pair (subPos p q) (Pos.toNat p) (Pos.toNat q) (subPos_pair p q)
    Eq.trans (congrArg PNat.succ hd) (Eq.symm (nat_succ_add (PNat.add (Pos.toNat p) (Pos.toNat p)) (toPair (double (subPos p q))).snd))

theorem add_pair : forall (a b : ZInt),
    pairEq (toPair (add a b))
      (Prod.mk (PNat.add (toPair a).fst (toPair b).fst) (PNat.add (toPair a).snd (toPair b).snd))
  | ZInt.zero, b =>
    Eq.trans (congrArg (PNat.add (toPair b).fst) (nat_zero_add (toPair b).snd))
      (congrArg (fun t => PNat.add t (toPair b).snd) (Eq.symm (nat_zero_add (toPair b).fst)))
  | ZInt.pos p, ZInt.zero => Eq.refl (Pos.toNat p)
  | ZInt.neg p, ZInt.zero =>
    Eq.trans (nat_zero_add (Pos.toNat p)) (Eq.symm (nat_zero_add (Pos.toNat p)))
  | ZInt.pos p, ZInt.pos q => Pos.toNat_add p q
  | ZInt.neg p, ZInt.neg q =>
    Eq.trans (nat_zero_add (PNat.add (Pos.toNat p) (Pos.toNat q)))
      (Eq.trans (Eq.symm (Pos.toNat_add p q)) (Eq.symm (nat_zero_add (Pos.toNat (Pos.add p q)))))
  | ZInt.pos p, ZInt.neg q =>
    Eq.trans (congrArg (PNat.add (toPair (subPos p q)).fst) (nat_zero_add (Pos.toNat q)))
      (subPos_pair p q)
  | ZInt.neg p, ZInt.pos q =>
    Eq.trans (subPos_pair q p)
      (congrArg (fun t => PNat.add t (toPair (subPos q p)).snd) (Eq.symm (nat_zero_add (Pos.toNat q))))

theorem neg_pair : forall (a : ZInt),
    pairEq (toPair (negOp a)) (Prod.mk (toPair a).snd (toPair a).fst)
  | ZInt.zero => Eq.refl PNat.zero
  | ZInt.pos p => Eq.trans (nat_zero_add (Pos.toNat p)) (Eq.symm (nat_zero_add (Pos.toNat p)))
  | ZInt.neg p => Eq.refl (Pos.toNat p)

theorem mul_pair : forall (a b : ZInt),
    pairEq (toPair (mul a b))
      (Prod.mk (PNat.add (PNat.mul (toPair a).fst (toPair b).fst) (PNat.mul (toPair a).snd (toPair b).snd))
               (PNat.add (PNat.mul (toPair a).fst (toPair b).snd) (PNat.mul (toPair a).snd (toPair b).fst)))
  | ZInt.zero, b =>
    have h1 : Eq (PNat.add (PNat.mul PNat.zero (toPair b).snd) (PNat.mul PNat.zero (toPair b).fst)) PNat.zero :=
      congrArg2 PNat.add (nat_zero_mul (toPair b).snd) (nat_zero_mul (toPair b).fst)
    have h2 : Eq (PNat.add (PNat.mul PNat.zero (toPair b).fst) (PNat.mul PNat.zero (toPair b).snd)) PNat.zero :=
      congrArg2 PNat.add (nat_zero_mul (toPair b).fst) (nat_zero_mul (toPair b).snd)
    Eq.trans (nat_zero_add _) (Eq.trans h1 (Eq.symm h2))
  | ZInt.pos p, ZInt.zero => Eq.refl PNat.zero
  | ZInt.neg p, ZInt.zero => Eq.refl PNat.zero
  | ZInt.pos p, ZInt.pos q =>
    Eq.trans
      (congrArg (PNat.add (Pos.toNat (Pos.mul p q)))
        (Eq.trans (nat_zero_add (PNat.mul PNat.zero (Pos.toNat q))) (nat_zero_mul (Pos.toNat q))))
      (Pos.toNat_mul p q)
  | ZInt.neg p, ZInt.neg q =>
    Eq.trans
      (congrArg (PNat.add (Pos.toNat (Pos.mul p q))) (nat_zero_mul (Pos.toNat q)))
      (Eq.trans (Pos.toNat_mul p q) (Eq.symm (nat_zero_add (PNat.mul (Pos.toNat p) (Pos.toNat q)))))
  | ZInt.pos p, ZInt.neg q =>
    Eq.trans (nat_zero_add (PNat.mul (Pos.toNat p) (Pos.toNat q)))
      (Eq.trans (Eq.symm (Pos.toNat_mul p q))
        (Eq.trans (Eq.symm (nat_zero_add (Pos.toNat (Pos.mul p q))))
          (congrArg (fun t => PNat.add t (Pos.toNat (Pos.mul p q)))
            (Eq.symm (Eq.trans (nat_zero_add (PNat.mul PNat.zero (Pos.toNat q))) (nat_zero_mul (Pos.toNat q)))))))
  | ZInt.neg p, ZInt.pos q =>
    Eq.trans (nat_zero_add (PNat.add PNat.zero (PNat.mul (Pos.toNat p) (Pos.toNat q))))
      (Eq.trans (nat_zero_add (PNat.mul (Pos.toNat p) (Pos.toNat q)))
        (Eq.trans (Eq.symm (Pos.toNat_mul p q))
          (Eq.trans (Eq.symm (nat_zero_add (Pos.toNat (Pos.mul p q))))
            (congrArg (fun t => PNat.add t (Pos.toNat (Pos.mul p q))) (Eq.symm (nat_zero_mul (Pos.toNat q)))))))

theorem pairEq_symm {a b : Prod PNat PNat} (h : pairEq a b) : pairEq b a := Eq.symm h

theorem pairEq_trans {a b c : Prod PNat PNat} (h1 : pairEq a b) (h2 : pairEq b c) : pairEq a c :=
  nat_add_right_cancel (k := b.fst) (nat_add_right_cancel (k := b.snd) (
    have s1 : Eq (PNat.add (PNat.add (PNat.add a.fst c.snd) b.fst) b.snd)
                 (PNat.add (PNat.add a.fst b.snd) (PNat.add b.fst c.snd)) :=
      Eq.trans (nat_add_assoc (PNat.add a.fst c.snd) b.fst b.snd)
        (Eq.trans (nat_add_rearr4 a.fst c.snd b.fst b.snd)
          (Eq.trans (congrArg2 PNat.add (Eq.refl _) (nat_add_comm c.snd b.snd))
            (nat_add_rearr4 a.fst b.fst b.snd c.snd)))
    have s2 : Eq (PNat.add (PNat.add (PNat.add c.fst a.snd) b.fst) b.snd)
                 (PNat.add (PNat.add b.fst a.snd) (PNat.add c.fst b.snd)) :=
      Eq.trans (nat_add_assoc (PNat.add c.fst a.snd) b.fst b.snd)
        (Eq.trans (congrArg (PNat.add (PNat.add c.fst a.snd)) (nat_add_comm b.fst b.snd))
          (Eq.trans (nat_add_rearr4 c.fst a.snd b.snd b.fst)
            (Eq.trans (congrArg2 PNat.add (Eq.refl _) (nat_add_comm a.snd b.fst))
              (nat_add_comm (PNat.add c.fst b.snd) (PNat.add b.fst a.snd)))))
    Eq.trans s1 (Eq.trans (congrArg2 PNat.add h1 h2) (Eq.symm s2))))

theorem pairEq_add {a1 a2 b1 b2 : Prod PNat PNat} (ha : pairEq a1 a2) (hb : pairEq b1 b2) :
    pairEq (Prod.mk (PNat.add a1.fst b1.fst) (PNat.add a1.snd b1.snd))
           (Prod.mk (PNat.add a2.fst b2.fst) (PNat.add a2.snd b2.snd)) :=
  Eq.trans (nat_add_rearr4 a1.fst b1.fst a2.snd b2.snd)
    (Eq.trans (congrArg2 PNat.add ha hb)
      (Eq.symm (nat_add_rearr4 a2.fst b2.fst a1.snd b1.snd)))

end ZInt

namespace ZInt

/-! ### `ZInt` Ring Laws (via `toPair` + `pairEq`) -/

def one : ZInt := ZInt.pos Pos.xH
def negOne : ZInt := ZInt.neg Pos.xH

theorem pairEq_mk {x1 y1 x2 y2 : PNat} (hx : Eq x1 x2) (hy : Eq y1 y2) :
    pairEq (Prod.mk x1 y1) (Prod.mk x2 y2) :=
  congrArg2 PNat.add hx (Eq.symm hy)

theorem pairEq_swap {a b : Prod PNat PNat} (h : pairEq a b) :
    pairEq (Prod.mk a.snd a.fst) (Prod.mk b.snd b.fst) :=
  Eq.trans (nat_add_comm a.snd b.fst) (Eq.trans (Eq.symm h) (nat_add_comm a.fst b.snd))

theorem pairEq_mul {a1 a2 b1 b2 : Prod PNat PNat} (ha : pairEq a1 a2) (hb : pairEq b1 b2) :
    pairEq
      (Prod.mk (PNat.add (PNat.mul a1.fst b1.fst) (PNat.mul a1.snd b1.snd))
               (PNat.add (PNat.mul a1.fst b1.snd) (PNat.mul a1.snd b1.fst)))
      (Prod.mk (PNat.add (PNat.mul a2.fst b2.fst) (PNat.mul a2.snd b2.snd))
               (PNat.add (PNat.mul a2.fst b2.snd) (PNat.mul a2.snd b2.fst))) :=
  have step1 : pairEq
      (Prod.mk (PNat.add (PNat.mul a1.fst b1.fst) (PNat.mul a1.snd b1.snd))
               (PNat.add (PNat.mul a1.fst b1.snd) (PNat.mul a1.snd b1.fst)))
      (Prod.mk (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a2.snd b1.snd))
               (PNat.add (PNat.mul a2.fst b1.snd) (PNat.mul a2.snd b1.fst))) :=
    have e1 : Eq (PNat.add (PNat.add (PNat.mul a1.fst b1.fst) (PNat.mul a1.snd b1.snd))
                           (PNat.add (PNat.mul a2.fst b1.snd) (PNat.mul a2.snd b1.fst)))
                 (PNat.add (PNat.add (PNat.mul a1.fst b1.fst) (PNat.mul a2.snd b1.fst))
                           (PNat.add (PNat.mul a1.snd b1.snd) (PNat.mul a2.fst b1.snd))) :=
      Eq.trans (congrArg (PNat.add (PNat.add (PNat.mul a1.fst b1.fst) (PNat.mul a1.snd b1.snd)))
                 (nat_add_comm (PNat.mul a2.fst b1.snd) (PNat.mul a2.snd b1.fst)))
        (nat_add_rearr4 (PNat.mul a1.fst b1.fst) (PNat.mul a1.snd b1.snd)
                        (PNat.mul a2.snd b1.fst) (PNat.mul a2.fst b1.snd))
    have e2 : Eq (PNat.add (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a2.snd b1.snd))
                           (PNat.add (PNat.mul a1.fst b1.snd) (PNat.mul a1.snd b1.fst)))
                 (PNat.add (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a1.snd b1.fst))
                           (PNat.add (PNat.mul a2.snd b1.snd) (PNat.mul a1.fst b1.snd))) :=
      Eq.trans (congrArg (PNat.add (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a2.snd b1.snd)))
                 (nat_add_comm (PNat.mul a1.fst b1.snd) (PNat.mul a1.snd b1.fst)))
        (nat_add_rearr4 (PNat.mul a2.fst b1.fst) (PNat.mul a2.snd b1.snd)
                        (PNat.mul a1.snd b1.fst) (PNat.mul a1.fst b1.snd))
    have em : Eq (PNat.add (PNat.add (PNat.mul a1.fst b1.fst) (PNat.mul a2.snd b1.fst))
                           (PNat.add (PNat.mul a1.snd b1.snd) (PNat.mul a2.fst b1.snd)))
                 (PNat.add (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a1.snd b1.fst))
                           (PNat.add (PNat.mul a2.snd b1.snd) (PNat.mul a1.fst b1.snd))) :=
      congrArg2 PNat.add
        (Eq.trans (Eq.symm (nat_right_distrib a1.fst a2.snd b1.fst))
          (Eq.trans (congrArg (fun t => PNat.mul t b1.fst) ha) (nat_right_distrib a2.fst a1.snd b1.fst)))
        (Eq.trans (nat_add_comm (PNat.mul a1.snd b1.snd) (PNat.mul a2.fst b1.snd))
          (Eq.trans (Eq.symm (nat_right_distrib a2.fst a1.snd b1.snd))
            (Eq.trans (congrArg (fun t => PNat.mul t b1.snd) (Eq.symm ha))
              (Eq.trans (nat_right_distrib a1.fst a2.snd b1.snd)
                (nat_add_comm (PNat.mul a1.fst b1.snd) (PNat.mul a2.snd b1.snd))))))
    Eq.trans e1 (Eq.trans em (Eq.symm e2))
  have step2 : pairEq
      (Prod.mk (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a2.snd b1.snd))
               (PNat.add (PNat.mul a2.fst b1.snd) (PNat.mul a2.snd b1.fst)))
      (Prod.mk (PNat.add (PNat.mul a2.fst b2.fst) (PNat.mul a2.snd b2.snd))
               (PNat.add (PNat.mul a2.fst b2.snd) (PNat.mul a2.snd b2.fst))) :=
    have e1 : Eq (PNat.add (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a2.snd b1.snd))
                           (PNat.add (PNat.mul a2.fst b2.snd) (PNat.mul a2.snd b2.fst)))
                 (PNat.add (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a2.fst b2.snd))
                           (PNat.add (PNat.mul a2.snd b1.snd) (PNat.mul a2.snd b2.fst))) :=
      nat_add_rearr4 (PNat.mul a2.fst b1.fst) (PNat.mul a2.snd b1.snd)
                     (PNat.mul a2.fst b2.snd) (PNat.mul a2.snd b2.fst)
    have e2 : Eq (PNat.add (PNat.add (PNat.mul a2.fst b2.fst) (PNat.mul a2.snd b2.snd))
                           (PNat.add (PNat.mul a2.fst b1.snd) (PNat.mul a2.snd b1.fst)))
                 (PNat.add (PNat.add (PNat.mul a2.fst b2.fst) (PNat.mul a2.fst b1.snd))
                           (PNat.add (PNat.mul a2.snd b2.snd) (PNat.mul a2.snd b1.fst))) :=
      nat_add_rearr4 (PNat.mul a2.fst b2.fst) (PNat.mul a2.snd b2.snd)
                     (PNat.mul a2.fst b1.snd) (PNat.mul a2.snd b1.fst)
    have em : Eq (PNat.add (PNat.add (PNat.mul a2.fst b1.fst) (PNat.mul a2.fst b2.snd))
                           (PNat.add (PNat.mul a2.snd b1.snd) (PNat.mul a2.snd b2.fst)))
                 (PNat.add (PNat.add (PNat.mul a2.fst b2.fst) (PNat.mul a2.fst b1.snd))
                           (PNat.add (PNat.mul a2.snd b2.snd) (PNat.mul a2.snd b1.fst))) :=
      congrArg2 PNat.add
        (Eq.trans (Eq.symm (nat_left_distrib a2.fst b1.fst b2.snd))
          (Eq.trans (congrArg (PNat.mul a2.fst) hb) (nat_left_distrib a2.fst b2.fst b1.snd)))
        (Eq.trans (nat_add_comm (PNat.mul a2.snd b1.snd) (PNat.mul a2.snd b2.fst))
          (Eq.trans (Eq.symm (nat_left_distrib a2.snd b2.fst b1.snd))
            (Eq.trans (congrArg (PNat.mul a2.snd) (Eq.symm hb))
              (Eq.trans (nat_left_distrib a2.snd b1.fst b2.snd)
                (nat_add_comm (PNat.mul a2.snd b1.fst) (PNat.mul a2.snd b2.snd))))))
    Eq.trans e1 (Eq.trans em (Eq.symm e2))
  pairEq_trans step1 step2

theorem pairEq_refl (p : Prod PNat PNat) : pairEq p p := Eq.refl _

theorem zero_add (a : ZInt) : Eq (add ZInt.zero a) a := Eq.refl a

theorem add_zero : forall a : ZInt, Eq (add a ZInt.zero) a
  | ZInt.zero => Eq.refl ZInt.zero
  | ZInt.pos p => Eq.refl (ZInt.pos p)
  | ZInt.neg p => Eq.refl (ZInt.neg p)

theorem add_comm (a b : ZInt) : Eq (add a b) (add b a) :=
  eq_of_pairEq (add a b) (add b a)
    (pairEq_trans (add_pair a b)
      (pairEq_trans
        (pairEq_mk (nat_add_comm (toPair a).fst (toPair b).fst)
                   (nat_add_comm (toPair a).snd (toPair b).snd))
        (pairEq_symm (add_pair b a))))

theorem add_assoc (a b c : ZInt) : Eq (add (add a b) c) (add a (add b c)) :=
  eq_of_pairEq (add (add a b) c) (add a (add b c))
    (pairEq_trans (add_pair (add a b) c)
      (pairEq_trans (pairEq_add (add_pair a b) (pairEq_refl (toPair c)))
        (pairEq_trans
          (pairEq_mk (nat_add_assoc (toPair a).fst (toPair b).fst (toPair c).fst)
                     (nat_add_assoc (toPair a).snd (toPair b).snd (toPair c).snd))
          (pairEq_trans (pairEq_add (pairEq_refl (toPair a)) (pairEq_symm (add_pair b c)))
            (pairEq_symm (add_pair a (add b c)))))))

theorem neg_neg : forall a : ZInt, Eq (negOp (negOp a)) a
  | ZInt.zero => Eq.refl ZInt.zero
  | ZInt.pos p => Eq.refl (ZInt.pos p)
  | ZInt.neg p => Eq.refl (ZInt.neg p)

theorem neg_add (a b : ZInt) : Eq (negOp (add a b)) (add (negOp a) (negOp b)) :=
  eq_of_pairEq (negOp (add a b)) (add (negOp a) (negOp b))
    (pairEq_trans (neg_pair (add a b))
      (pairEq_trans
        (pairEq_swap (add_pair a b))
        (pairEq_trans
          (pairEq_add (pairEq_symm (neg_pair a)) (pairEq_symm (neg_pair b)))
          (pairEq_symm (add_pair (negOp a) (negOp b))))))

theorem sub_self (a : ZInt) : Eq (sub a a) ZInt.zero :=
  eq_of_pairEq (sub a a) ZInt.zero
    (pairEq_trans (add_pair a (negOp a))
      (pairEq_trans (pairEq_add (pairEq_refl (toPair a)) (neg_pair a))
        (Eq.trans (nat_add_comm (toPair a).fst (toPair a).snd)
          (Eq.symm (nat_zero_add (PNat.add (toPair a).snd (toPair a).fst))))))

theorem zero_mul (a : ZInt) : Eq (mul ZInt.zero a) ZInt.zero := Eq.refl ZInt.zero

theorem mul_zero : forall a : ZInt, Eq (mul a ZInt.zero) ZInt.zero
  | ZInt.zero => Eq.refl ZInt.zero
  | ZInt.pos _ => Eq.refl ZInt.zero
  | ZInt.neg _ => Eq.refl ZInt.zero

theorem one_mul : forall a : ZInt, Eq (mul one a) a
  | ZInt.zero => Eq.refl ZInt.zero
  | ZInt.pos p => Eq.refl (ZInt.pos p)
  | ZInt.neg p => Eq.refl (ZInt.neg p)

theorem mul_comm (a b : ZInt) : Eq (mul a b) (mul b a) :=
  eq_of_pairEq (mul a b) (mul b a)
    (pairEq_trans (mul_pair a b)
      (pairEq_trans
        (pairEq_mk
          (congrArg2 PNat.add (nat_mul_comm (toPair a).fst (toPair b).fst)
                              (nat_mul_comm (toPair a).snd (toPair b).snd))
          (Eq.trans
            (congrArg2 PNat.add (nat_mul_comm (toPair a).fst (toPair b).snd)
                                (nat_mul_comm (toPair a).snd (toPair b).fst))
            (nat_add_comm (PNat.mul (toPair b).snd (toPair a).fst)
                          (PNat.mul (toPair b).fst (toPair a).snd))))
        (pairEq_symm (mul_pair b a))))

theorem mul_one (a : ZInt) : Eq (mul a one) a :=
  Eq.trans (mul_comm a one) (one_mul a)

theorem neg_mul (a b : ZInt) : Eq (mul (negOp a) b) (negOp (mul a b)) :=
  eq_of_pairEq (mul (negOp a) b) (negOp (mul a b))
    (pairEq_trans (mul_pair (negOp a) b)
      (pairEq_trans (pairEq_mul (neg_pair a) (pairEq_refl (toPair b)))
        (pairEq_trans
          (pairEq_mk
            (nat_add_comm (PNat.mul (toPair a).snd (toPair b).fst) (PNat.mul (toPair a).fst (toPair b).snd))
            (nat_add_comm (PNat.mul (toPair a).snd (toPair b).snd) (PNat.mul (toPair a).fst (toPair b).fst)))
          (pairEq_trans (pairEq_swap (pairEq_symm (mul_pair a b))) (pairEq_symm (neg_pair (mul a b)))))))

theorem mul_neg (a b : ZInt) : Eq (mul a (negOp b)) (negOp (mul a b)) :=
  Eq.trans (mul_comm a (negOp b))
    (Eq.trans (neg_mul b a) (congrArg negOp (mul_comm b a)))

theorem neg_one_mul (a : ZInt) : Eq (mul negOne a) (negOp a) :=
  Eq.trans (neg_mul one a) (congrArg negOp (one_mul a))

theorem mul_add (a b c : ZInt) : Eq (mul a (add b c)) (add (mul a b) (mul a c)) :=
  eq_of_pairEq (mul a (add b c)) (add (mul a b) (mul a c)) (
    let a1 := (toPair a).fst; let a2 := (toPair a).snd
    let b1 := (toPair b).fst; let b2 := (toPair b).snd
    let c1 := (toPair c).fst; let c2 := (toPair c).snd
    have pn1 : Eq (PNat.add (PNat.mul a1 (PNat.add b1 c1)) (PNat.mul a2 (PNat.add b2 c2)))
                 (PNat.add (PNat.add (PNat.mul a1 b1) (PNat.mul a2 b2))
                           (PNat.add (PNat.mul a1 c1) (PNat.mul a2 c2))) :=
      Eq.trans (congrArg2 PNat.add (nat_left_distrib a1 b1 c1) (nat_left_distrib a2 b2 c2))
        (nat_add_rearr4 (PNat.mul a1 b1) (PNat.mul a1 c1) (PNat.mul a2 b2) (PNat.mul a2 c2))
    have pn2 : Eq (PNat.add (PNat.mul a1 (PNat.add b2 c2)) (PNat.mul a2 (PNat.add b1 c1)))
                 (PNat.add (PNat.add (PNat.mul a1 b2) (PNat.mul a2 b1))
                           (PNat.add (PNat.mul a1 c2) (PNat.mul a2 c1))) :=
      Eq.trans (congrArg2 PNat.add (nat_left_distrib a1 b2 c2) (nat_left_distrib a2 b1 c1))
        (nat_add_rearr4 (PNat.mul a1 b2) (PNat.mul a1 c2) (PNat.mul a2 b1) (PNat.mul a2 c1))
    pairEq_trans (mul_pair a (add b c))
      (pairEq_trans (pairEq_mul (pairEq_refl (toPair a)) (add_pair b c))
        (pairEq_trans (pairEq_mk pn1 pn2)
          (pairEq_trans (pairEq_add (pairEq_symm (mul_pair a b)) (pairEq_symm (mul_pair a c)))
            (pairEq_symm (add_pair (mul a b) (mul a c)))))))

theorem add_mul (a b c : ZInt) : Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  Eq.trans (mul_comm (add a b) c)
    (Eq.trans (mul_add c a b) (congrArg2 add (mul_comm c a) (mul_comm c b)))

theorem mul_sub (a b c : ZInt) : Eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  Eq.trans (mul_add a b (negOp c)) (congrArg (add (mul a b)) (mul_neg a c))

theorem sub_mul (a b c : ZInt) : Eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  Eq.trans (add_mul a (negOp b) c) (congrArg (add (mul a c)) (neg_mul b c))

theorem mul_assoc (a b c : ZInt) : Eq (mul (mul a b) c) (mul a (mul b c)) :=
  eq_of_pairEq (mul (mul a b) c) (mul a (mul b c)) (
    let a1 := (toPair a).fst; let a2 := (toPair a).snd
    let b1 := (toPair b).fst; let b2 := (toPair b).snd
    let c1 := (toPair c).fst; let c2 := (toPair c).snd
    have h1 : Eq (PNat.add (PNat.mul (PNat.add (PNat.mul a1 b1) (PNat.mul a2 b2)) c1)
                           (PNat.mul (PNat.add (PNat.mul a1 b2) (PNat.mul a2 b1)) c2))
                 (PNat.add (PNat.mul a1 (PNat.add (PNat.mul b1 c1) (PNat.mul b2 c2)))
                           (PNat.mul a2 (PNat.add (PNat.mul b1 c2) (PNat.mul b2 c1)))) :=
      Eq.trans (congrArg2 PNat.add (nat_right_distrib (PNat.mul a1 b1) (PNat.mul a2 b2) c1)
                                   (nat_right_distrib (PNat.mul a1 b2) (PNat.mul a2 b1) c2))
        (Eq.trans
          (congrArg2 PNat.add
            (congrArg2 PNat.add (nat_mul_assoc a1 b1 c1) (nat_mul_assoc a2 b2 c1))
            (congrArg2 PNat.add (nat_mul_assoc a1 b2 c2) (nat_mul_assoc a2 b1 c2)))
          (Eq.trans
            (nat_add_rearr4 (PNat.mul a1 (PNat.mul b1 c1)) (PNat.mul a2 (PNat.mul b2 c1))
                            (PNat.mul a1 (PNat.mul b2 c2)) (PNat.mul a2 (PNat.mul b1 c2)))
            (Eq.trans
              (congrArg (PNat.add (PNat.add (PNat.mul a1 (PNat.mul b1 c1)) (PNat.mul a1 (PNat.mul b2 c2))))
                (nat_add_comm (PNat.mul a2 (PNat.mul b2 c1)) (PNat.mul a2 (PNat.mul b1 c2))))
              (Eq.symm (congrArg2 PNat.add (nat_left_distrib a1 (PNat.mul b1 c1) (PNat.mul b2 c2))
                                           (nat_left_distrib a2 (PNat.mul b1 c2) (PNat.mul b2 c1)))))))
    have h2 : Eq (PNat.add (PNat.mul (PNat.add (PNat.mul a1 b1) (PNat.mul a2 b2)) c2)
                           (PNat.mul (PNat.add (PNat.mul a1 b2) (PNat.mul a2 b1)) c1))
                 (PNat.add (PNat.mul a1 (PNat.add (PNat.mul b1 c2) (PNat.mul b2 c1)))
                           (PNat.mul a2 (PNat.add (PNat.mul b1 c1) (PNat.mul b2 c2)))) :=
      Eq.trans (congrArg2 PNat.add (nat_right_distrib (PNat.mul a1 b1) (PNat.mul a2 b2) c2)
                                   (nat_right_distrib (PNat.mul a1 b2) (PNat.mul a2 b1) c1))
        (Eq.trans
          (congrArg2 PNat.add
            (congrArg2 PNat.add (nat_mul_assoc a1 b1 c2) (nat_mul_assoc a2 b2 c2))
            (congrArg2 PNat.add (nat_mul_assoc a1 b2 c1) (nat_mul_assoc a2 b1 c1)))
          (Eq.trans
            (nat_add_rearr4 (PNat.mul a1 (PNat.mul b1 c2)) (PNat.mul a2 (PNat.mul b2 c2))
                            (PNat.mul a1 (PNat.mul b2 c1)) (PNat.mul a2 (PNat.mul b1 c1)))
            (Eq.trans
              (congrArg (PNat.add (PNat.add (PNat.mul a1 (PNat.mul b1 c2)) (PNat.mul a1 (PNat.mul b2 c1))))
                (nat_add_comm (PNat.mul a2 (PNat.mul b2 c2)) (PNat.mul a2 (PNat.mul b1 c1))))
              (Eq.symm (congrArg2 PNat.add (nat_left_distrib a1 (PNat.mul b1 c2) (PNat.mul b2 c1))
                                           (nat_left_distrib a2 (PNat.mul b1 c1) (PNat.mul b2 c2)))))))
    pairEq_trans (mul_pair (mul a b) c)
      (pairEq_trans (pairEq_mul (mul_pair a b) (pairEq_refl (toPair c)))
        (pairEq_trans (pairEq_mk h1 h2)
          (pairEq_trans (pairEq_mul (pairEq_refl (toPair a)) (pairEq_symm (mul_pair b c)))
            (pairEq_symm (mul_pair a (mul b c)))))))

theorem mul_right_comm (a b c : ZInt) : Eq (mul (mul a b) c) (mul (mul a c) b) :=
  Eq.trans (mul_assoc a b c) (Eq.trans (congrArg (mul a) (mul_comm b c)) (Eq.symm (mul_assoc a c b)))

theorem mul_left_comm (a b c : ZInt) : Eq (mul a (mul b c)) (mul b (mul a c)) :=
  Eq.trans (Eq.symm (mul_assoc a b c)) (Eq.trans (congrArg (fun t => mul t c) (mul_comm a b)) (mul_assoc b a c))

theorem mul_mul_mul_comm (a b c d : ZInt) : Eq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) :=
  Eq.trans (mul_assoc a b (mul c d))
    (Eq.trans (congrArg (mul a) (mul_left_comm b c d)) (Eq.symm (mul_assoc a c (mul b d))))

/-! ### `ZInt` Order & Cancellation Laws (Direct Structural Matches) -/

theorem zero_ne_pos {p : Pos} (h : Eq ZInt.zero (ZInt.pos p)) : False :=
  @Eq.ndrec ZInt ZInt.zero (fun z => match z with | ZInt.zero => True | _ => False) True.intro (ZInt.pos p) h

theorem zero_ne_neg {p : Pos} (h : Eq ZInt.zero (ZInt.neg p)) : False :=
  @Eq.ndrec ZInt ZInt.zero (fun z => match z with | ZInt.zero => True | _ => False) True.intro (ZInt.neg p) h

theorem nonneg_neg_false {p : Pos} (h : NonNeg (ZInt.neg p)) : False :=
  @NonNeg.rec (fun z _ => match z with | ZInt.neg _ => False | _ => True) True.intro (fun _ => True.intro) (ZInt.neg p) h

theorem sub_eq_zero_of_eq {a b : ZInt} (h : Eq a b) : Eq (sub a b) ZInt.zero :=
  Eq.trans (congrArg (fun t => sub t b) h) (sub_self b)

theorem eq_of_sub_eq_zero {a b : ZInt} (h : Eq (sub a b) ZInt.zero) : Eq a b :=
  have h1 : Eq (add (sub a b) b) b := Eq.trans (congrArg (fun t => add t b) h) (zero_add b)
  have h2 : Eq (add (sub a b) b) a :=
    Eq.trans (add_assoc a (negOp b) b)
      (Eq.trans (congrArg (add a) (Eq.trans (add_comm (negOp b) b) (sub_self b))) (add_zero a))
  Eq.trans (Eq.symm h2) h1

theorem mul_eq_zero : forall {a b : ZInt}, Eq (mul a b) ZInt.zero -> Or (Eq a ZInt.zero) (Eq b ZInt.zero)
  | ZInt.zero, _, _ => Or.inl (Eq.refl ZInt.zero)
  | _, ZInt.zero, _ => Or.inr (Eq.refl ZInt.zero)
  | ZInt.pos _, ZInt.pos _, h => False.elim (zero_ne_pos (Eq.symm h))
  | ZInt.pos _, ZInt.neg _, h => False.elim (zero_ne_neg (Eq.symm h))
  | ZInt.neg _, ZInt.pos _, h => False.elim (zero_ne_neg (Eq.symm h))
  | ZInt.neg _, ZInt.neg _, h => False.elim (zero_ne_pos (Eq.symm h))

theorem eq_of_mul_eq_mul_right {a b c : ZInt} (hc : Ne c ZInt.zero) (h : Eq (mul a c) (mul b c)) : Eq a b :=
  have hsub : Eq (mul (sub a b) c) ZInt.zero :=
    Eq.trans (sub_mul a b c) (Eq.trans (congrArg (fun t => sub t (mul b c)) h) (sub_self (mul b c)))
  match mul_eq_zero hsub with
  | Or.inl hab => eq_of_sub_eq_zero hab
  | Or.inr hcz => False.elim (hc hcz)

theorem le_refl (a : ZInt) : le a a :=
  Eq.subst (motive := NonNeg) (Eq.symm (sub_self a)) NonNeg.zero

theorem nonneg_of_zero_le {a : ZInt} (h : le ZInt.zero a) : NonNeg a :=
  Eq.subst (motive := NonNeg) (add_zero a) h

theorem zero_le_of_nonneg {a : ZInt} (h : NonNeg a) : le ZInt.zero a :=
  Eq.subst (motive := NonNeg) (Eq.symm (add_zero a)) h

theorem add_nonneg {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b) : NonNeg (add a b) :=
  match ha, hb with
  | NonNeg.zero, NonNeg.zero => NonNeg.zero
  | NonNeg.zero, NonNeg.pos q => NonNeg.pos q
  | NonNeg.pos p, NonNeg.zero => NonNeg.pos p
  | NonNeg.pos p, NonNeg.pos q => NonNeg.pos (Pos.add p q)

theorem mul_nonneg {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b) : NonNeg (mul a b) :=
  match ha, hb with
  | NonNeg.zero, _ => NonNeg.zero
  | NonNeg.pos _, NonNeg.zero => NonNeg.zero
  | NonNeg.pos p, NonNeg.pos q => NonNeg.pos (Pos.mul p q)

theorem mul_pos {a b : ZInt} (ha : IsPos a) (hb : IsPos b) : IsPos (mul a b) :=
  match ha, hb with
  | IsPos.pos p, IsPos.pos q => IsPos.pos (Pos.mul p q)

theorem nonneg_of_isPos {a : ZInt} (h : IsPos a) : NonNeg a :=
  match h with
  | IsPos.pos p => NonNeg.pos p

theorem ne_zero_of_isPos {a : ZInt} (h : IsPos a) : Ne a ZInt.zero :=
  match h with
  | IsPos.pos _ => fun hz => zero_ne_pos (Eq.symm hz)

theorem mul_le_mul_of_nonneg_right {a b c : ZInt} (h : le a b) (hc : NonNeg c) : le (mul a c) (mul b c) :=
  Eq.subst (motive := NonNeg) (sub_mul b a c) (mul_nonneg h hc)

theorem nonneg_of_mul_nonneg_right {a b : ZInt} (hab : NonNeg (mul a b)) (ha : IsPos a) : NonNeg b :=
  match ha, b, hab with
  | IsPos.pos _, ZInt.zero, _ => NonNeg.zero
  | IsPos.pos _, ZInt.pos q, _ => NonNeg.pos q
  | IsPos.pos _, ZInt.neg _, hab => False.elim (nonneg_neg_false hab)

theorem sq_nonneg : forall a : ZInt, NonNeg (mul a a)
  | ZInt.zero => NonNeg.zero
  | ZInt.pos p => NonNeg.pos (Pos.mul p p)
  | ZInt.neg p => NonNeg.pos (Pos.mul p p)

theorem eq_zero_of_nonneg_add_eq_zero {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b)
    (hab : Eq (add a b) ZInt.zero) : And (Eq a ZInt.zero) (Eq b ZInt.zero) :=
  match ha, hb, hab with
  | NonNeg.zero, NonNeg.zero, _ => And.intro (Eq.refl ZInt.zero) (Eq.refl ZInt.zero)
  | NonNeg.zero, NonNeg.pos _, hab => False.elim (zero_ne_pos (Eq.symm hab))
  | NonNeg.pos _, NonNeg.zero, hab => False.elim (zero_ne_pos (Eq.symm hab))
  | NonNeg.pos _, NonNeg.pos _, hab => False.elim (zero_ne_pos (Eq.symm hab))

theorem sq_eq_zero_of_mul {a : ZInt} (h : Eq (mul a a) ZInt.zero) : Eq a ZInt.zero :=
  match mul_eq_zero h with
  | Or.inl ha => ha
  | Or.inr ha => ha

end ZInt

/-! ## 3. Exact Constructive Rationals (`QRat`) over `ZInt` & `Pos` -/

structure QRat where
  num : ZInt
  den : Pos

namespace QRat

def denZ (a : QRat) : ZInt := ZInt.pos a.den

theorem den_pos (a : QRat) : ZInt.IsPos (denZ a) := ZInt.IsPos.pos a.den
theorem den_nonneg (a : QRat) : ZInt.NonNeg (denZ a) := ZInt.NonNeg.pos a.den
theorem den_ne_zero (a : QRat) : Ne (denZ a) ZInt.zero := ZInt.ne_zero_of_isPos (den_pos a)

def ofZInt (n : ZInt) : QRat := QRat.mk n Pos.xH
def zero : QRat := ofZInt ZInt.zero
def one : QRat := ofZInt ZInt.one
def rat (n : ZInt) (d : Pos) : QRat := QRat.mk n d
def neg (a : QRat) : QRat := QRat.mk (ZInt.negOp a.num) a.den

def add (a b : QRat) : QRat :=
  QRat.mk (ZInt.add (ZInt.mul a.num (denZ b)) (ZInt.mul b.num (denZ a))) (Pos.mul a.den b.den)

def sub (a b : QRat) : QRat := add a (neg b)

def mul (a b : QRat) : QRat :=
  QRat.mk (ZInt.mul a.num b.num) (Pos.mul a.den b.den)

def divPos (a : QRat) (d : Pos) : QRat :=
  QRat.mk a.num (Pos.mul a.den d)

def scaleRat (n : ZInt) (d : Pos) (a : QRat) : QRat :=
  mul (rat n d) a

def pow (a : QRat) : PNat -> QRat
  | PNat.zero => one
  | PNat.succ k => mul a (pow a k)

def Eqv (a b : QRat) : Prop := Eq (ZInt.mul a.num (denZ b)) (ZInt.mul b.num (denZ a))
def Le (a b : QRat) : Prop := ZInt.le (ZInt.mul a.num (denZ b)) (ZInt.mul b.num (denZ a))

theorem eqv_refl (a : QRat) : Eqv a a := Eq.refl _
theorem eqv_symm {a b : QRat} (h : Eqv a b) : Eqv b a := Eq.symm h

theorem eqv_trans {a b c : QRat} (hab : Eqv a b) (hbc : Eqv b c) : Eqv a c :=
  ZInt.eq_of_mul_eq_mul_right (den_ne_zero b) (
    have h1 : Eq (ZInt.mul (ZInt.mul a.num (denZ c)) (denZ b))
                 (ZInt.mul (ZInt.mul a.num (denZ b)) (denZ c)) :=
      ZInt.mul_right_comm a.num (denZ c) (denZ b)
    have h2 : Eq (ZInt.mul (ZInt.mul a.num (denZ b)) (denZ c))
                 (ZInt.mul (ZInt.mul b.num (denZ a)) (denZ c)) :=
      congrArg (fun t => ZInt.mul t (denZ c)) hab
    have h3 : Eq (ZInt.mul (ZInt.mul b.num (denZ a)) (denZ c))
                 (ZInt.mul (ZInt.mul b.num (denZ c)) (denZ a)) :=
      ZInt.mul_right_comm b.num (denZ a) (denZ c)
    have h4 : Eq (ZInt.mul (ZInt.mul b.num (denZ c)) (denZ a))
                 (ZInt.mul (ZInt.mul c.num (denZ b)) (denZ a)) :=
      congrArg (fun t => ZInt.mul t (denZ a)) hbc
    have h5 : Eq (ZInt.mul (ZInt.mul c.num (denZ b)) (denZ a))
                 (ZInt.mul (ZInt.mul c.num (denZ a)) (denZ b)) :=
      ZInt.mul_right_comm c.num (denZ b) (denZ a)
    Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h4 h5))))

theorem num_zero_of_eqv_zero {a : QRat} (h : Eqv a zero) : Eq a.num ZInt.zero :=
  Eq.trans (Eq.symm (ZInt.mul_one a.num)) h

theorem eqv_zero_of_num_zero {a : QRat} (h : Eq a.num ZInt.zero) : Eqv a zero :=
  Eq.trans (ZInt.mul_one a.num) h

theorem neg_congr {a b : QRat} (h : Eqv a b) : Eqv (neg a) (neg b) :=
  Eq.trans (ZInt.neg_mul a.num (denZ b))
    (Eq.trans (congrArg ZInt.negOp h) (Eq.symm (ZInt.neg_mul b.num (denZ a))))

theorem add_congr {a1 a2 b1 b2 : QRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (add a1 b1) (add a2 b2) :=
  have t1 : Eq (ZInt.mul (ZInt.mul a1.num (denZ b1)) (ZInt.mul (denZ a2) (denZ b2)))
               (ZInt.mul (ZInt.mul a2.num (denZ b2)) (ZInt.mul (denZ a1) (denZ b1))) :=
    Eq.trans (ZInt.mul_mul_mul_comm a1.num (denZ b1) (denZ a2) (denZ b2))
      (Eq.trans (congrArg2 ZInt.mul ha (ZInt.mul_comm (denZ b1) (denZ b2)))
        (Eq.symm (ZInt.mul_mul_mul_comm a2.num (denZ b2) (denZ a1) (denZ b1))))
  have t2 : Eq (ZInt.mul (ZInt.mul b1.num (denZ a1)) (ZInt.mul (denZ a2) (denZ b2)))
               (ZInt.mul (ZInt.mul b2.num (denZ a2)) (ZInt.mul (denZ a1) (denZ b1))) :=
    Eq.trans (congrArg (ZInt.mul (ZInt.mul b1.num (denZ a1))) (ZInt.mul_comm (denZ a2) (denZ b2)))
      (Eq.trans (ZInt.mul_mul_mul_comm b1.num (denZ a1) (denZ b2) (denZ a2))
        (Eq.trans (congrArg2 ZInt.mul hb (ZInt.mul_comm (denZ a1) (denZ a2)))
          (Eq.trans (Eq.symm (ZInt.mul_mul_mul_comm b2.num (denZ a2) (denZ b1) (denZ a1)))
            (congrArg (ZInt.mul (ZInt.mul b2.num (denZ a2))) (ZInt.mul_comm (denZ b1) (denZ a1))))))
  Eq.trans (ZInt.add_mul (ZInt.mul a1.num (denZ b1)) (ZInt.mul b1.num (denZ a1)) (ZInt.mul (denZ a2) (denZ b2)))
    (Eq.trans (congrArg2 ZInt.add t1 t2)
      (Eq.symm (ZInt.add_mul (ZInt.mul a2.num (denZ b2)) (ZInt.mul b2.num (denZ a2)) (ZInt.mul (denZ a1) (denZ b1)))))

theorem sub_congr {a1 a2 b1 b2 : QRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

theorem mul_congr {a1 a2 b1 b2 : QRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (mul a1 b1) (mul a2 b2) :=
  Eq.trans (ZInt.mul_mul_mul_comm a1.num b1.num (denZ a2) (denZ b2))
    (Eq.trans (congrArg2 ZInt.mul ha hb)
      (Eq.symm (ZInt.mul_mul_mul_comm a2.num b2.num (denZ a1) (denZ b1))))

theorem divPos_congr {a b : QRat} (d : Pos) (h : Eqv a b) : Eqv (divPos a d) (divPos b d) :=
  Eq.trans (Eq.symm (ZInt.mul_assoc a.num (denZ b) (ZInt.pos d)))
    (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.pos d)) h)
      (ZInt.mul_assoc b.num (denZ a) (ZInt.pos d)))

theorem pow_congr {a b : QRat} (h : Eqv a b) : forall k : PNat, Eqv (pow a k) (pow b k)
  | PNat.zero => eqv_refl one
  | PNat.succ k => mul_congr h (pow_congr h k)

theorem le_congr {a1 a2 b1 b2 : QRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) (h : Le a1 b1) : Le a2 b2 :=
  have hpos : ZInt.IsPos (ZInt.mul (denZ a1) (denZ b1)) := ZInt.mul_pos (den_pos a1) (den_pos b1)
  have hmul : ZInt.le (ZInt.mul (ZInt.mul a1.num (denZ b1)) (ZInt.mul (denZ a2) (denZ b2)))
                      (ZInt.mul (ZInt.mul b1.num (denZ a1)) (ZInt.mul (denZ a2) (denZ b2))) :=
    ZInt.mul_le_mul_of_nonneg_right h (ZInt.mul_nonneg (den_nonneg a2) (den_nonneg b2))
  have hl : Eq (ZInt.mul (ZInt.mul a1.num (denZ b1)) (ZInt.mul (denZ a2) (denZ b2)))
               (ZInt.mul (ZInt.mul (denZ a1) (denZ b1)) (ZInt.mul a2.num (denZ b2))) :=
    Eq.trans (ZInt.mul_mul_mul_comm a1.num (denZ b1) (denZ a2) (denZ b2))
      (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (denZ b1) (denZ b2))) ha)
        (Eq.trans (ZInt.mul_mul_mul_comm a2.num (denZ a1) (denZ b1) (denZ b2))
          (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (denZ a1) (denZ b2))) (ZInt.mul_comm a2.num (denZ b1)))
            (Eq.trans (ZInt.mul_mul_mul_comm (denZ b1) a2.num (denZ a1) (denZ b2))
              (congrArg (fun t => ZInt.mul t (ZInt.mul a2.num (denZ b2))) (ZInt.mul_comm (denZ b1) (denZ a1)))))))
  have hr : Eq (ZInt.mul (ZInt.mul b1.num (denZ a1)) (ZInt.mul (denZ a2) (denZ b2)))
               (ZInt.mul (ZInt.mul (denZ a1) (denZ b1)) (ZInt.mul b2.num (denZ a2))) :=
    Eq.trans (congrArg (ZInt.mul (ZInt.mul b1.num (denZ a1))) (ZInt.mul_comm (denZ a2) (denZ b2)))
      (Eq.trans (ZInt.mul_mul_mul_comm b1.num (denZ a1) (denZ b2) (denZ a2))
        (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (denZ a1) (denZ a2))) hb)
          (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (denZ a1) (denZ a2))) (ZInt.mul_comm b2.num (denZ b1)))
            (Eq.trans (ZInt.mul_mul_mul_comm (denZ b1) b2.num (denZ a1) (denZ a2))
              (congrArg (fun t => ZInt.mul t (ZInt.mul b2.num (denZ a2))) (ZInt.mul_comm (denZ b1) (denZ a1)))))))
  have hsub_eq : Eq (ZInt.sub (ZInt.mul (ZInt.mul b1.num (denZ a1)) (ZInt.mul (denZ a2) (denZ b2)))
                              (ZInt.mul (ZInt.mul a1.num (denZ b1)) (ZInt.mul (denZ a2) (denZ b2))))
                    (ZInt.mul (ZInt.mul (denZ a1) (denZ b1))
                              (ZInt.sub (ZInt.mul b2.num (denZ a2)) (ZInt.mul a2.num (denZ b2)))) :=
    Eq.trans (congrArg2 ZInt.sub hr hl)
      (Eq.symm (ZInt.mul_sub (ZInt.mul (denZ a1) (denZ b1)) (ZInt.mul b2.num (denZ a2)) (ZInt.mul a2.num (denZ b2))))
  ZInt.nonneg_of_mul_nonneg_right (Eq.subst (motive := ZInt.NonNeg) hsub_eq hmul) hpos

theorem add_comm (a b : QRat) : Eqv (add a b) (add b a) :=
  congrArg2 ZInt.mul
    (ZInt.add_comm (ZInt.mul a.num (denZ b)) (ZInt.mul b.num (denZ a)))
    (ZInt.mul_comm (denZ b) (denZ a))

theorem add_assoc (a b c : QRat) : Eqv (add (add a b) c) (add a (add b c)) :=
  have hd : Eq (ZInt.mul (denZ a) (ZInt.mul (denZ b) (denZ c)))
               (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (denZ c)) :=
    Eq.symm (ZInt.mul_assoc (denZ a) (denZ b) (denZ c))
  have lhs_eq : Eq (ZInt.mul (ZInt.add (ZInt.mul (ZInt.add (ZInt.mul a.num (denZ b)) (ZInt.mul b.num (denZ a))) (denZ c))
                                       (ZInt.mul c.num (ZInt.mul (denZ a) (denZ b))))
                             (ZInt.mul (denZ a) (ZInt.mul (denZ b) (denZ c))))
                   (ZInt.mul (ZInt.add (ZInt.mul a.num (ZInt.mul (denZ b) (denZ c)))
                                       (ZInt.add (ZInt.mul (ZInt.mul b.num (denZ c)) (denZ a))
                                                 (ZInt.mul (ZInt.mul c.num (denZ b)) (denZ a))))
                             (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (denZ c))) :=
    congrArg2 ZInt.mul
      (Eq.trans
        (congrArg (fun t => ZInt.add t (ZInt.mul c.num (ZInt.mul (denZ a) (denZ b))))
          (ZInt.add_mul (ZInt.mul a.num (denZ b)) (ZInt.mul b.num (denZ a)) (denZ c)))
        (Eq.trans (ZInt.add_assoc (ZInt.mul (ZInt.mul a.num (denZ b)) (denZ c))
                                  (ZInt.mul (ZInt.mul b.num (denZ a)) (denZ c))
                                  (ZInt.mul c.num (ZInt.mul (denZ a) (denZ b))))
          (congrArg2 ZInt.add
            (ZInt.mul_assoc a.num (denZ b) (denZ c))
            (congrArg2 ZInt.add
              (ZInt.mul_right_comm b.num (denZ a) (denZ c))
              (Eq.trans (congrArg (ZInt.mul c.num) (ZInt.mul_comm (denZ a) (denZ b)))
                (Eq.symm (ZInt.mul_assoc c.num (denZ b) (denZ a))))))))
      hd
  Eq.trans lhs_eq
    (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (denZ c)))
      (congrArg (ZInt.add (ZInt.mul a.num (ZInt.mul (denZ b) (denZ c))))
        (Eq.symm (ZInt.add_mul (ZInt.mul b.num (denZ c)) (ZInt.mul c.num (denZ b)) (denZ a)))))

theorem zero_add (a : QRat) : Eqv (add zero a) a :=
  congrArg (fun t => ZInt.mul t (denZ a)) (ZInt.mul_one a.num)

theorem add_zero (a : QRat) : Eqv (add a zero) a :=
  eqv_trans (add_comm a zero) (zero_add a)

theorem mul_comm (a b : QRat) : Eqv (mul a b) (mul b a) :=
  congrArg2 ZInt.mul (ZInt.mul_comm a.num b.num) (ZInt.mul_comm (denZ b) (denZ a))

theorem mul_assoc (a b c : QRat) : Eqv (mul (mul a b) c) (mul a (mul b c)) :=
  congrArg2 ZInt.mul (ZInt.mul_assoc a.num b.num c.num) (Eq.symm (ZInt.mul_assoc (denZ a) (denZ b) (denZ c)))

theorem one_mul (a : QRat) : Eqv (mul one a) a :=
  congrArg (fun t => ZInt.mul t (denZ a)) (ZInt.one_mul a.num)

theorem mul_one (a : QRat) : Eqv (mul a one) a :=
  eqv_trans (mul_comm a one) (one_mul a)

theorem zero_mul (a : QRat) : Eqv (mul zero a) zero := Eq.refl ZInt.zero

theorem mul_zero (a : QRat) : Eqv (mul a zero) zero :=
  eqv_trans (mul_comm a zero) (zero_mul a)

theorem mul_add (a b c : QRat) : Eqv (mul a (add b c)) (add (mul a b) (mul a c)) :=
  have t1 : Eq (ZInt.mul (ZInt.mul a.num (ZInt.mul b.num (denZ c)))
                         (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
               (ZInt.mul (ZInt.mul (ZInt.mul a.num b.num) (ZInt.mul (denZ a) (denZ c)))
                         (ZInt.mul (denZ a) (ZInt.mul (denZ b) (denZ c)))) :=
    Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
               (Eq.symm (ZInt.mul_assoc a.num b.num (denZ c))))
      (Eq.trans (ZInt.mul_assoc (ZInt.mul a.num b.num) (denZ c)
                  (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
        (Eq.trans
          (congrArg (ZInt.mul (ZInt.mul a.num b.num))
            (Eq.trans (congrArg (ZInt.mul (denZ c)) (ZInt.mul_comm (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
              (Eq.trans (ZInt.mul_left_comm (denZ c) (ZInt.mul (denZ a) (denZ c)) (ZInt.mul (denZ a) (denZ b)))
                (congrArg (ZInt.mul (ZInt.mul (denZ a) (denZ c)))
                  (Eq.trans (ZInt.mul_comm (denZ c) (ZInt.mul (denZ a) (denZ b)))
                    (ZInt.mul_assoc (denZ a) (denZ b) (denZ c)))))))
          (Eq.symm (ZInt.mul_assoc (ZInt.mul a.num b.num) (ZInt.mul (denZ a) (denZ c))
                     (ZInt.mul (denZ a) (ZInt.mul (denZ b) (denZ c)))))))
  have t2 : Eq (ZInt.mul (ZInt.mul a.num (ZInt.mul c.num (denZ b)))
                         (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
               (ZInt.mul (ZInt.mul (ZInt.mul a.num c.num) (ZInt.mul (denZ a) (denZ b)))
                         (ZInt.mul (denZ a) (ZInt.mul (denZ b) (denZ c)))) :=
    Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
               (Eq.symm (ZInt.mul_assoc a.num c.num (denZ b))))
      (Eq.trans (ZInt.mul_assoc (ZInt.mul a.num c.num) (denZ b)
                  (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
        (Eq.trans
          (congrArg (ZInt.mul (ZInt.mul a.num c.num))
            (Eq.trans (ZInt.mul_left_comm (denZ b) (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c)))
              (congrArg (ZInt.mul (ZInt.mul (denZ a) (denZ b)))
                (ZInt.mul_left_comm (denZ b) (denZ a) (denZ c)))))
          (Eq.symm (ZInt.mul_assoc (ZInt.mul a.num c.num) (ZInt.mul (denZ a) (denZ b))
                     (ZInt.mul (denZ a) (ZInt.mul (denZ b) (denZ c)))))))
  Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
             (ZInt.mul_add a.num (ZInt.mul b.num (denZ c)) (ZInt.mul c.num (denZ b))))
    (Eq.trans (ZInt.add_mul (ZInt.mul a.num (ZInt.mul b.num (denZ c))) (ZInt.mul a.num (ZInt.mul c.num (denZ b)))
                (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul (denZ a) (denZ c))))
      (Eq.trans (congrArg2 ZInt.add t1 t2)
        (Eq.symm (ZInt.add_mul (ZInt.mul (ZInt.mul a.num b.num) (ZInt.mul (denZ a) (denZ c)))
                               (ZInt.mul (ZInt.mul a.num c.num) (ZInt.mul (denZ a) (denZ b)))
                               (ZInt.mul (denZ a) (ZInt.mul (denZ b) (denZ c)))))))

theorem add_mul (a b c : QRat) : Eqv (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eqv_trans (mul_comm (add a b) c)
    (eqv_trans (mul_add c a b) (add_congr (mul_comm c a) (mul_comm c b)))

theorem neg_add_distrib (a b : QRat) : Eqv (neg (add a b)) (add (neg a) (neg b)) :=
  congrArg (fun t => ZInt.mul t (ZInt.mul (denZ a) (denZ b)))
    (Eq.trans (ZInt.neg_add (ZInt.mul a.num (denZ b)) (ZInt.mul b.num (denZ a)))
      (congrArg2 ZInt.add (Eq.symm (ZInt.neg_mul a.num (denZ b))) (Eq.symm (ZInt.neg_mul b.num (denZ a)))))

theorem ofZInt_add (m n : ZInt) : Eqv (ofZInt (ZInt.add m n)) (add (ofZInt m) (ofZInt n)) :=
  Eq.trans (ZInt.mul_one (ZInt.add m n))
    (Eq.trans (congrArg2 ZInt.add (Eq.symm (ZInt.mul_one m)) (Eq.symm (ZInt.mul_one n)))
      (Eq.symm (ZInt.mul_one (ZInt.add (ZInt.mul m ZInt.one) (ZInt.mul n ZInt.one)))))

theorem ofZInt_mul (m n : ZInt) : Eqv (ofZInt (ZInt.mul m n)) (mul (ofZInt m) (ofZInt n)) :=
  Eq.refl _

theorem pow_add (x : QRat) : forall a b : PNat, Eqv (pow x (PNat.add a b)) (mul (pow x a) (pow x b))
  | PNat.zero, b =>
    Eq.subst (motive := fun k => Eqv (pow x k) (mul one (pow x b)))
      (Eq.symm (nat_zero_add b)) (eqv_symm (one_mul (pow x b)))
  | PNat.succ a, b =>
    Eq.subst (motive := fun k => Eqv (pow x k) (mul (mul x (pow x a)) (pow x b)))
      (Eq.symm (nat_succ_add a b))
      (eqv_trans (mul_congr (eqv_refl x) (pow_add x a b)) (eqv_symm (mul_assoc x (pow x a) (pow x b))))

theorem divPos_zero (d : Pos) : Eqv (divPos zero d) zero := Eq.refl ZInt.zero

theorem divPos_add_same (a b : QRat) (d : Pos) :
    Eqv (divPos (add a b) d) (add (divPos a d) (divPos b d)) :=
  let k := ZInt.pos d
  have t1 : Eq (ZInt.mul (ZInt.mul a.num (denZ b)) (ZInt.mul (ZInt.mul (denZ a) k) (ZInt.mul (denZ b) k)))
               (ZInt.mul (ZInt.mul a.num (ZInt.mul (denZ b) k)) (ZInt.mul (ZInt.mul (denZ a) (denZ b)) k)) :=
    Eq.trans (ZInt.mul_assoc a.num (denZ b) (ZInt.mul (ZInt.mul (denZ a) k) (ZInt.mul (denZ b) k)))
      (Eq.trans
        (congrArg (ZInt.mul a.num)
          (Eq.trans (ZInt.mul_left_comm (denZ b) (ZInt.mul (denZ a) k) (ZInt.mul (denZ b) k))
            (Eq.trans (ZInt.mul_comm (ZInt.mul (denZ a) k) (ZInt.mul (denZ b) (ZInt.mul (denZ b) k)))
              (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (denZ a) k)) (ZInt.mul_comm (denZ b) (ZInt.mul (denZ b) k)))
                (Eq.trans (ZInt.mul_assoc (ZInt.mul (denZ b) k) (denZ b) (ZInt.mul (denZ a) k))
                  (congrArg (ZInt.mul (ZInt.mul (denZ b) k))
                    (Eq.trans (ZInt.mul_left_comm (denZ b) (denZ a) k)
                      (Eq.symm (ZInt.mul_assoc (denZ a) (denZ b) k)))))))))
        (Eq.symm (ZInt.mul_assoc a.num (ZInt.mul (denZ b) k) (ZInt.mul (ZInt.mul (denZ a) (denZ b)) k))))
  have t2 : Eq (ZInt.mul (ZInt.mul b.num (denZ a)) (ZInt.mul (ZInt.mul (denZ a) k) (ZInt.mul (denZ b) k)))
               (ZInt.mul (ZInt.mul b.num (ZInt.mul (denZ a) k)) (ZInt.mul (ZInt.mul (denZ a) (denZ b)) k)) :=
    Eq.trans (ZInt.mul_assoc b.num (denZ a) (ZInt.mul (ZInt.mul (denZ a) k) (ZInt.mul (denZ b) k)))
      (Eq.trans
        (congrArg (ZInt.mul b.num)
          (Eq.trans (ZInt.mul_left_comm (denZ a) (ZInt.mul (denZ a) k) (ZInt.mul (denZ b) k))
            (congrArg (ZInt.mul (ZInt.mul (denZ a) k))
              (Eq.symm (ZInt.mul_assoc (denZ a) (denZ b) k)))))
        (Eq.symm (ZInt.mul_assoc b.num (ZInt.mul (denZ a) k) (ZInt.mul (ZInt.mul (denZ a) (denZ b)) k))))
  Eq.trans (ZInt.add_mul (ZInt.mul a.num (denZ b)) (ZInt.mul b.num (denZ a))
             (ZInt.mul (ZInt.mul (denZ a) k) (ZInt.mul (denZ b) k)))
    (Eq.trans (congrArg2 ZInt.add t1 t2)
      (Eq.symm (ZInt.add_mul (ZInt.mul a.num (ZInt.mul (denZ b) k)) (ZInt.mul b.num (ZInt.mul (denZ a) k))
                 (ZInt.mul (ZInt.mul (denZ a) (denZ b)) k))))

theorem divPos_add_gen (a b : QRat) (dp dq : Pos) :
    Eqv (divPos (add (mul (ofZInt (ZInt.pos dq)) a) (mul (ofZInt (ZInt.pos dp)) b)) (Pos.mul dp dq))
        (add (divPos a dp) (divPos b dq)) :=
  let p := ZInt.pos dp
  let q := ZInt.pos dq
  have t1 : Eq (ZInt.mul (ZInt.mul (ZInt.mul q a.num) (denZ b)) (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
               (ZInt.mul (ZInt.mul a.num (ZInt.mul (denZ b) q)) (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul p q))) :=
    Eq.trans
      (congrArg (fun t => ZInt.mul (ZInt.mul t (denZ b)) (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
        (ZInt.mul_comm q a.num))
      (Eq.trans
        (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
          (ZInt.mul_assoc a.num q (denZ b)))
        (Eq.trans (ZInt.mul_assoc a.num (ZInt.mul q (denZ b)) (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
          (Eq.trans
            (congrArg (ZInt.mul a.num)
              (congrArg2 ZInt.mul (ZInt.mul_comm q (denZ b)) (ZInt.mul_mul_mul_comm (denZ a) p (denZ b) q)))
            (Eq.symm (ZInt.mul_assoc a.num (ZInt.mul (denZ b) q) (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul p q)))))))
  have t2 : Eq (ZInt.mul (ZInt.mul (ZInt.mul p b.num) (denZ a)) (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
               (ZInt.mul (ZInt.mul b.num (ZInt.mul (denZ a) p)) (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul p q))) :=
    Eq.trans
      (congrArg (fun t => ZInt.mul (ZInt.mul t (denZ a)) (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
        (ZInt.mul_comm p b.num))
      (Eq.trans
        (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
          (ZInt.mul_assoc b.num p (denZ a)))
        (Eq.trans (ZInt.mul_assoc b.num (ZInt.mul p (denZ a)) (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
          (Eq.trans
            (congrArg (ZInt.mul b.num)
              (congrArg2 ZInt.mul (ZInt.mul_comm p (denZ a)) (ZInt.mul_mul_mul_comm (denZ a) p (denZ b) q)))
            (Eq.symm (ZInt.mul_assoc b.num (ZInt.mul (denZ a) p) (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul p q)))))))
  Eq.trans (ZInt.add_mul (ZInt.mul (ZInt.mul q a.num) (denZ b)) (ZInt.mul (ZInt.mul p b.num) (denZ a))
             (ZInt.mul (ZInt.mul (denZ a) p) (ZInt.mul (denZ b) q)))
    (Eq.trans (congrArg2 ZInt.add t1 t2)
      (Eq.symm (ZInt.add_mul (ZInt.mul a.num (ZInt.mul (denZ b) q)) (ZInt.mul b.num (ZInt.mul (denZ a) p))
                 (ZInt.mul (ZInt.mul (denZ a) (denZ b)) (ZInt.mul p q)))))

theorem divPos_mul (a b : QRat) (dp dq : Pos) :
    Eqv (divPos (mul a b) (Pos.mul dp dq)) (mul (divPos a dp) (divPos b dq)) :=
  congrArg (ZInt.mul (ZInt.mul a.num b.num))
    (ZInt.mul_mul_mul_comm (denZ a) (ZInt.pos dp) (denZ b) (ZInt.pos dq))

theorem divPos_divPos (a : QRat) (dp dq : Pos) :
    Eqv (divPos a (Pos.mul dp dq)) (divPos (divPos a dp) dq) :=
  congrArg (ZInt.mul a.num) (ZInt.mul_assoc (denZ a) (ZInt.pos dp) (ZInt.pos dq))

theorem eqv_of_sub_eqv_zero {a b : QRat} (h : Eqv (sub a b) zero) : Eqv a b :=
  have hz : Eq (ZInt.add (ZInt.mul a.num (denZ b)) (ZInt.mul (ZInt.negOp b.num) (denZ a))) ZInt.zero :=
    num_zero_of_eqv_zero h
  ZInt.eq_of_sub_eq_zero
    (Eq.trans (congrArg (ZInt.add (ZInt.mul a.num (denZ b))) (Eq.symm (ZInt.neg_mul b.num (denZ a)))) hz)

theorem sub_eqv_zero_of_eqv {a b : QRat} (h : Eqv a b) : Eqv (sub a b) zero :=
  eqv_zero_of_num_zero
    (Eq.trans (congrArg (ZInt.add (ZInt.mul a.num (denZ b))) (ZInt.neg_mul b.num (denZ a)))
      (ZInt.sub_eq_zero_of_eq h))

theorem num_nonneg_of_nonneg {a : QRat} (h : Le zero a) : ZInt.NonNeg a.num :=
  Eq.subst (motive := ZInt.NonNeg) (Eq.trans (ZInt.add_zero (ZInt.mul a.num ZInt.one)) (ZInt.mul_one a.num)) h

theorem nonneg_of_num_nonneg {a : QRat} (h : ZInt.NonNeg a.num) : Le zero a :=
  Eq.subst (motive := ZInt.NonNeg) (Eq.symm (Eq.trans (ZInt.add_zero (ZInt.mul a.num ZInt.one)) (ZInt.mul_one a.num))) h

theorem le_of_sub_nonneg {a b : QRat} (h : Le zero (sub a b)) : Le b a :=
  have h1 : ZInt.NonNeg (ZInt.add (ZInt.mul a.num (denZ b)) (ZInt.mul (ZInt.negOp b.num) (denZ a))) :=
    num_nonneg_of_nonneg h
  Eq.subst (motive := ZInt.NonNeg)
    (congrArg (ZInt.add (ZInt.mul a.num (denZ b))) (ZInt.neg_mul b.num (denZ a))) h1

theorem sub_nonneg_of_le {a b : QRat} (h : Le b a) : Le zero (sub a b) :=
  nonneg_of_num_nonneg
    (Eq.subst (motive := ZInt.NonNeg)
      (congrArg (ZInt.add (ZInt.mul a.num (denZ b))) (Eq.symm (ZInt.neg_mul b.num (denZ a)))) h)

theorem add_nonneg {a b : QRat} (ha : Le zero a) (hb : Le zero b) : Le zero (add a b) :=
  nonneg_of_num_nonneg
    (ZInt.add_nonneg (ZInt.mul_nonneg (num_nonneg_of_nonneg ha) (den_nonneg b))
                     (ZInt.mul_nonneg (num_nonneg_of_nonneg hb) (den_nonneg a)))

theorem mul_nonneg {a b : QRat} (ha : Le zero a) (hb : Le zero b) : Le zero (mul a b) :=
  nonneg_of_num_nonneg (ZInt.mul_nonneg (num_nonneg_of_nonneg ha) (num_nonneg_of_nonneg hb))

theorem sq_nonneg (a : QRat) : Le zero (mul a a) :=
  nonneg_of_num_nonneg (ZInt.sq_nonneg a.num)

theorem rat_nonneg {n : ZInt} (d : Pos) (hn : ZInt.NonNeg n) : Le zero (rat n d) :=
  nonneg_of_num_nonneg hn

theorem artin_cancel {d g : QRat} (hd : ZInt.IsPos d.num) (hdg : Le zero (mul d g)) : Le zero g :=
  nonneg_of_num_nonneg (ZInt.nonneg_of_mul_nonneg_right (num_nonneg_of_nonneg hdg) hd)

theorem add_nonneg_eq_zero {a b : QRat} (ha : Le zero a) (hb : Le zero b)
    (hab : Eqv (add a b) zero) : And (Eqv a zero) (Eqv b zero) :=
  have hz := num_zero_of_eqv_zero hab
  have hpair := ZInt.eq_zero_of_nonneg_add_eq_zero
    (ZInt.mul_nonneg (num_nonneg_of_nonneg ha) (den_nonneg b))
    (ZInt.mul_nonneg (num_nonneg_of_nonneg hb) (den_nonneg a)) hz
  And.intro
    (eqv_zero_of_num_zero
      (match ZInt.mul_eq_zero hpair.left with
       | Or.inl h => h
       | Or.inr h => False.elim (den_ne_zero b h)))
    (eqv_zero_of_num_zero
      (match ZInt.mul_eq_zero hpair.right with
       | Or.inl h => h
       | Or.inr h => False.elim (den_ne_zero a h)))

theorem pos_mul_sq_eq_zero {w s : QRat} (hw : ZInt.IsPos w.num)
    (h : Eqv (mul w (mul s s)) zero) : Eqv s zero :=
  eqv_zero_of_num_zero
    (match ZInt.mul_eq_zero (num_zero_of_eqv_zero h) with
     | Or.inl hw0 => False.elim (ZInt.ne_zero_of_isPos hw hw0)
     | Or.inr hs2 => ZInt.sq_eq_zero_of_mul hs2)

end QRat

/-! ### Russian-Doll Time-Staged Reflection (`s < t` Lob Barrier) -/

structure Staged (stage : PNat) (P : Prop) : Prop where
  proof : P

def Staged.prop {s : PNat} {P : Prop} (_ : Staged s P) : Prop := P

theorem Staged.reflect {s t : PNat} {P : Prop} (_h_lag : PNat.lt s t) (h : Staged s P) : Staged t P :=
  Staged.mk h.proof

end NCLean

open NCLean

/-! ## N1 types, stages, and proof terms -/

inductive Nat where
  | zero
  | succ (n : Nat)

class OfNat (A : Type u) (_ : Nat) where
  ofNat : A

@[default_instance 100] instance (n : Nat) : OfNat Nat n where
  ofNat := n

/-! Lean reduces offsets in dependent Nat types through these addition instances. -/
class Add (A : Type u) where
  add : A → A → A

class HAdd (A : Type u) (B : Type v) (C : Type w) where
  hAdd : A → B → C

instance instHAdd {A : Type u} [inst : Add A] : HAdd A A A where
  hAdd := inst.add

protected def Nat.add (n m : Nat) : Nat :=
  Nat.rec n (fun _ k => Nat.succ k) m

instance instAddNat : Add Nat where
  add := Nat.add

instance (n : Nat) : OfNat PNat n where
  ofNat := Nat.rec PNat.zero (fun _ k => PNat.succ k) n

namespace N1

/-- Exact signed rationals with a positive denominator. -/
abbrev QRat := NCLean.QRat

/-- A checked CAD proposition carried into a type universe. -/
inductive PropLift.{mu} (P : Prop) : Type mu where
  | mk (proof : P) : PropLift P

/-- The type with no constructors. -/
inductive Empty : Type 0 where

/-- The type with one inhabitant. -/
inductive Unit : Type 0 where
  | tt : Unit

/-- The two Boolean values of N1. -/
inductive Bool : Type 0 where
  | btrue : Bool
  | bfalse : Bool

/-- Natural numbers used for induction and stage indices. -/
abbrev Nat := _root_.Nat

/-- A choice between an inhabitant of A and one of B. -/
inductive Sum.{mu, mv} (A : Type mu) (B : Type mv) : Type (max mu mv) where
  | inl (a : A) : Sum A B
  | inr (b : B) : Sum A B

/-- A pair whose second component may depend on its first. -/
inductive Sig.{mu, mv} (A : Type mu) (B : A -> Type mv) : Type (max mu mv) where
  | mk (fst : A) (snd : B fst) : Sig A B

/-- A pair with an independent second component. -/
abbrev Pair (A : Type u) (B : Type v) := Sig A (fun _ => B)

/-- The identity type of N1. Its sole constructor is reflexivity. -/
inductive Eq.{mu} (A : Type mu) (a : A) : A -> Type mu where
  | refl : Eq A a a

/-- An explicit embedding into a larger type universe. -/
inductive ULift.{mu, mv} (A : Type mu) : Type (max mu mv) where
  | up (down : A) : ULift A

inductive NatLe : Nat -> Nat -> Type 0 where
  | refl (n : Nat) : NatLe n n
  | step (n m : Nat) (h : NatLe n m) : NatLe n (Nat.succ m)

def NatLt (s t : Nat) : Type 0 := NatLe (Nat.succ s) t

/-- A proof tagged with the stage where it became available. -/
inductive Staged.{mu} (stage : Nat) (P : Type mu) : Type mu where
  | mk (proof : P) : Staged stage P

def Staged.proof.{mu} {stage : Nat} {P : Type mu} (s : Staged stage P) : P :=
  Staged.rec (motive := fun _ => P) (fun p => p) s

def Staged.reflect.{mu} {s t : Nat} {P : Type mu} (_hlt : NatLt s t) (h : Staged s P) : Staged t P :=
  Staged.rec (motive := fun _ => Staged t P) (fun p => Staged.mk p) h

/-- A type inhabited by the witness of a specific proved declaration. -/
inductive PropWitness.{mu, mv} {P : Sort mu} (w : P) : Type mv where
  | witness : PropWitness w

/-- Attach a stage to a proof while inferring its full dependent type. -/
def atStage (s : Nat) {P : Type u} (p : P) : Staged s P := Staged.mk p

/-! ### Projections and structural induction -/

def fst.{mu, mv} {A : Type mu} {B : A -> Type mv} (p : Sig A B) : A :=
  Sig.rec (motive := fun _ => A) (fun a _ => a) p

def snd.{mu, mv} {A : Type mu} {B : A -> Type mv} (p : Sig A B) : B (fst p) :=
  Sig.rec (motive := fun q => B (fst q)) (fun _ b => b) p

def empty_elim.{mu} (C : Type mu) (e : Empty) : C :=
  Empty.rec (motive := fun _ => C) e

def unit_ind.{mu} (motive : Unit -> Type mu) (s : Unit) (bc : motive Unit.tt) : motive s :=
  Unit.rec (motive := motive) bc s

def bool_ind.{mu} (motive : Bool -> Type mu) (s : Bool) (tc : motive Bool.btrue) (fc : motive Bool.bfalse) : motive s :=
  Bool.rec (motive := motive) tc fc s

def nat_ind.{mu} (motive : Nat -> Type mu) (s : Nat) (zc : motive Nat.zero) (sc : (k : Nat) -> motive k -> motive (Nat.succ k)) : motive s :=
  Nat.rec (motive := motive) zc sc s

def sum_ind.{mu, mv, mw} {A : Type mu} {B : Type mv} (motive : Sum A B -> Type mw) (s : Sum A B)
    (lf : (a : A) -> motive (Sum.inl a)) (rf : (b : B) -> motive (Sum.inr b)) : motive s :=
  Sum.rec (motive := motive) lf rf s

def eq_ind.{mu, mv} (A : Type mu) (x : A) (motive : (y : A) -> Eq A x y -> Type mv)
    (base : motive x (@Eq.refl A x)) (y : A) (pf : Eq A x y) : motive y pf :=
  Eq.rec (motive := motive) base pf

end N1

end

/-! ## Hurwitz arithmetic and polynomial certificates -/

noncomputable section

namespace NCLean

/-! ## 4. Sparse Multivariate Binary-Integer Polynomials (`IntPoly`) & `QPoly` -/

abbrev Mono := List (Prod PNat PNat)

def monoLexCmp : Mono -> Mono -> Ordering
  | List.nil, List.nil => Ordering.eq
  | List.cons _ _, List.nil => Ordering.gt
  | List.nil, List.cons _ _ => Ordering.lt
  | List.cons (Prod.mk v1 e1) r1, List.cons (Prod.mk v2 e2) r2 =>
    match PNat.cmp v1 v2 with
    | Ordering.lt => Ordering.gt
    | Ordering.gt => Ordering.lt
    | Ordering.eq =>
      match PNat.cmp e1 e2 with
      | Ordering.lt => Ordering.lt
      | Ordering.gt => Ordering.gt
      | Ordering.eq => monoLexCmp r1 r2

theorem monoLexCmp_eq : forall (m1 m2 : Mono), Eq (monoLexCmp m1 m2) Ordering.eq -> Eq m1 m2
  | List.nil, List.nil, _ => Eq.refl List.nil
  | List.cons _ _, List.nil, h => False.elim (ord_gt_ne_eq h)
  | List.nil, List.cons _ _, h => False.elim (ord_lt_ne_eq h)
  | List.cons (Prod.mk v1 e1) r1, List.cons (Prod.mk v2 e2) r2, h =>
    have go : forall (cv : Ordering), Eq (PNat.cmp v1 v2) cv ->
        Eq (match cv with
            | Ordering.lt => Ordering.gt
            | Ordering.gt => Ordering.lt
            | Ordering.eq =>
              match PNat.cmp e1 e2 with
              | Ordering.lt => Ordering.lt
              | Ordering.gt => Ordering.gt
              | Ordering.eq => monoLexCmp r1 r2) Ordering.eq ->
        Eq (List.cons (Prod.mk v1 e1) r1) (List.cons (Prod.mk v2 e2) r2) :=
      fun cv hcv h0 =>
        match cv, hcv, h0 with
        | Ordering.lt, _, h0 => False.elim (ord_gt_ne_eq h0)
        | Ordering.gt, _, h0 => False.elim (ord_lt_ne_eq h0)
        | Ordering.eq, hcv, h0 =>
          have hv : Eq v1 v2 := nat_cmp_eq v1 v2 hcv
          have goE : forall (ce : Ordering), Eq (PNat.cmp e1 e2) ce ->
              Eq (match ce with
                  | Ordering.lt => Ordering.lt
                  | Ordering.gt => Ordering.gt
                  | Ordering.eq => monoLexCmp r1 r2) Ordering.eq ->
              Eq (List.cons (Prod.mk v1 e1) r1) (List.cons (Prod.mk v2 e2) r2) :=
            fun ce hce h1 =>
              match ce, hce, h1 with
              | Ordering.lt, _, h1 => False.elim (ord_lt_ne_eq h1)
              | Ordering.gt, _, h1 => False.elim (ord_gt_ne_eq h1)
              | Ordering.eq, hce, h1 =>
                have he : Eq e1 e2 := nat_cmp_eq e1 e2 hce
                have hr : Eq r1 r2 := monoLexCmp_eq r1 r2 h1
                congrArg2 List.cons (congrArg2 Prod.mk hv he) hr
          goE (PNat.cmp e1 e2) (Eq.refl _) h0
    go (PNat.cmp v1 v2) (Eq.refl _) h

def monoBeq : Mono -> Mono -> Bool
  | List.nil, List.nil => Bool.true
  | List.cons (Prod.mk v1 e1) r1, List.cons (Prod.mk v2 e2) r2 =>
    boolAnd (boolAnd (PNat.beq v1 v2) (PNat.beq e1 e2)) (monoBeq r1 r2)
  | _, _ => Bool.false

theorem monoBeq_eq : forall (m1 m2 : Mono), Eq (monoBeq m1 m2) Bool.true -> Eq m1 m2
  | List.nil, List.nil, _ => Eq.refl List.nil
  | List.nil, List.cons _ _, h => False.elim (bool_false_ne_true h)
  | List.cons _ _, List.nil, h => False.elim (bool_false_ne_true h)
  | List.cons (Prod.mk v1 e1) r1, List.cons (Prod.mk v2 e2) r2, h =>
    have hve := bool_and_left h
    congrArg2 List.cons
      (congrArg2 Prod.mk (nat_beq_eq v1 v2 (bool_and_left hve)) (nat_beq_eq e1 e2 (bool_and_right hve)))
      (monoBeq_eq r1 r2 (bool_and_right h))

def evalMono (vars : PNat -> QRat) : Mono -> QRat
  | List.nil => QRat.one
  | List.cons (Prod.mk v e) rest => QRat.mul (QRat.pow (vars v) e) (evalMono vars rest)

def monoMulStep (v1 e1 : PNat) (r1 : Mono) (recR1 : Mono -> Mono) : Mono -> Mono
  | List.nil => List.cons (Prod.mk v1 e1) r1
  | List.cons (Prod.mk v2 e2) r2 =>
    match PNat.cmp v1 v2 with
    | Ordering.lt => List.cons (Prod.mk v1 e1) (recR1 (List.cons (Prod.mk v2 e2) r2))
    | Ordering.gt => List.cons (Prod.mk v2 e2) (monoMulStep v1 e1 r1 recR1 r2)
    | Ordering.eq => List.cons (Prod.mk v1 (PNat.add e1 e2)) (recR1 r2)

def monoMul : Mono -> Mono -> Mono
  | List.nil, m2 => m2
  | List.cons (Prod.mk v1 e1) r1, m2 => monoMulStep v1 e1 r1 (monoMul r1) m2

theorem monoMul_sound (vars : PNat -> QRat) :
    forall (m1 m2 : Mono), QRat.Eqv (evalMono vars (monoMul m1 m2)) (QRat.mul (evalMono vars m1) (evalMono vars m2))
  | List.nil, m2 => QRat.eqv_symm (QRat.one_mul (evalMono vars m2))
  | List.cons (Prod.mk v1 e1) r1, m2 =>
    have inner : forall (m2 : Mono),
        QRat.Eqv (evalMono vars (monoMulStep v1 e1 r1 (monoMul r1) m2))
                 (QRat.mul (evalMono vars (List.cons (Prod.mk v1 e1) r1)) (evalMono vars m2)) :=
      fun m2 =>
        List.rec
          (QRat.eqv_symm (QRat.mul_one (evalMono vars (List.cons (Prod.mk v1 e1) r1))))
          (fun hd2 r2 ih2 =>
            match hd2 with
            | Prod.mk v2 e2 =>
              have go : forall (c : Ordering), Eq (PNat.cmp v1 v2) c ->
                  QRat.Eqv
                    (evalMono vars
                      (match c with
                       | Ordering.lt => List.cons (Prod.mk v1 e1) (monoMul r1 (List.cons (Prod.mk v2 e2) r2))
                       | Ordering.gt => List.cons (Prod.mk v2 e2) (monoMulStep v1 e1 r1 (monoMul r1) r2)
                       | Ordering.eq => List.cons (Prod.mk v1 (PNat.add e1 e2)) (monoMul r1 r2)))
                    (QRat.mul (evalMono vars (List.cons (Prod.mk v1 e1) r1))
                              (evalMono vars (List.cons (Prod.mk v2 e2) r2))) :=
                fun c hc =>
                  match c, hc with
                  | Ordering.lt, _ =>
                    have ih1 := monoMul_sound vars r1 (List.cons (Prod.mk v2 e2) r2)
                    QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl _) ih1) (QRat.eqv_symm (QRat.mul_assoc _ _ _))
                  | Ordering.gt, _ =>
                    have s1 := QRat.mul_congr (QRat.eqv_refl (QRat.pow (vars v2) e2)) ih2
                    have s2 : QRat.Eqv
                        (QRat.mul (QRat.pow (vars v2) e2)
                          (QRat.mul (evalMono vars (List.cons (Prod.mk v1 e1) r1)) (evalMono vars r2)))
                        (QRat.mul (evalMono vars (List.cons (Prod.mk v1 e1) r1))
                          (QRat.mul (QRat.pow (vars v2) e2) (evalMono vars r2))) :=
                      QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc _ _ _))
                        (QRat.eqv_trans (QRat.mul_congr (QRat.mul_comm _ _) (QRat.eqv_refl _))
                          (QRat.mul_assoc _ _ _))
                    QRat.eqv_trans s1 s2
                  | Ordering.eq, hc =>
                    have hv : Eq v1 v2 := nat_cmp_eq v1 v2 hc
                    have ih1 := monoMul_sound vars r1 r2
                    have sp := QRat.mul_congr (QRat.pow_add (vars v1) e1 e2) ih1
                    have rearr : QRat.Eqv
                        (QRat.mul (QRat.mul (QRat.pow (vars v1) e1) (QRat.pow (vars v1) e2))
                                  (QRat.mul (evalMono vars r1) (evalMono vars r2)))
                        (QRat.mul (QRat.mul (QRat.pow (vars v1) e1) (evalMono vars r1))
                                  (QRat.mul (QRat.pow (vars v1) e2) (evalMono vars r2))) :=
                      QRat.eqv_trans (QRat.mul_assoc (QRat.pow (vars v1) e1) (QRat.pow (vars v1) e2) _)
                        (QRat.eqv_symm
                          (QRat.eqv_trans (QRat.mul_assoc (QRat.pow (vars v1) e1) (evalMono vars r1) _)
                            (QRat.mul_congr (QRat.eqv_refl _)
                              (QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc _ _ _))
                                (QRat.eqv_trans (QRat.mul_congr (QRat.mul_comm _ _) (QRat.eqv_refl _))
                                  (QRat.mul_assoc _ _ _))))))
                    Eq.subst (motive := fun vx =>
                        QRat.Eqv (evalMono vars (List.cons (Prod.mk v1 (PNat.add e1 e2)) (monoMul r1 r2)))
                                 (QRat.mul (QRat.mul (QRat.pow (vars v1) e1) (evalMono vars r1))
                                           (QRat.mul (QRat.pow (vars vx) e2) (evalMono vars r2))))
                      hv (QRat.eqv_trans sp rearr)
              go (PNat.cmp v1 v2) (Eq.refl _))
          m2
    inner m2

abbrev IntPoly := List (Prod Mono ZInt)

def intPolyBeq : IntPoly -> IntPoly -> Bool
  | List.nil, List.nil => Bool.true
  | List.cons (Prod.mk m1 c1) r1, List.cons (Prod.mk m2 c2) r2 =>
    boolAnd (boolAnd (monoBeq m1 m2) (ZInt.beq c1 c2)) (intPolyBeq r1 r2)
  | _, _ => Bool.false

theorem intPolyBeq_eq : forall (pn1 pn2 : IntPoly), Eq (intPolyBeq pn1 pn2) Bool.true -> Eq pn1 pn2
  | List.nil, List.nil, _ => Eq.refl List.nil
  | List.nil, List.cons _ _, h => False.elim (bool_false_ne_true h)
  | List.cons _ _, List.nil, h => False.elim (bool_false_ne_true h)
  | List.cons (Prod.mk m1 c1) r1, List.cons (Prod.mk m2 c2) r2, h =>
    have hmc := bool_and_left h
    congrArg2 List.cons
      (congrArg2 Prod.mk (monoBeq_eq m1 m2 (bool_and_left hmc)) (ZInt.beq_eq c1 c2 (bool_and_right hmc)))
      (intPolyBeq_eq r1 r2 (bool_and_right h))

def evalTerm (vars : PNat -> QRat) (mc : Prod Mono ZInt) : QRat :=
  QRat.mul (QRat.ofZInt mc.snd) (evalMono vars mc.fst)

def evalIntPoly (vars : PNat -> QRat) : IntPoly -> QRat
  | List.nil => QRat.zero
  | List.cons t rest => QRat.add (evalTerm vars t) (evalIntPoly vars rest)

def ipAddStep (m1 : Mono) (c1 : ZInt) (r1 : IntPoly) (recR1 : IntPoly -> IntPoly) : IntPoly -> IntPoly
  | List.nil => List.cons (Prod.mk m1 c1) r1
  | List.cons (Prod.mk m2 c2) r2 =>
    match monoLexCmp m1 m2 with
    | Ordering.eq =>
      match ZInt.add c1 c2 with
      | ZInt.zero => recR1 r2
      | s => List.cons (Prod.mk m1 s) (recR1 r2)
    | Ordering.lt => List.cons (Prod.mk m2 c2) (ipAddStep m1 c1 r1 recR1 r2)
    | Ordering.gt => List.cons (Prod.mk m1 c1) (recR1 (List.cons (Prod.mk m2 c2) r2))

def ipAdd : IntPoly -> IntPoly -> IntPoly
  | List.nil, pn2 => pn2
  | List.cons (Prod.mk m1 c1) r1, pn2 => ipAddStep m1 c1 r1 (ipAdd r1) pn2

theorem ipAdd_sound (vars : PNat -> QRat) :
    forall (pn1 pn2 : IntPoly), QRat.Eqv (evalIntPoly vars (ipAdd pn1 pn2)) (QRat.add (evalIntPoly vars pn1) (evalIntPoly vars pn2))
  | List.nil, pn2 => QRat.eqv_symm (QRat.zero_add (evalIntPoly vars pn2))
  | List.cons (Prod.mk m1 c1) r1, pn2 =>
    List.rec
      (QRat.eqv_symm (QRat.add_zero (evalIntPoly vars (List.cons (Prod.mk m1 c1) r1))))
      (fun hd2 r2 ih2 =>
        match hd2 with
        | Prod.mk m2 c2 =>
          have go : forall (c : Ordering), Eq (monoLexCmp m1 m2) c ->
              QRat.Eqv
                (evalIntPoly vars
                  (match c with
                   | Ordering.eq =>
                     match ZInt.add c1 c2 with
                     | ZInt.zero => ipAdd r1 r2
                     | s => List.cons (Prod.mk m1 s) (ipAdd r1 r2)
                   | Ordering.lt => List.cons (Prod.mk m2 c2) (ipAddStep m1 c1 r1 (ipAdd r1) r2)
                   | Ordering.gt => List.cons (Prod.mk m1 c1) (ipAdd r1 (List.cons (Prod.mk m2 c2) r2))))
                (QRat.add (evalIntPoly vars (List.cons (Prod.mk m1 c1) r1))
                          (evalIntPoly vars (List.cons (Prod.mk m2 c2) r2))) :=
            fun c hc =>
              match c, hc with
              | Ordering.eq, hc =>
                have hm : Eq m1 m2 := monoLexCmp_eq m1 m2 hc
                have ih1 := ipAdd_sound vars r1 r2
                have hcomb : QRat.Eqv (QRat.mul (QRat.ofZInt (ZInt.add c1 c2)) (evalMono vars m1))
                                      (QRat.add (evalTerm vars (Prod.mk m1 c1)) (evalTerm vars (Prod.mk m1 c2))) :=
                  QRat.eqv_trans (QRat.mul_congr (QRat.ofZInt_add c1 c2) (QRat.eqv_refl _))
                    (QRat.add_mul _ _ _)
                have hrearr : QRat.Eqv
                    (QRat.add (QRat.add (evalTerm vars (Prod.mk m1 c1)) (evalTerm vars (Prod.mk m1 c2)))
                              (QRat.add (evalIntPoly vars r1) (evalIntPoly vars r2)))
                    (QRat.add (QRat.add (evalTerm vars (Prod.mk m1 c1)) (evalIntPoly vars r1))
                              (QRat.add (evalTerm vars (Prod.mk m1 c2)) (evalIntPoly vars r2))) :=
                  QRat.eqv_trans (QRat.add_assoc _ _ _)
                    (QRat.eqv_symm
                      (QRat.eqv_trans (QRat.add_assoc _ _ _)
                        (QRat.add_congr (QRat.eqv_refl _)
                          (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc _ _ _))
                            (QRat.eqv_trans (QRat.add_congr (QRat.add_comm _ _) (QRat.eqv_refl _))
                              (QRat.add_assoc _ _ _))))))
                have goS : forall (s : ZInt), Eq (ZInt.add c1 c2) s ->
                    QRat.Eqv
                      (evalIntPoly vars (match s with | ZInt.zero => ipAdd r1 r2 | s => List.cons (Prod.mk m1 s) (ipAdd r1 r2)))
                      (QRat.add (QRat.add (evalTerm vars (Prod.mk m1 c1)) (evalIntPoly vars r1))
                                (QRat.add (evalTerm vars (Prod.mk m1 c2)) (evalIntPoly vars r2))) :=
                  fun s hs =>
                    match s, hs with
                    | ZInt.zero, hs =>
                      have hz : QRat.Eqv (QRat.mul (QRat.ofZInt (ZInt.add c1 c2)) (evalMono vars m1)) QRat.zero :=
                        Eq.subst (motive := fun z => QRat.Eqv (QRat.mul (QRat.ofZInt z) (evalMono vars m1)) QRat.zero)
                          (Eq.symm hs) (QRat.zero_mul (evalMono vars m1))
                      have hsum0 := QRat.eqv_trans (QRat.eqv_symm hcomb) hz
                      QRat.eqv_trans ih1
                        (QRat.eqv_trans (QRat.eqv_symm (QRat.zero_add _))
                          (QRat.eqv_trans (QRat.add_congr (QRat.eqv_symm hsum0) (QRat.eqv_refl _)) hrearr))
                    | ZInt.pos p, hs =>
                      have hcomb' := Eq.subst
                        (motive := fun z => QRat.Eqv (QRat.mul (QRat.ofZInt z) (evalMono vars m1))
                                                     (QRat.add (evalTerm vars (Prod.mk m1 c1)) (evalTerm vars (Prod.mk m1 c2))))
                        hs hcomb
                      QRat.eqv_trans (QRat.add_congr hcomb' ih1) hrearr
                    | ZInt.neg p, hs =>
                      have hcomb' := Eq.subst
                        (motive := fun z => QRat.Eqv (QRat.mul (QRat.ofZInt z) (evalMono vars m1))
                                                     (QRat.add (evalTerm vars (Prod.mk m1 c1)) (evalTerm vars (Prod.mk m1 c2))))
                        hs hcomb
                      QRat.eqv_trans (QRat.add_congr hcomb' ih1) hrearr
                Eq.subst (motive := fun mx =>
                    QRat.Eqv
                      (evalIntPoly vars (match ZInt.add c1 c2 with | ZInt.zero => ipAdd r1 r2 | s => List.cons (Prod.mk m1 s) (ipAdd r1 r2)))
                      (QRat.add (QRat.add (evalTerm vars (Prod.mk m1 c1)) (evalIntPoly vars r1))
                                (QRat.add (evalTerm vars (Prod.mk mx c2)) (evalIntPoly vars r2))))
                  hm (goS (ZInt.add c1 c2) (Eq.refl _))
              | Ordering.lt, _ =>
                QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) ih2)
                  (QRat.eqv_trans (QRat.eqv_symm (QRat.add_assoc _ _ _))
                    (QRat.eqv_trans (QRat.add_congr (QRat.add_comm _ _) (QRat.eqv_refl _))
                      (QRat.add_assoc _ _ _)))
              | Ordering.gt, _ =>
                have ih1 := ipAdd_sound vars r1 (List.cons (Prod.mk m2 c2) r2)
                QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) ih1)
                  (QRat.eqv_symm (QRat.add_assoc _ _ _))
          go (monoLexCmp m1 m2) (Eq.refl _))
      pn2

def ipNeg : IntPoly -> IntPoly
  | List.nil => List.nil
  | List.cons (Prod.mk m c) rest => List.cons (Prod.mk m (ZInt.negOp c)) (ipNeg rest)

theorem ipNeg_sound (vars : PNat -> QRat) :
    forall (p : IntPoly), QRat.Eqv (evalIntPoly vars (ipNeg p)) (QRat.neg (evalIntPoly vars p))
  | List.nil => QRat.eqv_refl QRat.zero
  | List.cons (Prod.mk m c) rest =>
    have ht : QRat.Eqv (evalTerm vars (Prod.mk m (ZInt.negOp c))) (QRat.neg (evalTerm vars (Prod.mk m c))) :=
      congrArg (fun t => ZInt.mul t (QRat.denZ (evalMono vars m))) (ZInt.neg_mul c (evalMono vars m).num)
    QRat.eqv_trans (QRat.add_congr ht (ipNeg_sound vars rest)) (QRat.eqv_symm (QRat.neg_add_distrib _ _))

def ipScaleAux (k : ZInt) : IntPoly -> IntPoly
  | List.nil => List.nil
  | List.cons (Prod.mk m c) rest => List.cons (Prod.mk m (ZInt.mul k c)) (ipScaleAux k rest)

theorem ipScaleAux_sound (vars : PNat -> QRat) (k : ZInt) :
    forall (p : IntPoly), QRat.Eqv (evalIntPoly vars (ipScaleAux k p)) (QRat.mul (QRat.ofZInt k) (evalIntPoly vars p))
  | List.nil => QRat.eqv_symm (QRat.mul_zero _)
  | List.cons (Prod.mk m c) rest =>
    have ht : QRat.Eqv (evalTerm vars (Prod.mk m (ZInt.mul k c))) (QRat.mul (QRat.ofZInt k) (evalTerm vars (Prod.mk m c))) :=
      QRat.eqv_trans (QRat.mul_congr (QRat.ofZInt_mul k c) (QRat.eqv_refl _)) (QRat.mul_assoc _ _ _)
    QRat.eqv_trans (QRat.add_congr ht (ipScaleAux_sound vars k rest)) (QRat.eqv_symm (QRat.mul_add _ _ _))

def ipScale : ZInt -> IntPoly -> IntPoly
  | ZInt.zero, _ => List.nil
  | k, p => ipScaleAux k p

theorem ipScale_sound (vars : PNat -> QRat) :
    forall (k : ZInt) (p : IntPoly), QRat.Eqv (evalIntPoly vars (ipScale k p)) (QRat.mul (QRat.ofZInt k) (evalIntPoly vars p))
  | ZInt.zero, p => QRat.eqv_symm (QRat.zero_mul (evalIntPoly vars p))
  | ZInt.pos kp, p => ipScaleAux_sound vars (ZInt.pos kp) p
  | ZInt.neg kp, p => ipScaleAux_sound vars (ZInt.neg kp) p

def evalPolyList (vars : PNat -> QRat) : List IntPoly -> QRat
  | List.nil => QRat.zero
  | List.cons p rest => QRat.add (evalIntPoly vars p) (evalPolyList vars rest)

def ipMergePairs : List IntPoly -> List IntPoly
  | List.nil => List.nil
  | List.cons p List.nil => List.cons p List.nil
  | List.cons pn1 (List.cons pn2 rest) => List.cons (ipAdd pn1 pn2) (ipMergePairs rest)

theorem ipMergePairs_sound (vars : PNat -> QRat) :
    forall (ps : List IntPoly), QRat.Eqv (evalPolyList vars (ipMergePairs ps)) (evalPolyList vars ps)
  | List.nil => QRat.eqv_refl QRat.zero
  | List.cons _ List.nil => QRat.eqv_refl _
  | List.cons pn1 (List.cons pn2 rest) =>
    QRat.eqv_trans (QRat.add_congr (ipAdd_sound vars pn1 pn2) (ipMergePairs_sound vars rest))
      (QRat.add_assoc _ _ _)

def ipSumList : List IntPoly -> IntPoly
  | List.nil => List.nil
  | List.cons p rest => ipAdd p (ipSumList rest)

theorem ipSumList_sound (vars : PNat -> QRat) :
    forall (ps : List IntPoly), QRat.Eqv (evalIntPoly vars (ipSumList ps)) (evalPolyList vars ps)
  | List.nil => QRat.eqv_refl QRat.zero
  | List.cons p rest =>
    QRat.eqv_trans (ipAdd_sound vars p (ipSumList rest))
      (QRat.add_congr (QRat.eqv_refl _) (ipSumList_sound vars rest))

def ipMergeAll : PNat -> List IntPoly -> IntPoly
  | PNat.zero, ps => ipSumList ps
  | PNat.succ _, List.nil => List.nil
  | PNat.succ _, List.cons p List.nil => p
  | PNat.succ fuel, List.cons pn1 (List.cons pn2 rest) => ipMergeAll fuel (List.cons (ipAdd pn1 pn2) (ipMergePairs rest))

theorem ipMergeAll_sound (vars : PNat -> QRat) :
    forall (fuel : PNat) (ps : List IntPoly), QRat.Eqv (evalIntPoly vars (ipMergeAll fuel ps)) (evalPolyList vars ps)
  | PNat.zero, ps => ipSumList_sound vars ps
  | PNat.succ _, List.nil => QRat.eqv_refl QRat.zero
  | PNat.succ _, List.cons _ List.nil => QRat.eqv_symm (QRat.add_zero _)
  | PNat.succ fuel, List.cons pn1 (List.cons pn2 rest) =>
    QRat.eqv_trans (ipMergeAll_sound vars fuel (List.cons (ipAdd pn1 pn2) (ipMergePairs rest)))
      (ipMergePairs_sound vars (List.cons pn1 (List.cons pn2 rest)))

def ipMulTermAux (m : Mono) (c : ZInt) : IntPoly -> IntPoly
  | List.nil => List.nil
  | List.cons (Prod.mk m2 c2) rest => List.cons (Prod.mk (monoMul m m2) (ZInt.mul c c2)) (ipMulTermAux m c rest)

theorem ipMulTermAux_sound (vars : PNat -> QRat) (m : Mono) (c : ZInt) :
    forall (b : IntPoly), QRat.Eqv (evalIntPoly vars (ipMulTermAux m c b)) (QRat.mul (evalTerm vars (Prod.mk m c)) (evalIntPoly vars b))
  | List.nil => QRat.eqv_symm (QRat.mul_zero _)
  | List.cons (Prod.mk m2 c2) rest =>
    have ih := ipMulTermAux_sound vars m c rest
    have sc := QRat.mul_congr (QRat.ofZInt_mul c c2) (monoMul_sound vars m m2)
    have ht : QRat.Eqv (evalTerm vars (Prod.mk (monoMul m m2) (ZInt.mul c c2)))
                       (QRat.mul (evalTerm vars (Prod.mk m c)) (evalTerm vars (Prod.mk m2 c2))) :=
      QRat.eqv_trans sc
        (QRat.eqv_trans (QRat.mul_assoc (QRat.ofZInt c) (QRat.ofZInt c2) _)
          (QRat.eqv_symm
            (QRat.eqv_trans (QRat.mul_assoc (QRat.ofZInt c) (evalMono vars m) _)
              (QRat.mul_congr (QRat.eqv_refl _)
                (QRat.eqv_trans (QRat.eqv_symm (QRat.mul_assoc _ _ _))
                  (QRat.eqv_trans (QRat.mul_congr (QRat.mul_comm _ _) (QRat.eqv_refl _))
                    (QRat.mul_assoc _ _ _)))))))
    QRat.eqv_trans (QRat.add_congr ht ih) (QRat.eqv_symm (QRat.mul_add _ _ _))

def ipMulTerm (m : Mono) : ZInt -> IntPoly -> IntPoly
  | ZInt.zero, _ => List.nil
  | c, b => ipMulTermAux m c b

theorem ipMulTerm_sound (vars : PNat -> QRat) (m : Mono) :
    forall (c : ZInt) (b : IntPoly), QRat.Eqv (evalIntPoly vars (ipMulTerm m c b)) (QRat.mul (evalTerm vars (Prod.mk m c)) (evalIntPoly vars b))
  | ZInt.zero, b =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.mul_congr (QRat.zero_mul _) (QRat.eqv_refl _)) (QRat.zero_mul _))
  | ZInt.pos cp, b => ipMulTermAux_sound vars m (ZInt.pos cp) b
  | ZInt.neg cp, b => ipMulTermAux_sound vars m (ZInt.neg cp) b

def ipMulRows : IntPoly -> IntPoly -> List IntPoly
  | List.nil, _ => List.nil
  | List.cons (Prod.mk m c) rest, b => List.cons (ipMulTerm m c b) (ipMulRows rest b)

theorem ipMulRows_sound (vars : PNat -> QRat) :
    forall (a b : IntPoly), QRat.Eqv (evalPolyList vars (ipMulRows a b)) (QRat.mul (evalIntPoly vars a) (evalIntPoly vars b))
  | List.nil, _ => QRat.eqv_symm (QRat.zero_mul _)
  | List.cons (Prod.mk m c) rest, b =>
    QRat.eqv_trans (QRat.add_congr (ipMulTerm_sound vars m c b) (ipMulRows_sound vars rest b))
      (QRat.eqv_symm (QRat.add_mul _ _ _))

def ipMul (a b : IntPoly) : IntPoly :=
  let rows := ipMulRows a b
  ipMergeAll (List.length rows) rows

theorem ipMul_sound (vars : PNat -> QRat) (a b : IntPoly) :
    QRat.Eqv (evalIntPoly vars (ipMul a b)) (QRat.mul (evalIntPoly vars a) (evalIntPoly vars b)) :=
  QRat.eqv_trans (ipMergeAll_sound vars (List.length (ipMulRows a b)) (ipMulRows a b)) (ipMulRows_sound vars a b)

/-! ## 5. Shared-Denominator Rational Polynomials (`QPoly`) -/

structure QPoly where
  den : Pos
  terms : IntPoly

namespace QPoly

def eval (vars : PNat -> QRat) (p : QPoly) : QRat :=
  QRat.divPos (evalIntPoly vars p.terms) p.den

def zero : QPoly := QPoly.mk Pos.xH List.nil

theorem empty_eval_zero (vars : PNat -> QRat) (d : Pos) : QRat.Eqv (eval vars (QPoly.mk d List.nil)) QRat.zero :=
  QRat.divPos_zero d

def constRat : ZInt -> Pos -> QPoly
  | ZInt.zero, _ => zero
  | n, d => QPoly.mk d (List.cons (Prod.mk List.nil n) List.nil)

theorem constRat_sound (vars : PNat -> QRat) :
    forall (n : ZInt) (d : Pos), QRat.Eqv (eval vars (constRat n d)) (QRat.rat n d)
  | ZInt.zero, _ => Eq.refl ZInt.zero
  | ZInt.pos np, d =>
    have h1 : QRat.Eqv (QRat.add (QRat.mul (QRat.ofZInt (ZInt.pos np)) QRat.one) QRat.zero) (QRat.ofZInt (ZInt.pos np)) :=
      QRat.eqv_trans (QRat.add_zero _) (QRat.mul_one _)
    QRat.eqv_trans (QRat.divPos_congr d h1) (Eq.refl _)
  | ZInt.neg np, d =>
    have h1 : QRat.Eqv (QRat.add (QRat.mul (QRat.ofZInt (ZInt.neg np)) QRat.one) QRat.zero) (QRat.ofZInt (ZInt.neg np)) :=
      QRat.eqv_trans (QRat.add_zero _) (QRat.mul_one _)
    QRat.eqv_trans (QRat.divPos_congr d h1) (Eq.refl _)

def var (v : PNat) : QPoly :=
  QPoly.mk Pos.xH (List.cons (Prod.mk (List.cons (Prod.mk v (PNat.succ PNat.zero)) List.nil) ZInt.one) List.nil)

theorem var_sound (vars : PNat -> QRat) (v : PNat) : QRat.Eqv (eval vars (var v)) (vars v) :=
  have h1 : QRat.Eqv (QRat.add (QRat.mul QRat.one (QRat.mul (QRat.mul (vars v) QRat.one) QRat.one)) QRat.zero) (vars v) :=
    QRat.eqv_trans (QRat.add_zero _)
      (QRat.eqv_trans (QRat.one_mul _)
        (QRat.eqv_trans (QRat.mul_one _) (QRat.mul_one _)))
  QRat.eqv_trans (QRat.divPos_congr Pos.xH h1)
    (congrArg (ZInt.mul (vars v).num) (Eq.symm (ZInt.mul_one (QRat.denZ (vars v)))))

def neg (p : QPoly) : QPoly :=
  match p.terms with
  | List.nil => zero
  | _ => QPoly.mk p.den (ipNeg p.terms)

theorem neg_sound (vars : PNat -> QRat) :
    forall (p : QPoly), QRat.Eqv (eval vars (neg p)) (QRat.neg (eval vars p))
  | QPoly.mk dp List.nil => QRat.eqv_symm (QRat.neg_congr (empty_eval_zero vars dp))
  | QPoly.mk dp (List.cons t ts) => QRat.divPos_congr dp (ipNeg_sound vars (List.cons t ts))

def mkClean (d : Pos) : IntPoly -> QPoly
  | List.nil => zero
  | ts => QPoly.mk d ts

theorem mkClean_sound (vars : PNat -> QRat) (d : Pos) :
    forall (ts : IntPoly), QRat.Eqv (eval vars (mkClean d ts)) (eval vars (QPoly.mk d ts))
  | List.nil => QRat.eqv_symm (empty_eval_zero vars d)
  | List.cons _ _ => QRat.eqv_refl _

def add (p q : QPoly) : QPoly :=
  match p.terms with
  | List.nil => q
  | _ =>
    match q.terms with
    | List.nil => p
    | _ =>
      match Pos.beq p.den q.den with
      | Bool.true => mkClean p.den (ipAdd p.terms q.terms)
      | Bool.false =>
        mkClean (Pos.mul p.den q.den)
          (ipAdd (ipScale (ZInt.pos q.den) p.terms) (ipScale (ZInt.pos p.den) q.terms))

theorem add_sound (vars : PNat -> QRat) :
    forall (p q : QPoly), QRat.Eqv (eval vars (add p q)) (QRat.add (eval vars p) (eval vars q))
  | QPoly.mk dp List.nil, q =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.add_congr (empty_eval_zero vars dp) (QRat.eqv_refl _)) (QRat.zero_add _))
  | QPoly.mk dp (List.cons pt pts), QPoly.mk dq List.nil =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) (empty_eval_zero vars dq)) (QRat.add_zero _))
  | QPoly.mk dp (List.cons pt pts), QPoly.mk dq (List.cons qt qts) =>
    let pts' := List.cons pt pts
    let qts' := List.cons qt qts
    have go : forall (b : Bool), Eq (Pos.beq dp dq) b ->
        QRat.Eqv
          (eval vars
            (match b with
             | Bool.true => mkClean dp (ipAdd pts' qts')
             | Bool.false => mkClean (Pos.mul dp dq) (ipAdd (ipScale (ZInt.pos dq) pts') (ipScale (ZInt.pos dp) qts'))))
          (QRat.add (eval vars (QPoly.mk dp pts')) (eval vars (QPoly.mk dq qts'))) :=
      fun b hb =>
        match b, hb with
        | Bool.true, hb =>
          have hd : Eq dp dq := Pos.beq_eq dp dq hb
          Eq.subst (motive := fun dx =>
              QRat.Eqv (eval vars (mkClean dp (ipAdd pts' qts')))
                       (QRat.add (eval vars (QPoly.mk dp pts')) (eval vars (QPoly.mk dx qts'))))
            hd
            (QRat.eqv_trans (mkClean_sound vars dp (ipAdd pts' qts'))
              (QRat.eqv_trans (QRat.divPos_congr dp (ipAdd_sound vars pts' qts'))
                (QRat.divPos_add_same (evalIntPoly vars pts') (evalIntPoly vars qts') dp)))
        | Bool.false, _ =>
          have s1 := ipAdd_sound vars (ipScale (ZInt.pos dq) pts') (ipScale (ZInt.pos dp) qts')
          have s2 := QRat.add_congr (ipScale_sound vars (ZInt.pos dq) pts') (ipScale_sound vars (ZInt.pos dp) qts')
          QRat.eqv_trans (mkClean_sound vars (Pos.mul dp dq) _)
            (QRat.eqv_trans (QRat.divPos_congr (Pos.mul dp dq) (QRat.eqv_trans s1 s2))
              (QRat.divPos_add_gen (evalIntPoly vars pts') (evalIntPoly vars qts') dp dq))
    go (Pos.beq dp dq) (Eq.refl _)

def sub (p q : QPoly) : QPoly := add p (neg q)

theorem sub_sound (vars : PNat -> QRat) (p q : QPoly) :
    QRat.Eqv (eval vars (sub p q)) (QRat.sub (eval vars p) (eval vars q)) :=
  QRat.eqv_trans (add_sound vars p (neg q)) (QRat.add_congr (QRat.eqv_refl _) (neg_sound vars q))

def mul (p q : QPoly) : QPoly :=
  match p.terms with
  | List.nil => zero
  | _ =>
    match q.terms with
    | List.nil => zero
    | _ => QPoly.mk (Pos.mul p.den q.den) (ipMul p.terms q.terms)

theorem mul_sound (vars : PNat -> QRat) :
    forall (p q : QPoly), QRat.Eqv (eval vars (mul p q)) (QRat.mul (eval vars p) (eval vars q))
  | QPoly.mk dp List.nil, q =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.mul_congr (empty_eval_zero vars dp) (QRat.eqv_refl _)) (QRat.zero_mul _))
  | QPoly.mk dp (List.cons pt pts), QPoly.mk dq List.nil =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl _) (empty_eval_zero vars dq)) (QRat.mul_zero _))
  | QPoly.mk dp (List.cons pt pts), QPoly.mk dq (List.cons qt qts) =>
    QRat.eqv_trans
      (QRat.divPos_congr (Pos.mul dp dq) (ipMul_sound vars (List.cons pt pts) (List.cons qt qts)))
      (QRat.divPos_mul (evalIntPoly vars (List.cons pt pts)) (evalIntPoly vars (List.cons qt qts)) dp dq)

def divPos (p : QPoly) (d : Pos) : QPoly :=
  match p.terms with
  | List.nil => zero
  | _ => QPoly.mk (Pos.mul p.den d) p.terms

theorem divPos_sound (vars : PNat -> QRat) :
    forall (p : QPoly) (d : Pos), QRat.Eqv (eval vars (divPos p d)) (QRat.divPos (eval vars p) d)
  | QPoly.mk dp List.nil, d =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.divPos_congr d (empty_eval_zero vars dp)) (QRat.divPos_zero d))
  | QPoly.mk dp (List.cons pt pts), d =>
    QRat.divPos_divPos (evalIntPoly vars (List.cons pt pts)) dp d

def pow (p : QPoly) : PNat -> QPoly
  | PNat.zero => constRat ZInt.one Pos.xH
  | PNat.succ k => mul p (pow p k)

theorem pow_sound (vars : PNat -> QRat) (p : QPoly) :
    forall k : PNat, QRat.Eqv (eval vars (pow p k)) (QRat.pow (eval vars p) k)
  | PNat.zero => constRat_sound vars ZInt.one Pos.xH
  | PNat.succ k => QRat.eqv_trans (mul_sound vars p (pow p k)) (QRat.mul_congr (QRat.eqv_refl _) (pow_sound vars p k))

def eqCheck (p q : QPoly) : Bool :=
  match Pos.beq p.den q.den with
  | Bool.true => intPolyBeq p.terms q.terms
  | Bool.false =>
    intPolyBeq (ipScale (ZInt.pos q.den) p.terms) (ipScale (ZInt.pos p.den) q.terms)

theorem eqCheck_sound (vars : PNat -> QRat) (p q : QPoly) (h : Eq (eqCheck p q) Bool.true) :
    QRat.Eqv (eval vars p) (eval vars q) :=
  have go : forall (b : Bool), Eq (Pos.beq p.den q.den) b ->
      Eq (match b with
          | Bool.true => intPolyBeq p.terms q.terms
          | Bool.false => intPolyBeq (ipScale (ZInt.pos q.den) p.terms) (ipScale (ZInt.pos p.den) q.terms)) Bool.true ->
      QRat.Eqv (eval vars p) (eval vars q) :=
    fun b hb h0 =>
      match b, hb, h0 with
      | Bool.true, hb, h0 =>
        have hd : Eq p.den q.den := Pos.beq_eq p.den q.den hb
        have ht : Eq p.terms q.terms := intPolyBeq_eq p.terms q.terms h0
        have hpq : Eq p q :=
          match p, q, hd, ht with
          | QPoly.mk dp pts, QPoly.mk dq qts, hd, ht => congrArg2 QPoly.mk hd ht
        Eq.subst (motive := fun x => QRat.Eqv (eval vars p) (eval vars x)) hpq (QRat.eqv_refl _)
      | Bool.false, _, h0 =>
        have ht : Eq (ipScale (ZInt.pos q.den) p.terms) (ipScale (ZInt.pos p.den) q.terms) :=
          intPolyBeq_eq _ _ h0
        have hev : Eq (evalIntPoly vars (ipScale (ZInt.pos q.den) p.terms))
                      (evalIntPoly vars (ipScale (ZInt.pos p.den) q.terms)) :=
          congrArg (evalIntPoly vars) ht
        have s1 := ipScale_sound vars (ZInt.pos q.den) p.terms
        have s2 := ipScale_sound vars (ZInt.pos p.den) q.terms
        have s3 : QRat.Eqv (QRat.mul (QRat.ofZInt (ZInt.pos q.den)) (evalIntPoly vars p.terms))
                           (QRat.mul (QRat.ofZInt (ZInt.pos p.den)) (evalIntPoly vars q.terms)) :=
          QRat.eqv_trans (QRat.eqv_symm s1)
            (Eq.subst (motive := fun x => QRat.Eqv x (QRat.mul (QRat.ofZInt (ZInt.pos p.den)) (evalIntPoly vars q.terms)))
              (Eq.symm hev) s2)
        let ep := evalIntPoly vars p.terms
        let eq_ := evalIntPoly vars q.terms
        have hl : Eq (ZInt.mul ep.num (ZInt.mul (QRat.denZ eq_) (ZInt.pos q.den)))
                     (ZInt.mul (ZInt.mul (ZInt.pos q.den) ep.num) (QRat.denZ eq_)) :=
          Eq.trans (congrArg (ZInt.mul ep.num) (ZInt.mul_comm (QRat.denZ eq_) (ZInt.pos q.den)))
            (Eq.trans (Eq.symm (ZInt.mul_assoc ep.num (ZInt.pos q.den) (QRat.denZ eq_)))
              (congrArg (fun t => ZInt.mul t (QRat.denZ eq_)) (ZInt.mul_comm ep.num (ZInt.pos q.den))))
        have hr : Eq (ZInt.mul eq_.num (ZInt.mul (QRat.denZ ep) (ZInt.pos p.den)))
                     (ZInt.mul (ZInt.mul (ZInt.pos p.den) eq_.num) (QRat.denZ ep)) :=
          Eq.trans (congrArg (ZInt.mul eq_.num) (ZInt.mul_comm (QRat.denZ ep) (ZInt.pos p.den)))
            (Eq.trans (Eq.symm (ZInt.mul_assoc eq_.num (ZInt.pos p.den) (QRat.denZ ep)))
              (congrArg (fun t => ZInt.mul t (QRat.denZ ep)) (ZInt.mul_comm eq_.num (ZInt.pos p.den))))
        Eq.trans hl (Eq.trans s3 (Eq.symm hr))
  go (Pos.beq p.den q.den) (Eq.refl _) h

end QPoly

/-! ## 6. 4D Hurwitz Quaternions (`HQ`) over `QRat` -/

structure HQ where
  w : QRat
  x : QRat
  y : QRat
  z : QRat

namespace HQ

def sc (r : QRat) : HQ := HQ.mk r QRat.zero QRat.zero QRat.zero
def ofZInt (n : ZInt) : HQ := sc (QRat.ofZInt n)
def rat (n : ZInt) (d : Pos) : HQ := sc (QRat.rat n d)
def zero : HQ := ofZInt ZInt.zero
def one : HQ := ofZInt ZInt.one
def basisI : HQ := HQ.mk QRat.zero QRat.one QRat.zero QRat.zero
def basisJ : HQ := HQ.mk QRat.zero QRat.zero QRat.one QRat.zero
def basisK : HQ := HQ.mk QRat.zero QRat.zero QRat.zero QRat.one

def quat (a b c d : HQ) : HQ := HQ.mk a.w b.w c.w d.w
def conj (q : HQ) : HQ := HQ.mk q.w (QRat.neg q.x) (QRat.neg q.y) (QRat.neg q.z)
def re (q : HQ) : HQ := sc q.w
def im (q : HQ) : HQ := HQ.mk QRat.zero q.x q.y q.z
def qx (q : HQ) : HQ := sc q.x
def qy (q : HQ) : HQ := sc q.y
def qz (q : HQ) : HQ := sc q.z

def add (a b : HQ) : HQ := HQ.mk (QRat.add a.w b.w) (QRat.add a.x b.x) (QRat.add a.y b.y) (QRat.add a.z b.z)
def neg (a : HQ) : HQ := HQ.mk (QRat.neg a.w) (QRat.neg a.x) (QRat.neg a.y) (QRat.neg a.z)
def sub (a b : HQ) : HQ := add a (neg b)

def mul (a b : HQ) : HQ :=
  HQ.mk
    (QRat.sub (QRat.sub (QRat.sub (QRat.mul a.w b.w) (QRat.mul a.x b.x)) (QRat.mul a.y b.y)) (QRat.mul a.z b.z))
    (QRat.sub (QRat.add (QRat.add (QRat.mul a.w b.x) (QRat.mul a.x b.w)) (QRat.mul a.y b.z)) (QRat.mul a.z b.y))
    (QRat.add (QRat.add (QRat.sub (QRat.mul a.w b.y) (QRat.mul a.x b.z)) (QRat.mul a.y b.w)) (QRat.mul a.z b.x))
    (QRat.add (QRat.sub (QRat.add (QRat.mul a.w b.z) (QRat.mul a.x b.y)) (QRat.mul a.y b.x)) (QRat.mul a.z b.w))

def divPos (a : HQ) (d : Pos) : HQ :=
  HQ.mk (QRat.divPos a.w d) (QRat.divPos a.x d) (QRat.divPos a.y d) (QRat.divPos a.z d)

def scaleRat (n : ZInt) (d : Pos) (a : HQ) : HQ :=
  HQ.mk (QRat.scaleRat n d a.w) (QRat.scaleRat n d a.x) (QRat.scaleRat n d a.y) (QRat.scaleRat n d a.z)

def pow (a : HQ) : PNat -> HQ
  | PNat.zero => one
  | PNat.succ k => mul a (pow a k)

def normSqScalar (q : HQ) : QRat :=
  QRat.add (QRat.add (QRat.mul q.w q.w) (QRat.mul q.x q.x))
           (QRat.add (QRat.mul q.y q.y) (QRat.mul q.z q.z))

def norm_sq (q : HQ) : HQ := sc (normSqScalar q)

def dot (a b : HQ) : HQ :=
  sc (QRat.add (QRat.add (QRat.mul a.w b.w) (QRat.mul a.x b.x))
               (QRat.add (QRat.mul a.y b.y) (QRat.mul a.z b.z)))

def cross (a b : HQ) : HQ :=
  HQ.mk QRat.zero
    (QRat.sub (QRat.mul a.y b.z) (QRat.mul a.z b.y))
    (QRat.sub (QRat.mul a.z b.x) (QRat.mul a.x b.z))
    (QRat.sub (QRat.mul a.x b.y) (QRat.mul a.y b.x))

def comm (a b : HQ) : HQ := sub (mul a b) (mul b a)
def plaquette (a b : HQ) : HQ := mul (mul a b) (mul (conj a) (conj b))

def compassTerm (w a b c : QRat) (v : HQ) : HQ :=
  let g : HQ := HQ.mk w a b c
  mul (mul g v) (conj g)

def pos3 : Pos := Pos.xI Pos.xH
def pos4 : Pos := Pos.xO (Pos.xO Pos.xH)
def pos12 : Pos := Pos.xO (Pos.xO (Pos.xI Pos.xH))

def compass (q v : HQ) : HQ :=
  let qw := q.w; let qx := q.x; let qy := q.y; let qz := q.z
  let nqx := QRat.neg qx; let nqy := QRat.neg qy; let nqz := QRat.neg qz
  let s0  := add zero (compassTerm qw qx qy qz v)
  let s1  := add s0   (compassTerm qw qy qz qx v)
  let s2  := add s1   (compassTerm qw qz qx qy v)
  let s3  := add s2   (compassTerm qw qx nqy nqz v)
  let s4  := add s3   (compassTerm qw nqy nqz qx v)
  let s5  := add s4   (compassTerm qw nqz qx nqy v)
  let s6  := add s5   (compassTerm qw nqx qy nqz v)
  let s7  := add s6   (compassTerm qw qy nqz nqx v)
  let s8  := add s7   (compassTerm qw nqz nqx qy v)
  let s9  := add s8   (compassTerm qw nqx nqy qz v)
  let s10 := add s9   (compassTerm qw nqy qz nqx v)
  let s11 := add s10  (compassTerm qw qz nqx nqy v)
  divPos s11 pos12

def compass_eig (q : HQ) : HQ :=
  sc (QRat.divPos (QRat.sub (QRat.mul (QRat.ofZInt (ZInt.pos pos4)) (QRat.mul q.w q.w)) (normSqScalar q)) pos3)

def Eqv (a b : HQ) : Prop :=
  And (QRat.Eqv a.w b.w) (And (QRat.Eqv a.x b.x) (And (QRat.Eqv a.y b.y) (QRat.Eqv a.z b.z)))

def Le (a b : HQ) : Prop := QRat.Le a.w b.w
def Ge (a b : HQ) : Prop := Le b a

theorem eqv_refl (a : HQ) : Eqv a a :=
  And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))

theorem eqv_symm {a b : HQ} (h : Eqv a b) : Eqv b a :=
  And.intro (QRat.eqv_symm h.left)
    (And.intro (QRat.eqv_symm h.right.left)
      (And.intro (QRat.eqv_symm h.right.right.left) (QRat.eqv_symm h.right.right.right)))

theorem eqv_trans {a b c : HQ} (hab : Eqv a b) (hbc : Eqv b c) : Eqv a c :=
  And.intro (QRat.eqv_trans hab.left hbc.left)
    (And.intro (QRat.eqv_trans hab.right.left hbc.right.left)
      (And.intro (QRat.eqv_trans hab.right.right.left hbc.right.right.left)
                 (QRat.eqv_trans hab.right.right.right hbc.right.right.right)))

theorem add_congr {a1 a2 b1 b2 : HQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (add a1 b1) (add a2 b2) :=
  And.intro (QRat.add_congr ha.left hb.left)
    (And.intro (QRat.add_congr ha.right.left hb.right.left)
      (And.intro (QRat.add_congr ha.right.right.left hb.right.right.left)
                 (QRat.add_congr ha.right.right.right hb.right.right.right)))

theorem neg_congr {a b : HQ} (h : Eqv a b) : Eqv (neg a) (neg b) :=
  And.intro (QRat.neg_congr h.left)
    (And.intro (QRat.neg_congr h.right.left)
      (And.intro (QRat.neg_congr h.right.right.left) (QRat.neg_congr h.right.right.right)))

theorem sub_congr {a1 a2 b1 b2 : HQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

theorem mul_congr {a1 a2 b1 b2 : HQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (mul a1 b1) (mul a2 b2) :=
  And.intro
    (QRat.sub_congr
      (QRat.sub_congr
        (QRat.sub_congr (QRat.mul_congr ha.left hb.left) (QRat.mul_congr ha.right.left hb.right.left))
        (QRat.mul_congr ha.right.right.left hb.right.right.left))
      (QRat.mul_congr ha.right.right.right hb.right.right.right))
    (And.intro
      (QRat.sub_congr
        (QRat.add_congr
          (QRat.add_congr (QRat.mul_congr ha.left hb.right.left) (QRat.mul_congr ha.right.left hb.left))
          (QRat.mul_congr ha.right.right.left hb.right.right.right))
        (QRat.mul_congr ha.right.right.right hb.right.right.left))
      (And.intro
        (QRat.add_congr
          (QRat.add_congr
            (QRat.sub_congr (QRat.mul_congr ha.left hb.right.right.left) (QRat.mul_congr ha.right.left hb.right.right.right))
            (QRat.mul_congr ha.right.right.left hb.left))
          (QRat.mul_congr ha.right.right.right hb.right.left))
        (QRat.add_congr
          (QRat.sub_congr
            (QRat.add_congr (QRat.mul_congr ha.left hb.right.right.right) (QRat.mul_congr ha.right.left hb.right.right.left))
            (QRat.mul_congr ha.right.right.left hb.right.left))
          (QRat.mul_congr ha.right.right.right hb.left))))

theorem divPos_congr {a b : HQ} (d : Pos) (h : Eqv a b) : Eqv (divPos a d) (divPos b d) :=
  And.intro (QRat.divPos_congr d h.left)
    (And.intro (QRat.divPos_congr d h.right.left)
      (And.intro (QRat.divPos_congr d h.right.right.left) (QRat.divPos_congr d h.right.right.right)))

theorem scaleRat_congr (n : ZInt) (d : Pos) {a b : HQ} (h : Eqv a b) : Eqv (scaleRat n d a) (scaleRat n d b) :=
  And.intro (QRat.mul_congr (QRat.eqv_refl _) h.left)
    (And.intro (QRat.mul_congr (QRat.eqv_refl _) h.right.left)
      (And.intro (QRat.mul_congr (QRat.eqv_refl _) h.right.right.left)
                 (QRat.mul_congr (QRat.eqv_refl _) h.right.right.right)))

theorem pow_congr {a b : HQ} (h : Eqv a b) : forall k : PNat, Eqv (pow a k) (pow b k)
  | PNat.zero => eqv_refl one
  | PNat.succ k => mul_congr h (pow_congr h k)

theorem conj_congr {a b : HQ} (h : Eqv a b) : Eqv (conj a) (conj b) :=
  And.intro h.left
    (And.intro (QRat.neg_congr h.right.left)
      (And.intro (QRat.neg_congr h.right.right.left) (QRat.neg_congr h.right.right.right)))

theorem sc_congr {a b : QRat} (h : QRat.Eqv a b) : Eqv (sc a) (sc b) :=
  And.intro h (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))

theorem normSqScalar_congr {a b : HQ} (h : Eqv a b) : QRat.Eqv (normSqScalar a) (normSqScalar b) :=
  QRat.add_congr
    (QRat.add_congr (QRat.mul_congr h.left h.left) (QRat.mul_congr h.right.left h.right.left))
    (QRat.add_congr (QRat.mul_congr h.right.right.left h.right.right.left)
                    (QRat.mul_congr h.right.right.right h.right.right.right))

theorem sub_w_zero {a b : HQ} (h : Eqv a b) : QRat.Eqv (sub a b).w QRat.zero := QRat.sub_eqv_zero_of_eqv h.left
theorem sub_x_zero {a b : HQ} (h : Eqv a b) : QRat.Eqv (sub a b).x QRat.zero := QRat.sub_eqv_zero_of_eqv h.right.left
theorem sub_y_zero {a b : HQ} (h : Eqv a b) : QRat.Eqv (sub a b).y QRat.zero := QRat.sub_eqv_zero_of_eqv h.right.right.left
theorem sub_z_zero {a b : HQ} (h : Eqv a b) : QRat.Eqv (sub a b).z QRat.zero := QRat.sub_eqv_zero_of_eqv h.right.right.right

end HQ

/-! ## 7. 4D Normalized Polynomial Quaternions (`QPoly4`) -/

structure QPoly4 where
  w : QPoly
  x : QPoly
  y : QPoly
  z : QPoly

namespace QPoly4

def eval (vars : PNat -> QRat) (p : QPoly4) : HQ :=
  HQ.mk (QPoly.eval vars p.w) (QPoly.eval vars p.x) (QPoly.eval vars p.y) (QPoly.eval vars p.z)

def sc (p : QPoly) : QPoly4 := QPoly4.mk p QPoly.zero QPoly.zero QPoly.zero
def zero : QPoly4 := sc QPoly.zero
def one : QPoly4 := sc (QPoly.constRat ZInt.one Pos.xH)
def basisI : QPoly4 := QPoly4.mk QPoly.zero (QPoly.constRat ZInt.one Pos.xH) QPoly.zero QPoly.zero
def basisJ : QPoly4 := QPoly4.mk QPoly.zero QPoly.zero (QPoly.constRat ZInt.one Pos.xH) QPoly.zero
def basisK : QPoly4 := QPoly4.mk QPoly.zero QPoly.zero QPoly.zero (QPoly.constRat ZInt.one Pos.xH)

def quat (a b c d : QPoly4) : QPoly4 := QPoly4.mk a.w b.w c.w d.w
def conj (q : QPoly4) : QPoly4 := QPoly4.mk q.w (QPoly.neg q.x) (QPoly.neg q.y) (QPoly.neg q.z)
def re (q : QPoly4) : QPoly4 := sc q.w
def im (q : QPoly4) : QPoly4 := QPoly4.mk QPoly.zero q.x q.y q.z
def qx (q : QPoly4) : QPoly4 := sc q.x
def qy (q : QPoly4) : QPoly4 := sc q.y
def qz (q : QPoly4) : QPoly4 := sc q.z

def add (a b : QPoly4) : QPoly4 :=
  QPoly4.mk (QPoly.add a.w b.w) (QPoly.add a.x b.x) (QPoly.add a.y b.y) (QPoly.add a.z b.z)

def neg (a : QPoly4) : QPoly4 :=
  QPoly4.mk (QPoly.neg a.w) (QPoly.neg a.x) (QPoly.neg a.y) (QPoly.neg a.z)

def sub (a b : QPoly4) : QPoly4 := add a (neg b)

def mul (a b : QPoly4) : QPoly4 :=
  QPoly4.mk
    (QPoly.sub (QPoly.sub (QPoly.sub (QPoly.mul a.w b.w) (QPoly.mul a.x b.x)) (QPoly.mul a.y b.y)) (QPoly.mul a.z b.z))
    (QPoly.sub (QPoly.add (QPoly.add (QPoly.mul a.w b.x) (QPoly.mul a.x b.w)) (QPoly.mul a.y b.z)) (QPoly.mul a.z b.y))
    (QPoly.add (QPoly.add (QPoly.sub (QPoly.mul a.w b.y) (QPoly.mul a.x b.z)) (QPoly.mul a.y b.w)) (QPoly.mul a.z b.x))
    (QPoly.add (QPoly.sub (QPoly.add (QPoly.mul a.w b.z) (QPoly.mul a.x b.y)) (QPoly.mul a.y b.x)) (QPoly.mul a.z b.w))

def divPos (a : QPoly4) (d : Pos) : QPoly4 :=
  QPoly4.mk (QPoly.divPos a.w d) (QPoly.divPos a.x d) (QPoly.divPos a.y d) (QPoly.divPos a.z d)

def scaleRat (n : ZInt) (d : Pos) (a : QPoly4) : QPoly4 :=
  let c := QPoly.constRat n d
  QPoly4.mk (QPoly.mul c a.w) (QPoly.mul c a.x) (QPoly.mul c a.y) (QPoly.mul c a.z)

def pow (a : QPoly4) : PNat -> QPoly4
  | PNat.zero => one
  | PNat.succ k => mul a (pow a k)

def normSqPoly (q : QPoly4) : QPoly :=
  QPoly.add (QPoly.add (QPoly.mul q.w q.w) (QPoly.mul q.x q.x))
            (QPoly.add (QPoly.mul q.y q.y) (QPoly.mul q.z q.z))

def norm_sq (q : QPoly4) : QPoly4 := sc (normSqPoly q)

def dot (a b : QPoly4) : QPoly4 :=
  sc (QPoly.add (QPoly.add (QPoly.mul a.w b.w) (QPoly.mul a.x b.x))
                (QPoly.add (QPoly.mul a.y b.y) (QPoly.mul a.z b.z)))

def cross (a b : QPoly4) : QPoly4 :=
  QPoly4.mk QPoly.zero
    (QPoly.sub (QPoly.mul a.y b.z) (QPoly.mul a.z b.y))
    (QPoly.sub (QPoly.mul a.z b.x) (QPoly.mul a.x b.z))
    (QPoly.sub (QPoly.mul a.x b.y) (QPoly.mul a.y b.x))

def comm (a b : QPoly4) : QPoly4 := sub (mul a b) (mul b a)
def plaquette (a b : QPoly4) : QPoly4 := mul (mul a b) (mul (conj a) (conj b))

def compassTerm (w a b c : QPoly) (v : QPoly4) : QPoly4 :=
  let g : QPoly4 := QPoly4.mk w a b c
  mul (mul g v) (conj g)

def compass (q v : QPoly4) : QPoly4 :=
  let qw := q.w; let qx := q.x; let qy := q.y; let qz := q.z
  let nqx := QPoly.neg qx; let nqy := QPoly.neg qy; let nqz := QPoly.neg qz
  let s0  := add zero (compassTerm qw qx qy qz v)
  let s1  := add s0   (compassTerm qw qy qz qx v)
  let s2  := add s1   (compassTerm qw qz qx qy v)
  let s3  := add s2   (compassTerm qw qx nqy nqz v)
  let s4  := add s3   (compassTerm qw nqy nqz qx v)
  let s5  := add s4   (compassTerm qw nqz qx nqy v)
  let s6  := add s5   (compassTerm qw nqx qy nqz v)
  let s7  := add s6   (compassTerm qw qy nqz nqx v)
  let s8  := add s7   (compassTerm qw nqz nqx qy v)
  let s9  := add s8   (compassTerm qw nqx nqy qz v)
  let s10 := add s9   (compassTerm qw nqy qz nqx v)
  let s11 := add s10  (compassTerm qw qz nqx nqy v)
  divPos s11 HQ.pos12

def compass_eig (q : QPoly4) : QPoly4 :=
  sc (QPoly.divPos (QPoly.sub (QPoly.mul (QPoly.constRat (ZInt.pos HQ.pos4) Pos.xH) (QPoly.mul q.w q.w)) (normSqPoly q)) HQ.pos3)

def eqCheck (a b : QPoly4) : Bool :=
  boolAnd (boolAnd (boolAnd (QPoly.eqCheck a.w b.w) (QPoly.eqCheck a.x b.x))
                   (QPoly.eqCheck a.y b.y))
          (QPoly.eqCheck a.z b.z)

theorem eqCheck_sound (vars : PNat -> QRat) (a b : QPoly4) (h : Eq (eqCheck a b) Bool.true) :
    HQ.Eqv (eval vars a) (eval vars b) :=
  have h123 := bool_and_left h
  have h4 := bool_and_right h
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  And.intro (QPoly.eqCheck_sound vars a.w b.w h1)
    (And.intro (QPoly.eqCheck_sound vars a.x b.x h2)
      (And.intro (QPoly.eqCheck_sound vars a.y b.y h3) (QPoly.eqCheck_sound vars a.z b.z h4)))

theorem add_sound (vars : PNat -> QRat) (a b : QPoly4) :
    HQ.Eqv (eval vars (add a b)) (HQ.add (eval vars a) (eval vars b)) :=
  And.intro (QPoly.add_sound vars a.w b.w)
    (And.intro (QPoly.add_sound vars a.x b.x)
      (And.intro (QPoly.add_sound vars a.y b.y) (QPoly.add_sound vars a.z b.z)))

theorem neg_sound (vars : PNat -> QRat) (a : QPoly4) :
    HQ.Eqv (eval vars (neg a)) (HQ.neg (eval vars a)) :=
  And.intro (QPoly.neg_sound vars a.w)
    (And.intro (QPoly.neg_sound vars a.x)
      (And.intro (QPoly.neg_sound vars a.y) (QPoly.neg_sound vars a.z)))

theorem sub_sound (vars : PNat -> QRat) (a b : QPoly4) :
    HQ.Eqv (eval vars (sub a b)) (HQ.sub (eval vars a) (eval vars b)) :=
  HQ.eqv_trans (add_sound vars a (neg b)) (HQ.add_congr (HQ.eqv_refl _) (neg_sound vars b))

theorem mul_sound (vars : PNat -> QRat) (a b : QPoly4) :
    HQ.Eqv (eval vars (mul a b)) (HQ.mul (eval vars a) (eval vars b)) :=
  And.intro
    (QRat.eqv_trans (QPoly.sub_sound vars _ _)
      (QRat.sub_congr
        (QRat.eqv_trans (QPoly.sub_sound vars _ _)
          (QRat.sub_congr
            (QRat.eqv_trans (QPoly.sub_sound vars _ _)
              (QRat.sub_congr (QPoly.mul_sound vars _ _) (QPoly.mul_sound vars _ _)))
            (QPoly.mul_sound vars _ _)))
        (QPoly.mul_sound vars _ _)))
    (And.intro
      (QRat.eqv_trans (QPoly.sub_sound vars _ _)
        (QRat.sub_congr
          (QRat.eqv_trans (QPoly.add_sound vars _ _)
            (QRat.add_congr
              (QRat.eqv_trans (QPoly.add_sound vars _ _)
                (QRat.add_congr (QPoly.mul_sound vars _ _) (QPoly.mul_sound vars _ _)))
              (QPoly.mul_sound vars _ _)))
          (QPoly.mul_sound vars _ _)))
      (And.intro
        (QRat.eqv_trans (QPoly.add_sound vars _ _)
          (QRat.add_congr
            (QRat.eqv_trans (QPoly.add_sound vars _ _)
              (QRat.add_congr
                (QRat.eqv_trans (QPoly.sub_sound vars _ _)
                  (QRat.sub_congr (QPoly.mul_sound vars _ _) (QPoly.mul_sound vars _ _)))
                (QPoly.mul_sound vars _ _)))
            (QPoly.mul_sound vars _ _)))
        (QRat.eqv_trans (QPoly.add_sound vars _ _)
          (QRat.add_congr
            (QRat.eqv_trans (QPoly.sub_sound vars _ _)
              (QRat.sub_congr
                (QRat.eqv_trans (QPoly.add_sound vars _ _)
                  (QRat.add_congr (QPoly.mul_sound vars _ _) (QPoly.mul_sound vars _ _)))
                (QPoly.mul_sound vars _ _)))
            (QPoly.mul_sound vars _ _)))))

theorem divPos_sound (vars : PNat -> QRat) (a : QPoly4) (d : Pos) :
    HQ.Eqv (eval vars (divPos a d)) (HQ.divPos (eval vars a) d) :=
  And.intro (QPoly.divPos_sound vars a.w d)
    (And.intro (QPoly.divPos_sound vars a.x d)
      (And.intro (QPoly.divPos_sound vars a.y d) (QPoly.divPos_sound vars a.z d)))

theorem scaleRat_sound (vars : PNat -> QRat) (n : ZInt) (d : Pos) (a : QPoly4) :
    HQ.Eqv (eval vars (scaleRat n d a)) (HQ.scaleRat n d (eval vars a)) :=
  And.intro (QRat.eqv_trans (QPoly.mul_sound vars _ a.w) (QRat.mul_congr (QPoly.constRat_sound vars n d) (QRat.eqv_refl _)))
    (And.intro (QRat.eqv_trans (QPoly.mul_sound vars _ a.x) (QRat.mul_congr (QPoly.constRat_sound vars n d) (QRat.eqv_refl _)))
      (And.intro (QRat.eqv_trans (QPoly.mul_sound vars _ a.y) (QRat.mul_congr (QPoly.constRat_sound vars n d) (QRat.eqv_refl _)))
                 (QRat.eqv_trans (QPoly.mul_sound vars _ a.z) (QRat.mul_congr (QPoly.constRat_sound vars n d) (QRat.eqv_refl _)))))

theorem pow_sound (vars : PNat -> QRat) (a : QPoly4) :
    forall k : PNat, HQ.Eqv (eval vars (pow a k)) (HQ.pow (eval vars a) k)
  | PNat.zero =>
    And.intro (QPoly.constRat_sound vars ZInt.one Pos.xH)
      (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | PNat.succ k => HQ.eqv_trans (mul_sound vars a (pow a k)) (HQ.mul_congr (HQ.eqv_refl _) (pow_sound vars a k))

theorem conj_sound (vars : PNat -> QRat) (q : QPoly4) :
    HQ.Eqv (eval vars (conj q)) (HQ.conj (eval vars q)) :=
  And.intro (QRat.eqv_refl _)
    (And.intro (QPoly.neg_sound vars q.x)
      (And.intro (QPoly.neg_sound vars q.y) (QPoly.neg_sound vars q.z)))

theorem normSqPoly_sound (vars : PNat -> QRat) (q : QPoly4) :
    QRat.Eqv (QPoly.eval vars (normSqPoly q)) (HQ.normSqScalar (eval vars q)) :=
  QRat.eqv_trans (QPoly.add_sound vars _ _)
    (QRat.add_congr
      (QRat.eqv_trans (QPoly.add_sound vars _ _)
        (QRat.add_congr (QPoly.mul_sound vars _ _) (QPoly.mul_sound vars _ _)))
      (QRat.eqv_trans (QPoly.add_sound vars _ _)
        (QRat.add_congr (QPoly.mul_sound vars _ _) (QPoly.mul_sound vars _ _))))

theorem compassTerm_sound (vars : PNat -> QRat) (w a b c : QPoly) (v : QPoly4) :
    HQ.Eqv (eval vars (compassTerm w a b c v))
      (HQ.compassTerm (QPoly.eval vars w) (QPoly.eval vars a) (QPoly.eval vars b) (QPoly.eval vars c) (eval vars v)) :=
  HQ.eqv_trans (mul_sound vars _ _)
    (HQ.mul_congr (mul_sound vars _ _) (conj_sound vars _))

theorem compass_sound (vars : PNat -> QRat) (q v : QPoly4) :
    HQ.Eqv (eval vars (compass q v)) (HQ.compass (eval vars q) (eval vars v)) :=
  have hn_x := QPoly.neg_sound vars q.x
  have hn_y := QPoly.neg_sound vars q.y
  have hn_z := QPoly.neg_sound vars q.z
  have c_congr : forall {w1 w2 a1 a2 b1 b2 c1 c2 : QRat},
      QRat.Eqv w1 w2 -> QRat.Eqv a1 a2 -> QRat.Eqv b1 b2 -> QRat.Eqv c1 c2 ->
      HQ.Eqv (HQ.compassTerm w1 a1 b1 c1 (eval vars v)) (HQ.compassTerm w2 a2 b2 c2 (eval vars v)) :=
    fun hw ha hb hc =>
      HQ.mul_congr (HQ.mul_congr (And.intro hw (And.intro ha (And.intro hb hc))) (HQ.eqv_refl _))
        (HQ.conj_congr (And.intro hw (And.intro ha (And.intro hb hc))))
  have t0  := compassTerm_sound vars q.w q.x q.y q.z v
  have t1  := compassTerm_sound vars q.w q.y q.z q.x v
  have t2  := compassTerm_sound vars q.w q.z q.x q.y v
  have t3  := HQ.eqv_trans (compassTerm_sound vars q.w q.x (QPoly.neg q.y) (QPoly.neg q.z) v) (c_congr (QRat.eqv_refl _) (QRat.eqv_refl _) hn_y hn_z)
  have t4  := HQ.eqv_trans (compassTerm_sound vars q.w (QPoly.neg q.y) (QPoly.neg q.z) q.x v) (c_congr (QRat.eqv_refl _) hn_y hn_z (QRat.eqv_refl _))
  have t5  := HQ.eqv_trans (compassTerm_sound vars q.w (QPoly.neg q.z) q.x (QPoly.neg q.y) v) (c_congr (QRat.eqv_refl _) hn_z (QRat.eqv_refl _) hn_y)
  have t6  := HQ.eqv_trans (compassTerm_sound vars q.w (QPoly.neg q.x) q.y (QPoly.neg q.z) v) (c_congr (QRat.eqv_refl _) hn_x (QRat.eqv_refl _) hn_z)
  have t7  := HQ.eqv_trans (compassTerm_sound vars q.w q.y (QPoly.neg q.z) (QPoly.neg q.x) v) (c_congr (QRat.eqv_refl _) (QRat.eqv_refl _) hn_z hn_x)
  have t8  := HQ.eqv_trans (compassTerm_sound vars q.w (QPoly.neg q.z) (QPoly.neg q.x) q.y v) (c_congr (QRat.eqv_refl _) hn_z hn_x (QRat.eqv_refl _))
  have t9  := HQ.eqv_trans (compassTerm_sound vars q.w (QPoly.neg q.x) (QPoly.neg q.y) q.z v) (c_congr (QRat.eqv_refl _) hn_x hn_y (QRat.eqv_refl _))
  have t10 := HQ.eqv_trans (compassTerm_sound vars q.w (QPoly.neg q.y) q.z (QPoly.neg q.x) v) (c_congr (QRat.eqv_refl _) hn_y (QRat.eqv_refl _) hn_x)
  have t11 := HQ.eqv_trans (compassTerm_sound vars q.w q.z (QPoly.neg q.x) (QPoly.neg q.y) v) (c_congr (QRat.eqv_refl _) (QRat.eqv_refl _) hn_x hn_y)
  have step : forall {sa : QPoly4} {ha : HQ} {tb : QPoly4} {hb : HQ},
      HQ.Eqv (eval vars sa) ha -> HQ.Eqv (eval vars tb) hb -> HQ.Eqv (eval vars (add sa tb)) (HQ.add ha hb) :=
    fun hs ht => HQ.eqv_trans (add_sound vars _ _) (HQ.add_congr hs ht)
  HQ.eqv_trans (divPos_sound vars _ HQ.pos12)
    (HQ.divPos_congr HQ.pos12
      (step (step (step (step (step (step (step (step (step (step (step (step (HQ.eqv_refl _) t0) t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) t11))

theorem compass_eig_sound (vars : PNat -> QRat) (q : QPoly4) :
    HQ.Eqv (eval vars (compass_eig q)) (HQ.compass_eig (eval vars q)) :=
  HQ.sc_congr
    (QRat.eqv_trans (QPoly.divPos_sound vars _ HQ.pos3)
      (QRat.divPos_congr HQ.pos3
        (QRat.eqv_trans (QPoly.sub_sound vars _ _)
          (QRat.sub_congr
            (QRat.eqv_trans (QPoly.mul_sound vars _ _)
              (QRat.mul_congr (QPoly.constRat_sound vars (ZInt.pos HQ.pos4) Pos.xH) (QPoly.mul_sound vars q.w q.w)))
            (normSqPoly_sound vars q)))))

end QPoly4

/-! ## 8. Reified `HQExpr` AST & Certificate Verifiers -/

def envOf : List QRat -> PNat -> QRat
  | List.nil, _ => QRat.zero
  | List.cons x _, PNat.zero => x
  | List.cons _ xs, PNat.succ k => envOf xs k

def listGetD {alpha : Type} (d : alpha) : List alpha -> PNat -> alpha
  | List.nil, _ => d
  | List.cons x _, PNat.zero => x
  | List.cons _ xs, PNat.succ k => listGetD d xs k

inductive HQExpr where
  | constZInt (n : ZInt) : HQExpr
  | varR (i : PNat) : HQExpr
  | varC (r i : PNat) : HQExpr
  | varPure (x y z : PNat) : HQExpr
  | varHQ (w x y z : PNat) : HQExpr
  | lvar (idx : PNat) : HQExpr
  | basisI : HQExpr
  | basisJ : HQExpr
  | basisK : HQExpr
  | quat (ew ex ey ez : HQExpr) : HQExpr
  | neg (a : HQExpr) : HQExpr
  | add (a b : HQExpr) : HQExpr
  | sub (a b : HQExpr) : HQExpr
  | mul (a b : HQExpr) : HQExpr
  | divPos (a : HQExpr) (d : Pos) : HQExpr
  | scaleRat (n : ZInt) (d : Pos) (a : HQExpr) : HQExpr
  | pow (a : HQExpr) (k : PNat) : HQExpr
  | conj (a : HQExpr) : HQExpr
  | re (a : HQExpr) : HQExpr
  | im (a : HQExpr) : HQExpr
  | qx (a : HQExpr) : HQExpr
  | qy (a : HQExpr) : HQExpr
  | qz (a : HQExpr) : HQExpr
  | normSq (a : HQExpr) : HQExpr
  | dot (a b : HQExpr) : HQExpr
  | cross (a b : HQExpr) : HQExpr
  | comm (a b : HQExpr) : HQExpr
  | plaquette (a b : HQExpr) : HQExpr
  | compass (a b : HQExpr) : HQExpr
  | compassEig (a : HQExpr) : HQExpr
  | letIn (val body : HQExpr) : HQExpr
  | callDef (args : List HQExpr) (body : HQExpr) : HQExpr

namespace HQExpr

mutual
def evalList (vars : PNat -> QRat) (lenv : List HQ) : List HQExpr -> List HQ
  | List.nil => List.nil
  | List.cons e es => List.cons (eval vars lenv e) (evalList vars lenv es)

def eval (vars : PNat -> QRat) (lenv : List HQ) : HQExpr -> HQ
  | HQExpr.constZInt n => HQ.ofZInt n
  | HQExpr.varR i => HQ.sc (vars i)
  | HQExpr.varC r i => HQ.mk (vars r) (vars i) QRat.zero QRat.zero
  | HQExpr.varPure x y z => HQ.mk QRat.zero (vars x) (vars y) (vars z)
  | HQExpr.varHQ w x y z => HQ.mk (vars w) (vars x) (vars y) (vars z)
  | HQExpr.lvar idx => listGetD HQ.zero lenv idx
  | HQExpr.basisI => HQ.basisI
  | HQExpr.basisJ => HQ.basisJ
  | HQExpr.basisK => HQ.basisK
  | HQExpr.quat ew ex ey ez => HQ.quat (eval vars lenv ew) (eval vars lenv ex) (eval vars lenv ey) (eval vars lenv ez)
  | HQExpr.neg a => HQ.neg (eval vars lenv a)
  | HQExpr.add a b => HQ.add (eval vars lenv a) (eval vars lenv b)
  | HQExpr.sub a b => HQ.sub (eval vars lenv a) (eval vars lenv b)
  | HQExpr.mul a b => HQ.mul (eval vars lenv a) (eval vars lenv b)
  | HQExpr.divPos a d => HQ.divPos (eval vars lenv a) d
  | HQExpr.scaleRat n d a => HQ.scaleRat n d (eval vars lenv a)
  | HQExpr.pow a k => HQ.pow (eval vars lenv a) k
  | HQExpr.conj a => HQ.conj (eval vars lenv a)
  | HQExpr.re a => HQ.re (eval vars lenv a)
  | HQExpr.im a => HQ.im (eval vars lenv a)
  | HQExpr.qx a => HQ.qx (eval vars lenv a)
  | HQExpr.qy a => HQ.qy (eval vars lenv a)
  | HQExpr.qz a => HQ.qz (eval vars lenv a)
  | HQExpr.normSq a => HQ.norm_sq (eval vars lenv a)
  | HQExpr.dot a b => HQ.dot (eval vars lenv a) (eval vars lenv b)
  | HQExpr.cross a b => HQ.cross (eval vars lenv a) (eval vars lenv b)
  | HQExpr.comm a b => HQ.comm (eval vars lenv a) (eval vars lenv b)
  | HQExpr.plaquette a b => HQ.plaquette (eval vars lenv a) (eval vars lenv b)
  | HQExpr.compass a b => HQ.compass (eval vars lenv a) (eval vars lenv b)
  | HQExpr.compassEig a => HQ.compass_eig (eval vars lenv a)
  | HQExpr.letIn val body =>
    let v := eval vars lenv val
    eval vars (List.cons v lenv) body
  | HQExpr.callDef args body =>
    eval vars (evalList vars lenv args) body
end

mutual
def normList (lenv : List QPoly4) : List HQExpr -> List QPoly4
  | List.nil => List.nil
  | List.cons e es => List.cons (norm lenv e) (normList lenv es)

def norm (lenv : List QPoly4) : HQExpr -> QPoly4
  | HQExpr.constZInt n => QPoly4.sc (QPoly.constRat n Pos.xH)
  | HQExpr.varR i => QPoly4.sc (QPoly.var i)
  | HQExpr.varC r i => QPoly4.mk (QPoly.var r) (QPoly.var i) QPoly.zero QPoly.zero
  | HQExpr.varPure x y z => QPoly4.mk QPoly.zero (QPoly.var x) (QPoly.var y) (QPoly.var z)
  | HQExpr.varHQ w x y z => QPoly4.mk (QPoly.var w) (QPoly.var x) (QPoly.var y) (QPoly.var z)
  | HQExpr.lvar idx => listGetD QPoly4.zero lenv idx
  | HQExpr.basisI => QPoly4.basisI
  | HQExpr.basisJ => QPoly4.basisJ
  | HQExpr.basisK => QPoly4.basisK
  | HQExpr.quat ew ex ey ez => QPoly4.quat (norm lenv ew) (norm lenv ex) (norm lenv ey) (norm lenv ez)
  | HQExpr.neg a => QPoly4.neg (norm lenv a)
  | HQExpr.add a b => QPoly4.add (norm lenv a) (norm lenv b)
  | HQExpr.sub a b => QPoly4.sub (norm lenv a) (norm lenv b)
  | HQExpr.mul a b => QPoly4.mul (norm lenv a) (norm lenv b)
  | HQExpr.divPos a d => QPoly4.divPos (norm lenv a) d
  | HQExpr.scaleRat n d a => QPoly4.scaleRat n d (norm lenv a)
  | HQExpr.pow a k => QPoly4.pow (norm lenv a) k
  | HQExpr.conj a => QPoly4.conj (norm lenv a)
  | HQExpr.re a => QPoly4.re (norm lenv a)
  | HQExpr.im a => QPoly4.im (norm lenv a)
  | HQExpr.qx a => QPoly4.qx (norm lenv a)
  | HQExpr.qy a => QPoly4.qy (norm lenv a)
  | HQExpr.qz a => QPoly4.qz (norm lenv a)
  | HQExpr.normSq a => QPoly4.norm_sq (norm lenv a)
  | HQExpr.dot a b => QPoly4.dot (norm lenv a) (norm lenv b)
  | HQExpr.cross a b => QPoly4.cross (norm lenv a) (norm lenv b)
  | HQExpr.comm a b => QPoly4.comm (norm lenv a) (norm lenv b)
  | HQExpr.plaquette a b => QPoly4.plaquette (norm lenv a) (norm lenv b)
  | HQExpr.compass a b => QPoly4.compass (norm lenv a) (norm lenv b)
  | HQExpr.compassEig a => QPoly4.compass_eig (norm lenv a)
  | HQExpr.letIn val body =>
    let nv := norm lenv val
    norm (List.cons nv lenv) body
  | HQExpr.callDef args body =>
    norm (normList lenv args) body
end

def EnvRel (vars : PNat -> QRat) : List QPoly4 -> List HQ -> Prop
  | List.nil, List.nil => True
  | List.cons np nps, List.cons v vs => And (HQ.Eqv (QPoly4.eval vars np) v) (EnvRel vars nps vs)
  | _, _ => False

theorem envRel_lookup (vars : PNat -> QRat) :
    forall (nps : List QPoly4) (vs : List HQ) (idx : PNat),
      EnvRel vars nps vs -> HQ.Eqv (QPoly4.eval vars (listGetD QPoly4.zero nps idx)) (listGetD HQ.zero vs idx)
  | List.nil, List.nil, _ => fun _ => HQ.eqv_refl _
  | List.cons _ _, List.cons _ _, PNat.zero => fun h => h.left
  | List.cons _ nps, List.cons _ vs, PNat.succ k => fun h => envRel_lookup vars nps vs k h.right
  | List.nil, List.cons _ _, _ => fun h => False.elim h
  | List.cons _ _, List.nil, _ => fun h => False.elim h

mutual
theorem normList_sound (vars : PNat -> QRat) :
    forall (es : List HQExpr) (nps : List QPoly4) (vs : List HQ),
      EnvRel vars nps vs -> EnvRel vars (normList nps es) (evalList vars vs es)
  | List.nil, _, _, _ => True.intro
  | List.cons e es, nps, vs, henv =>
    And.intro (norm_sound vars e nps vs henv) (normList_sound vars es nps vs henv)

theorem norm_sound (vars : PNat -> QRat) :
    forall (e : HQExpr) (nps : List QPoly4) (vs : List HQ),
      EnvRel vars nps vs -> HQ.Eqv (QPoly4.eval vars (norm nps e)) (eval vars vs e)
  | HQExpr.constZInt n, _, _, _ =>
    And.intro (QPoly.constRat_sound vars n Pos.xH)
      (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.varR i, _, _, _ =>
    And.intro (QPoly.var_sound vars i) (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.varC r i, _, _, _ =>
    And.intro (QPoly.var_sound vars r) (And.intro (QPoly.var_sound vars i) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.varPure x y z, _, _, _ =>
    And.intro (QRat.eqv_refl _) (And.intro (QPoly.var_sound vars x) (And.intro (QPoly.var_sound vars y) (QPoly.var_sound vars z)))
  | HQExpr.varHQ w x y z, _, _, _ =>
    And.intro (QPoly.var_sound vars w) (And.intro (QPoly.var_sound vars x) (And.intro (QPoly.var_sound vars y) (QPoly.var_sound vars z)))
  | HQExpr.lvar idx, nps, vs, henv => envRel_lookup vars nps vs idx henv
  | HQExpr.basisI, _, _, _ =>
    And.intro (QRat.eqv_refl _) (And.intro (QPoly.constRat_sound vars ZInt.one Pos.xH) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.basisJ, _, _, _ =>
    And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (And.intro (QPoly.constRat_sound vars ZInt.one Pos.xH) (QRat.eqv_refl _)))
  | HQExpr.basisK, _, _, _ =>
    And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QPoly.constRat_sound vars ZInt.one Pos.xH)))
  | HQExpr.quat ew ex ey ez, nps, vs, henv =>
    And.intro (norm_sound vars ew nps vs henv).left
      (And.intro (norm_sound vars ex nps vs henv).left
        (And.intro (norm_sound vars ey nps vs henv).left (norm_sound vars ez nps vs henv).left))
  | HQExpr.neg a, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.neg_sound vars _) (HQ.neg_congr (norm_sound vars a nps vs henv))
  | HQExpr.add a b, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.add_sound vars _ _)
      (HQ.add_congr (norm_sound vars a nps vs henv) (norm_sound vars b nps vs henv))
  | HQExpr.sub a b, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.sub_sound vars _ _)
      (HQ.sub_congr (norm_sound vars a nps vs henv) (norm_sound vars b nps vs henv))
  | HQExpr.mul a b, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.mul_sound vars _ _)
      (HQ.mul_congr (norm_sound vars a nps vs henv) (norm_sound vars b nps vs henv))
  | HQExpr.divPos a d, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.divPos_sound vars _ d)
      (HQ.divPos_congr d (norm_sound vars a nps vs henv))
  | HQExpr.scaleRat n d a, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.scaleRat_sound vars n d _)
      (HQ.scaleRat_congr n d (norm_sound vars a nps vs henv))
  | HQExpr.pow a k, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.pow_sound vars _ k)
      (HQ.pow_congr (norm_sound vars a nps vs henv) k)
  | HQExpr.conj a, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr (norm_sound vars a nps vs henv))
  | HQExpr.re a, nps, vs, henv =>
    And.intro (norm_sound vars a nps vs henv).left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.im a, nps, vs, henv =>
    let ha := norm_sound vars a nps vs henv
    And.intro (QRat.eqv_refl _) (And.intro ha.right.left (And.intro ha.right.right.left ha.right.right.right))
  | HQExpr.qx a, nps, vs, henv =>
    And.intro (norm_sound vars a nps vs henv).right.left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.qy a, nps, vs, henv =>
    And.intro (norm_sound vars a nps vs henv).right.right.left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.qz a, nps, vs, henv =>
    And.intro (norm_sound vars a nps vs henv).right.right.right (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.normSq a, nps, vs, henv =>
    HQ.sc_congr (QRat.eqv_trans (QPoly4.normSqPoly_sound vars _)
      (HQ.normSqScalar_congr (norm_sound vars a nps vs henv)))
  | HQExpr.dot a b, nps, vs, henv =>
    let ha := norm_sound vars a nps vs henv
    let hb := norm_sound vars b nps vs henv
    HQ.sc_congr (QRat.eqv_trans (QPoly.add_sound vars _ _)
      (QRat.add_congr
        (QRat.eqv_trans (QPoly.add_sound vars _ _)
          (QRat.add_congr
            (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.left hb.left))
            (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.left hb.right.left))))
        (QRat.eqv_trans (QPoly.add_sound vars _ _)
          (QRat.add_congr
            (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.right.left hb.right.right.left))
            (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.right.right hb.right.right.right))))))
  | HQExpr.cross a b, nps, vs, henv =>
    let ha := norm_sound vars a nps vs henv
    let hb := norm_sound vars b nps vs henv
    And.intro (QRat.eqv_refl _)
      (And.intro
        (QRat.eqv_trans (QPoly.sub_sound vars _ _)
          (QRat.sub_congr
            (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.right.left hb.right.right.right))
            (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.right.right hb.right.right.left))))
        (And.intro
          (QRat.eqv_trans (QPoly.sub_sound vars _ _)
            (QRat.sub_congr
              (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.right.right hb.right.left))
              (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.left hb.right.right.right))))
          (QRat.eqv_trans (QPoly.sub_sound vars _ _)
            (QRat.sub_congr
              (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.left hb.right.right.left))
              (QRat.eqv_trans (QPoly.mul_sound vars _ _) (QRat.mul_congr ha.right.right.left hb.right.left))))))
  | HQExpr.comm a b, nps, vs, henv =>
    let ha := norm_sound vars a nps vs henv
    let hb := norm_sound vars b nps vs henv
    HQ.eqv_trans (QPoly4.sub_sound vars _ _)
      (HQ.sub_congr
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _) (HQ.mul_congr ha hb))
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _) (HQ.mul_congr hb ha)))
  | HQExpr.plaquette a b, nps, vs, henv =>
    let ha := norm_sound vars a nps vs henv
    let hb := norm_sound vars b nps vs henv
    HQ.eqv_trans (QPoly4.mul_sound vars _ _)
      (HQ.mul_congr
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _) (HQ.mul_congr ha hb))
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _)
          (HQ.mul_congr
            (HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr ha))
            (HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr hb)))))
  | HQExpr.compass a b, nps, vs, henv =>
    let ha := norm_sound vars a nps vs henv
    let hb := norm_sound vars b nps vs henv
    have c_cg : forall {w1 w2 x1 x2 y1 y2 z1 z2 : QRat},
        QRat.Eqv w1 w2 -> QRat.Eqv x1 x2 -> QRat.Eqv y1 y2 -> QRat.Eqv z1 z2 ->
        HQ.Eqv (HQ.compassTerm w1 x1 y1 z1 (QPoly4.eval vars (norm nps b)))
               (HQ.compassTerm w2 x2 y2 z2 (eval vars vs b)) :=
      fun hw hx hy hz =>
        HQ.mul_congr (HQ.mul_congr (And.intro hw (And.intro hx (And.intro hy hz))) hb)
          (HQ.conj_congr (And.intro hw (And.intro hx (And.intro hy hz))))
    have nx := QRat.neg_congr ha.right.left
    have ny := QRat.neg_congr ha.right.right.left
    have nz := QRat.neg_congr ha.right.right.right
    HQ.eqv_trans (QPoly4.compass_sound vars _ _)
      (HQ.divPos_congr HQ.pos12
        (HQ.add_congr (HQ.add_congr (HQ.add_congr (HQ.add_congr (HQ.add_congr (HQ.add_congr
          (HQ.add_congr (HQ.add_congr (HQ.add_congr (HQ.add_congr (HQ.add_congr (HQ.add_congr
            (HQ.eqv_refl _)
            (c_cg ha.left ha.right.left ha.right.right.left ha.right.right.right))
            (c_cg ha.left ha.right.right.left ha.right.right.right ha.right.left))
            (c_cg ha.left ha.right.right.right ha.right.left ha.right.right.left))
            (c_cg ha.left ha.right.left ny nz))
            (c_cg ha.left ny nz ha.right.left))
            (c_cg ha.left nz ha.right.left ny))
            (c_cg ha.left nx ha.right.right.left nz))
            (c_cg ha.left ha.right.right.left nz nx))
            (c_cg ha.left nz nx ha.right.right.left))
            (c_cg ha.left nx ny ha.right.right.right))
            (c_cg ha.left ny ha.right.right.right nx))
            (c_cg ha.left ha.right.right.right nx ny)))
  | HQExpr.compassEig a, nps, vs, henv =>
    let ha := norm_sound vars a nps vs henv
    HQ.eqv_trans (QPoly4.compass_eig_sound vars _)
      (HQ.sc_congr (QRat.divPos_congr HQ.pos3
        (QRat.sub_congr
          (QRat.mul_congr (QRat.eqv_refl _) (QRat.mul_congr ha.left ha.left))
          (HQ.normSqScalar_congr ha))))
  | HQExpr.letIn val body, nps, vs, henv =>
    norm_sound vars body (List.cons (norm nps val) nps) (List.cons (eval vars vs val) vs)
      (And.intro (norm_sound vars val nps vs henv) henv)
  | HQExpr.callDef args body, nps, vs, henv =>
    norm_sound vars body (normList nps args) (evalList vars vs args)
      (normList_sound vars args nps vs henv)
end

end HQExpr

theorem verify_refl_hq (vars : PNat -> QRat) (lhs rhs : HQExpr)
    (h : Eq (QPoly4.eqCheck (HQExpr.norm List.nil lhs) (HQExpr.norm List.nil rhs)) Bool.true) :
    HQ.Eqv (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs) :=
  HQ.eqv_trans (HQ.eqv_symm (HQExpr.norm_sound vars lhs List.nil List.nil True.intro))
    (HQ.eqv_trans (QPoly4.eqCheck_sound vars _ _ h)
      (HQExpr.norm_sound vars rhs List.nil List.nil True.intro))

/-! ### Ring Laws on `HQ` -/

def pn0 : PNat := PNat.zero
def pn1 : PNat := PNat.succ pn0
def pn2 : PNat := PNat.succ pn1
def pn3 : PNat := PNat.succ pn2
def pn4 : PNat := PNat.succ pn3
def pn5 : PNat := PNat.succ pn4
def pn6 : PNat := PNat.succ pn5
def pn7 : PNat := PNat.succ pn6
def pn8 : PNat := PNat.succ pn7
def pn9 : PNat := PNat.succ pn8
def pn10 : PNat := PNat.succ pn9
def pn11 : PNat := PNat.succ pn10

theorem hq_add_comm (a b : HQ) : HQ.Eqv (HQ.add a b) (HQ.add b a) :=
  And.intro (QRat.add_comm a.w b.w)
    (And.intro (QRat.add_comm a.x b.x) (And.intro (QRat.add_comm a.y b.y) (QRat.add_comm a.z b.z)))

theorem hq_add_assoc (a b c : HQ) : HQ.Eqv (HQ.add (HQ.add a b) c) (HQ.add a (HQ.add b c)) :=
  And.intro (QRat.add_assoc a.w b.w c.w)
    (And.intro (QRat.add_assoc a.x b.x c.x) (And.intro (QRat.add_assoc a.y b.y c.y) (QRat.add_assoc a.z b.z c.z)))

theorem hq_zero_add (a : HQ) : HQ.Eqv (HQ.add HQ.zero a) a :=
  And.intro (QRat.zero_add a.w) (And.intro (QRat.zero_add a.x) (And.intro (QRat.zero_add a.y) (QRat.zero_add a.z)))

theorem hq_add_zero (a : HQ) : HQ.Eqv (HQ.add a HQ.zero) a :=
  And.intro (QRat.add_zero a.w) (And.intro (QRat.add_zero a.x) (And.intro (QRat.add_zero a.y) (QRat.add_zero a.z)))

theorem hq_neg_add (a b : HQ) : HQ.Eqv (HQ.neg (HQ.add a b)) (HQ.add (HQ.neg a) (HQ.neg b)) :=
  And.intro (QRat.neg_add_distrib a.w b.w)
    (And.intro (QRat.neg_add_distrib a.x b.x) (And.intro (QRat.neg_add_distrib a.y b.y) (QRat.neg_add_distrib a.z b.z)))

def hqEnv1 (a : HQ) : PNat -> QRat :=
  envOf (List.cons a.w (List.cons a.x (List.cons a.y (List.cons a.z List.nil))))

def hqEnv3 (a b c : HQ) : PNat -> QRat :=
  envOf (List.cons a.w (List.cons a.x (List.cons a.y (List.cons a.z
        (List.cons b.w (List.cons b.x (List.cons b.y (List.cons b.z
        (List.cons c.w (List.cons c.x (List.cons c.y (List.cons c.z List.nil))))))))))))

theorem hq_mul_assoc (a b c : HQ) : HQ.Eqv (HQ.mul (HQ.mul a b) c) (HQ.mul a (HQ.mul b c)) :=
  verify_refl_hq (hqEnv3 a b c)
    (HQExpr.mul (HQExpr.mul (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.varHQ pn4 pn5 pn6 pn7)) (HQExpr.varHQ pn8 pn9 pn10 pn11))
    (HQExpr.mul (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.mul (HQExpr.varHQ pn4 pn5 pn6 pn7) (HQExpr.varHQ pn8 pn9 pn10 pn11)))
    (Eq.refl Bool.true)

theorem hq_one_mul (a : HQ) : HQ.Eqv (HQ.mul HQ.one a) a :=
  verify_refl_hq (hqEnv1 a)
    (HQExpr.mul (HQExpr.constZInt ZInt.one) (HQExpr.varHQ pn0 pn1 pn2 pn3))
    (HQExpr.varHQ pn0 pn1 pn2 pn3) (Eq.refl Bool.true)

theorem hq_mul_one (a : HQ) : HQ.Eqv (HQ.mul a HQ.one) a :=
  verify_refl_hq (hqEnv1 a)
    (HQExpr.mul (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.constZInt ZInt.one))
    (HQExpr.varHQ pn0 pn1 pn2 pn3) (Eq.refl Bool.true)

theorem hq_zero_mul (a : HQ) : HQ.Eqv (HQ.mul HQ.zero a) HQ.zero :=
  verify_refl_hq (hqEnv1 a)
    (HQExpr.mul (HQExpr.constZInt ZInt.zero) (HQExpr.varHQ pn0 pn1 pn2 pn3))
    (HQExpr.constZInt ZInt.zero) (Eq.refl Bool.true)

theorem hq_mul_zero (a : HQ) : HQ.Eqv (HQ.mul a HQ.zero) HQ.zero :=
  verify_refl_hq (hqEnv1 a)
    (HQExpr.mul (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.constZInt ZInt.zero))
    (HQExpr.constZInt ZInt.zero) (Eq.refl Bool.true)

theorem hq_mul_add (a b c : HQ) : HQ.Eqv (HQ.mul a (HQ.add b c)) (HQ.add (HQ.mul a b) (HQ.mul a c)) :=
  verify_refl_hq (hqEnv3 a b c)
    (HQExpr.mul (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.add (HQExpr.varHQ pn4 pn5 pn6 pn7) (HQExpr.varHQ pn8 pn9 pn10 pn11)))
    (HQExpr.add (HQExpr.mul (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.varHQ pn4 pn5 pn6 pn7))
                (HQExpr.mul (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.varHQ pn8 pn9 pn10 pn11)))
    (Eq.refl Bool.true)

theorem hq_add_mul (a b c : HQ) : HQ.Eqv (HQ.mul (HQ.add a b) c) (HQ.add (HQ.mul a c) (HQ.mul b c)) :=
  verify_refl_hq (hqEnv3 a b c)
    (HQExpr.mul (HQExpr.add (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.varHQ pn4 pn5 pn6 pn7)) (HQExpr.varHQ pn8 pn9 pn10 pn11))
    (HQExpr.add (HQExpr.mul (HQExpr.varHQ pn0 pn1 pn2 pn3) (HQExpr.varHQ pn8 pn9 pn10 pn11))
                (HQExpr.mul (HQExpr.varHQ pn4 pn5 pn6 pn7) (HQExpr.varHQ pn8 pn9 pn10 pn11)))
    (Eq.refl Bool.true)

theorem hq_sc_comm (r : QRat) (a : HQ) : HQ.Eqv (HQ.mul (HQ.sc r) a) (HQ.mul a (HQ.sc r)) :=
  verify_refl_hq (envOf (List.cons r (List.cons a.w (List.cons a.x (List.cons a.y (List.cons a.z List.nil))))))
    (HQExpr.mul (HQExpr.varR pn0) (HQExpr.varHQ pn1 pn2 pn3 pn4))
    (HQExpr.mul (HQExpr.varHQ pn1 pn2 pn3 pn4) (HQExpr.varR pn0))
    (Eq.refl Bool.true)

theorem hq_sc_add (r s : QRat) : HQ.Eqv (HQ.add (HQ.sc r) (HQ.sc s)) (HQ.sc (QRat.add r s)) :=
  HQ.eqv_refl _

theorem hq_sc_mul (r s : QRat) : HQ.Eqv (HQ.mul (HQ.sc r) (HQ.sc s)) (HQ.sc (QRat.mul r s)) :=
  have h := verify_refl_hq (envOf (List.cons r (List.cons s List.nil)))
    (HQExpr.mul (HQExpr.varR pn0) (HQExpr.varR pn1))
    (HQExpr.quat (HQExpr.mul (HQExpr.varR pn0) (HQExpr.varR pn1))
                 (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero))
    (Eq.refl Bool.true)
  have z0 : QRat.Eqv (QRat.neg (QRat.mul QRat.zero QRat.zero)) QRat.zero := QRat.eqv_refl QRat.zero
  have hw : QRat.Eqv (HQ.mul (HQ.sc r) (HQ.sc s)).w (QRat.mul r s) :=
    QRat.eqv_trans
      (QRat.add_congr
        (QRat.eqv_trans
          (QRat.add_congr
            (QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) z0) (QRat.add_zero _))
            z0)
          (QRat.add_zero _))
        z0)
      (QRat.add_zero _)
  HQ.eqv_trans h (And.intro hw (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _))))

theorem hq_neg_eq (a : HQ) : HQ.Eqv (HQ.neg a) (HQ.mul (HQ.ofZInt ZInt.negOne) a) :=
  verify_refl_hq (hqEnv1 a)
    (HQExpr.neg (HQExpr.varHQ pn0 pn1 pn2 pn3))
    (HQExpr.mul (HQExpr.constZInt ZInt.negOne) (HQExpr.varHQ pn0 pn1 pn2 pn3))
    (Eq.refl Bool.true)

theorem hq_pow_add (q : HQ) : forall a b : PNat, HQ.Eqv (HQ.pow q (PNat.add a b)) (HQ.mul (HQ.pow q a) (HQ.pow q b))
  | PNat.zero, b =>
    Eq.subst (motive := fun k => HQ.Eqv (HQ.pow q k) (HQ.mul HQ.one (HQ.pow q b)))
      (Eq.symm (nat_zero_add b)) (HQ.eqv_symm (hq_one_mul (HQ.pow q b)))
  | PNat.succ a, b =>
    Eq.subst (motive := fun k => HQ.Eqv (HQ.pow q k) (HQ.mul (HQ.mul q (HQ.pow q a)) (HQ.pow q b)))
      (Eq.symm (nat_succ_add a b))
      (HQ.eqv_trans (HQ.mul_congr (HQ.eqv_refl q) (hq_pow_add q a b))
        (HQ.eqv_symm (hq_mul_assoc q (HQ.pow q a) (HQ.pow q b))))

/-! ### Fast Univariate Quaternionic Polynomials (`UHQExpr`) -/

inductive UHQExpr where
  | qvar : UHQExpr
  | constZInt (n : ZInt) : UHQExpr
  | neg (a : UHQExpr) : UHQExpr
  | add (a b : UHQExpr) : UHQExpr
  | sub (a b : UHQExpr) : UHQExpr
  | mul (a b : UHQExpr) : UHQExpr
  | pow (a : UHQExpr) (k : PNat) : UHQExpr
  | call1 (arg body : UHQExpr) : UHQExpr

namespace UHQExpr

def eval (q : HQ) : UHQExpr -> HQ
  | UHQExpr.qvar => q
  | UHQExpr.constZInt n => HQ.ofZInt n
  | UHQExpr.neg a => HQ.neg (eval q a)
  | UHQExpr.add a b => HQ.add (eval q a) (eval q b)
  | UHQExpr.sub a b => HQ.sub (eval q a) (eval q b)
  | UHQExpr.mul a b => HQ.mul (eval q a) (eval q b)
  | UHQExpr.pow a k => HQ.pow (eval q a) k
  | UHQExpr.call1 arg body => eval (eval q arg) body

abbrev UniPoly := List (Prod PNat ZInt)

def uniPolyBeq : UniPoly -> UniPoly -> Bool
  | List.nil, List.nil => Bool.true
  | List.cons (Prod.mk d1 c1) r1, List.cons (Prod.mk d2 c2) r2 =>
    boolAnd (boolAnd (PNat.beq d1 d2) (ZInt.beq c1 c2)) (uniPolyBeq r1 r2)
  | _, _ => Bool.false

theorem uniPolyBeq_eq : forall (pn1 pn2 : UniPoly), Eq (uniPolyBeq pn1 pn2) Bool.true -> Eq pn1 pn2
  | List.nil, List.nil, _ => Eq.refl List.nil
  | List.nil, List.cons _ _, h => False.elim (bool_false_ne_true h)
  | List.cons _ _, List.nil, h => False.elim (bool_false_ne_true h)
  | List.cons (Prod.mk d1 c1) r1, List.cons (Prod.mk d2 c2) r2, h =>
    have hdc := bool_and_left h
    congrArg2 List.cons
      (congrArg2 Prod.mk (nat_beq_eq d1 d2 (bool_and_left hdc)) (ZInt.beq_eq c1 c2 (bool_and_right hdc)))
      (uniPolyBeq_eq r1 r2 (bool_and_right h))

def evalUniTerm (q : HQ) (dc : Prod PNat ZInt) : HQ :=
  HQ.mul (HQ.ofZInt dc.snd) (HQ.pow q dc.fst)

def evalUni (q : HQ) : UniPoly -> HQ
  | List.nil => HQ.zero
  | List.cons t rest => HQ.add (evalUniTerm q t) (evalUni q rest)

def uAddStep (d1 : PNat) (c1 : ZInt) (r1 : UniPoly) (recR1 : UniPoly -> UniPoly) : UniPoly -> UniPoly
  | List.nil => List.cons (Prod.mk d1 c1) r1
  | List.cons (Prod.mk d2 c2) r2 =>
    match PNat.cmp d1 d2 with
    | Ordering.eq =>
      match ZInt.add c1 c2 with
      | ZInt.zero => recR1 r2
      | s => List.cons (Prod.mk d1 s) (recR1 r2)
    | Ordering.lt => List.cons (Prod.mk d1 c1) (recR1 (List.cons (Prod.mk d2 c2) r2))
    | Ordering.gt => List.cons (Prod.mk d2 c2) (uAddStep d1 c1 r1 recR1 r2)

def uAdd : UniPoly -> UniPoly -> UniPoly
  | List.nil, pn2 => pn2
  | List.cons (Prod.mk d1 c1) r1, pn2 => uAddStep d1 c1 r1 (uAdd r1) pn2

theorem hq_ofZInt_add (m n : ZInt) : HQ.Eqv (HQ.ofZInt (ZInt.add m n)) (HQ.add (HQ.ofZInt m) (HQ.ofZInt n)) :=
  HQ.eqv_trans (HQ.sc_congr (QRat.ofZInt_add m n)) (HQ.eqv_symm (hq_sc_add _ _))

theorem hq_ofZInt_mul (m n : ZInt) : HQ.Eqv (HQ.ofZInt (ZInt.mul m n)) (HQ.mul (HQ.ofZInt m) (HQ.ofZInt n)) :=
  HQ.eqv_trans (HQ.sc_congr (QRat.ofZInt_mul m n)) (HQ.eqv_symm (hq_sc_mul _ _))

theorem uAdd_sound (q : HQ) :
    forall (pn1 pn2 : UniPoly), HQ.Eqv (evalUni q (uAdd pn1 pn2)) (HQ.add (evalUni q pn1) (evalUni q pn2))
  | List.nil, pn2 => HQ.eqv_symm (hq_zero_add _)
  | List.cons (Prod.mk d1 c1) r1, pn2 =>
    List.rec
      (HQ.eqv_symm (hq_add_zero _))
      (fun hd2 r2 ih2 =>
        match hd2 with
        | Prod.mk d2 c2 =>
          have go : forall (c : Ordering), Eq (PNat.cmp d1 d2) c ->
              HQ.Eqv
                (evalUni q
                  (match c with
                   | Ordering.eq =>
                     match ZInt.add c1 c2 with
                     | ZInt.zero => uAdd r1 r2
                     | s => List.cons (Prod.mk d1 s) (uAdd r1 r2)
                   | Ordering.lt => List.cons (Prod.mk d1 c1) (uAdd r1 (List.cons (Prod.mk d2 c2) r2))
                   | Ordering.gt => List.cons (Prod.mk d2 c2) (uAddStep d1 c1 r1 (uAdd r1) r2)))
                (HQ.add (evalUni q (List.cons (Prod.mk d1 c1) r1))
                        (evalUni q (List.cons (Prod.mk d2 c2) r2))) :=
            fun c hc =>
              match c, hc with
              | Ordering.eq, hc =>
                have hd : Eq d1 d2 := nat_cmp_eq d1 d2 hc
                have ih1 := uAdd_sound q r1 r2
                have hcomb : HQ.Eqv (HQ.mul (HQ.ofZInt (ZInt.add c1 c2)) (HQ.pow q d1))
                                    (HQ.add (evalUniTerm q (Prod.mk d1 c1)) (evalUniTerm q (Prod.mk d1 c2))) :=
                  HQ.eqv_trans (HQ.mul_congr (hq_ofZInt_add c1 c2) (HQ.eqv_refl _)) (hq_add_mul _ _ _)
                have hrearr : HQ.Eqv
                    (HQ.add (HQ.add (evalUniTerm q (Prod.mk d1 c1)) (evalUniTerm q (Prod.mk d1 c2)))
                            (HQ.add (evalUni q r1) (evalUni q r2)))
                    (HQ.add (HQ.add (evalUniTerm q (Prod.mk d1 c1)) (evalUni q r1))
                            (HQ.add (evalUniTerm q (Prod.mk d1 c2)) (evalUni q r2))) :=
                  HQ.eqv_trans (hq_add_assoc _ _ _)
                    (HQ.eqv_symm
                      (HQ.eqv_trans (hq_add_assoc _ _ _)
                        (HQ.add_congr (HQ.eqv_refl _)
                          (HQ.eqv_trans (HQ.eqv_symm (hq_add_assoc _ _ _))
                            (HQ.eqv_trans (HQ.add_congr (hq_add_comm _ _) (HQ.eqv_refl _))
                              (hq_add_assoc _ _ _))))))
                have goS : forall (s : ZInt), Eq (ZInt.add c1 c2) s ->
                    HQ.Eqv
                      (evalUni q (match s with | ZInt.zero => uAdd r1 r2 | s => List.cons (Prod.mk d1 s) (uAdd r1 r2)))
                      (HQ.add (HQ.add (evalUniTerm q (Prod.mk d1 c1)) (evalUni q r1))
                              (HQ.add (evalUniTerm q (Prod.mk d1 c2)) (evalUni q r2))) :=
                  fun s hs =>
                    match s, hs with
                    | ZInt.zero, hs =>
                      have hz : HQ.Eqv (HQ.mul (HQ.ofZInt (ZInt.add c1 c2)) (HQ.pow q d1)) HQ.zero :=
                        Eq.subst (motive := fun z => HQ.Eqv (HQ.mul (HQ.ofZInt z) (HQ.pow q d1)) HQ.zero)
                          (Eq.symm hs) (hq_zero_mul (HQ.pow q d1))
                      have hsum0 := HQ.eqv_trans (HQ.eqv_symm hcomb) hz
                      HQ.eqv_trans ih1
                        (HQ.eqv_trans (HQ.eqv_symm (hq_zero_add _))
                          (HQ.eqv_trans (HQ.add_congr (HQ.eqv_symm hsum0) (HQ.eqv_refl _)) hrearr))
                    | ZInt.pos _, hs =>
                      have hcomb' := Eq.subst
                        (motive := fun z => HQ.Eqv (HQ.mul (HQ.ofZInt z) (HQ.pow q d1))
                                                   (HQ.add (evalUniTerm q (Prod.mk d1 c1)) (evalUniTerm q (Prod.mk d1 c2))))
                        hs hcomb
                      HQ.eqv_trans (HQ.add_congr hcomb' ih1) hrearr
                    | ZInt.neg _, hs =>
                      have hcomb' := Eq.subst
                        (motive := fun z => HQ.Eqv (HQ.mul (HQ.ofZInt z) (HQ.pow q d1))
                                                   (HQ.add (evalUniTerm q (Prod.mk d1 c1)) (evalUniTerm q (Prod.mk d1 c2))))
                        hs hcomb
                      HQ.eqv_trans (HQ.add_congr hcomb' ih1) hrearr
                Eq.subst (motive := fun dx =>
                    HQ.Eqv
                      (evalUni q (match ZInt.add c1 c2 with | ZInt.zero => uAdd r1 r2 | s => List.cons (Prod.mk d1 s) (uAdd r1 r2)))
                      (HQ.add (HQ.add (evalUniTerm q (Prod.mk d1 c1)) (evalUni q r1))
                              (HQ.add (evalUniTerm q (Prod.mk dx c2)) (evalUni q r2))))
                  hd (goS (ZInt.add c1 c2) (Eq.refl _))
              | Ordering.lt, _ =>
                have ih1 := uAdd_sound q r1 (List.cons (Prod.mk d2 c2) r2)
                HQ.eqv_trans (HQ.add_congr (HQ.eqv_refl _) ih1) (HQ.eqv_symm (hq_add_assoc _ _ _))
              | Ordering.gt, _ =>
                HQ.eqv_trans (HQ.add_congr (HQ.eqv_refl _) ih2)
                  (HQ.eqv_trans (HQ.eqv_symm (hq_add_assoc _ _ _))
                    (HQ.eqv_trans (HQ.add_congr (hq_add_comm _ _) (HQ.eqv_refl _))
                      (hq_add_assoc _ _ _)))
          go (PNat.cmp d1 d2) (Eq.refl _))
      pn2

def uNeg : UniPoly -> UniPoly
  | List.nil => List.nil
  | List.cons (Prod.mk d c) rest => List.cons (Prod.mk d (ZInt.negOp c)) (uNeg rest)

theorem uNeg_sound (q : HQ) : forall (p : UniPoly), HQ.Eqv (evalUni q (uNeg p)) (HQ.neg (evalUni q p))
  | List.nil => HQ.eqv_refl HQ.zero
  | List.cons (Prod.mk d c) rest =>
    have h1 : HQ.Eqv (HQ.ofZInt (ZInt.negOp c)) (HQ.mul (HQ.ofZInt ZInt.negOne) (HQ.ofZInt c)) :=
      Eq.subst (motive := fun z => HQ.Eqv (HQ.ofZInt z) (HQ.mul (HQ.ofZInt ZInt.negOne) (HQ.ofZInt c)))
        (ZInt.neg_one_mul c) (hq_ofZInt_mul ZInt.negOne c)
    have ht : HQ.Eqv (evalUniTerm q (Prod.mk d (ZInt.negOp c))) (HQ.neg (evalUniTerm q (Prod.mk d c))) :=
      HQ.eqv_trans (HQ.mul_congr h1 (HQ.eqv_refl _))
        (HQ.eqv_trans (hq_mul_assoc _ _ _) (HQ.eqv_symm (hq_neg_eq _)))
    HQ.eqv_trans (HQ.add_congr ht (uNeg_sound q rest)) (HQ.eqv_symm (hq_neg_add _ _))

def uMulTerm (d1 : PNat) (c1 : ZInt) : UniPoly -> UniPoly
  | List.nil => List.nil
  | List.cons (Prod.mk d2 c2) rest => List.cons (Prod.mk (PNat.add d1 d2) (ZInt.mul c1 c2)) (uMulTerm d1 c1 rest)

theorem uMulTerm_sound (q : HQ) (d1 : PNat) (c1 : ZInt) :
    forall (b : UniPoly), HQ.Eqv (evalUni q (uMulTerm d1 c1 b)) (HQ.mul (evalUniTerm q (Prod.mk d1 c1)) (evalUni q b))
  | List.nil => HQ.eqv_symm (hq_mul_zero _)
  | List.cons (Prod.mk d2 c2) rest =>
    have ih := uMulTerm_sound q d1 c1 rest
    have ht : HQ.Eqv (evalUniTerm q (Prod.mk (PNat.add d1 d2) (ZInt.mul c1 c2)))
                     (HQ.mul (evalUniTerm q (Prod.mk d1 c1)) (evalUniTerm q (Prod.mk d2 c2))) :=
      HQ.eqv_trans (HQ.mul_congr (hq_ofZInt_mul c1 c2) (hq_pow_add q d1 d2))
        (HQ.eqv_trans (hq_mul_assoc (HQ.ofZInt c1) (HQ.ofZInt c2) _)
          (HQ.eqv_symm
            (HQ.eqv_trans (hq_mul_assoc (HQ.ofZInt c1) (HQ.pow q d1) _)
              (HQ.mul_congr (HQ.eqv_refl _)
                (HQ.eqv_trans (HQ.eqv_symm (hq_mul_assoc (HQ.pow q d1) (HQ.ofZInt c2) (HQ.pow q d2)))
                  (HQ.eqv_trans (HQ.mul_congr (HQ.eqv_symm (hq_sc_comm (QRat.ofZInt c2) (HQ.pow q d1))) (HQ.eqv_refl _))
                    (hq_mul_assoc _ _ _)))))))
    HQ.eqv_trans (HQ.add_congr ht ih) (HQ.eqv_symm (hq_mul_add _ _ _))

def uMul : UniPoly -> UniPoly -> UniPoly
  | List.nil, _ => List.nil
  | List.cons (Prod.mk _ ZInt.zero) rest, b => uMul rest b
  | List.cons (Prod.mk d1 c1) rest, b => uAdd (uMulTerm d1 c1 b) (uMul rest b)

theorem uMul_sound (q : HQ) :
    forall (a b : UniPoly), HQ.Eqv (evalUni q (uMul a b)) (HQ.mul (evalUni q a) (evalUni q b))
  | List.nil, _ => HQ.eqv_symm (hq_zero_mul _)
  | List.cons (Prod.mk d1 ZInt.zero) rest, b =>
    have ih := uMul_sound q rest b
    have hz : HQ.Eqv (HQ.mul (evalUniTerm q (Prod.mk d1 ZInt.zero)) (evalUni q b)) HQ.zero :=
      HQ.eqv_trans (HQ.mul_congr (hq_zero_mul _) (HQ.eqv_refl _)) (hq_zero_mul _)
    HQ.eqv_trans ih
      (HQ.eqv_trans (HQ.eqv_symm (hq_zero_add _))
        (HQ.eqv_trans (HQ.add_congr (HQ.eqv_symm hz) (HQ.eqv_refl _))
          (HQ.eqv_symm (hq_add_mul _ _ _))))
  | List.cons (Prod.mk d1 (ZInt.pos cp)) rest, b =>
    HQ.eqv_trans (uAdd_sound q _ _)
      (HQ.eqv_trans (HQ.add_congr (uMulTerm_sound q d1 (ZInt.pos cp) b) (uMul_sound q rest b))
        (HQ.eqv_symm (hq_add_mul _ _ _)))
  | List.cons (Prod.mk d1 (ZInt.neg cp)) rest, b =>
    HQ.eqv_trans (uAdd_sound q _ _)
      (HQ.eqv_trans (HQ.add_congr (uMulTerm_sound q d1 (ZInt.neg cp) b) (uMul_sound q rest b))
        (HQ.eqv_symm (hq_add_mul _ _ _)))

def uPow (p : UniPoly) : PNat -> UniPoly
  | PNat.zero => List.cons (Prod.mk PNat.zero ZInt.one) List.nil
  | PNat.succ k => uMul p (uPow p k)

theorem uPow_sound (q : HQ) (p : UniPoly) :
    forall k : PNat, HQ.Eqv (evalUni q (uPow p k)) (HQ.pow (evalUni q p) k)
  | PNat.zero => HQ.eqv_trans (hq_add_zero _) (HQ.eqv_trans (hq_one_mul HQ.one) (HQ.eqv_refl HQ.one))
  | PNat.succ k => HQ.eqv_trans (uMul_sound q p (uPow p k)) (HQ.mul_congr (HQ.eqv_refl _) (uPow_sound q p k))

def normAux (envP : UniPoly) : UHQExpr -> UniPoly
  | UHQExpr.qvar => envP
  | UHQExpr.constZInt ZInt.zero => List.nil
  | UHQExpr.constZInt n => List.cons (Prod.mk PNat.zero n) List.nil
  | UHQExpr.neg a => uNeg (normAux envP a)
  | UHQExpr.add a b => uAdd (normAux envP a) (normAux envP b)
  | UHQExpr.sub a b => uAdd (normAux envP a) (uNeg (normAux envP b))
  | UHQExpr.mul a b => uMul (normAux envP a) (normAux envP b)
  | UHQExpr.pow a k => uPow (normAux envP a) k
  | UHQExpr.call1 arg body => normAux (normAux envP arg) body

theorem normAux_sound (q : HQ) :
    forall (e : UHQExpr) (envP : UniPoly) (vq : HQ),
      HQ.Eqv (evalUni q envP) vq -> HQ.Eqv (evalUni q (normAux envP e)) (eval vq e)
  | UHQExpr.qvar, _, _, hv => hv
  | UHQExpr.constZInt ZInt.zero, _, _, _ => HQ.eqv_refl HQ.zero
  | UHQExpr.constZInt (ZInt.pos _), _, _, _ => HQ.eqv_trans (hq_add_zero _) (hq_mul_one _)
  | UHQExpr.constZInt (ZInt.neg _), _, _, _ => HQ.eqv_trans (hq_add_zero _) (hq_mul_one _)
  | UHQExpr.neg a, envP, vq, hv =>
    HQ.eqv_trans (uNeg_sound q _) (HQ.neg_congr (normAux_sound q a envP vq hv))
  | UHQExpr.add a b, envP, vq, hv =>
    HQ.eqv_trans (uAdd_sound q _ _)
      (HQ.add_congr (normAux_sound q a envP vq hv) (normAux_sound q b envP vq hv))
  | UHQExpr.sub a b, envP, vq, hv =>
    HQ.eqv_trans (uAdd_sound q _ _)
      (HQ.add_congr (normAux_sound q a envP vq hv)
        (HQ.eqv_trans (uNeg_sound q _) (HQ.neg_congr (normAux_sound q b envP vq hv))))
  | UHQExpr.mul a b, envP, vq, hv =>
    HQ.eqv_trans (uMul_sound q _ _)
      (HQ.mul_congr (normAux_sound q a envP vq hv) (normAux_sound q b envP vq hv))
  | UHQExpr.pow a k, envP, vq, hv =>
    HQ.eqv_trans (uPow_sound q _ k) (HQ.pow_congr (normAux_sound q a envP vq hv) k)
  | UHQExpr.call1 arg body, envP, vq, hv =>
    normAux_sound q body (normAux envP arg) (eval vq arg) (normAux_sound q arg envP vq hv)

def norm (e : UHQExpr) : UniPoly := normAux (List.cons (Prod.mk pn1 ZInt.one) List.nil) e

theorem norm_sound (q : HQ) (e : UHQExpr) : HQ.Eqv (evalUni q (norm e)) (eval q e) :=
  normAux_sound q e (List.cons (Prod.mk pn1 ZInt.one) List.nil) q
    (HQ.eqv_trans (hq_add_zero _) (HQ.eqv_trans (hq_one_mul _) (hq_mul_one q)))

end UHQExpr

theorem verify_refl_uhq (q : HQ) (lhs rhs : UHQExpr)
    (h : Eq (UHQExpr.uniPolyBeq (UHQExpr.norm lhs) (UHQExpr.norm rhs)) Bool.true) :
    HQ.Eqv (UHQExpr.eval q lhs) (UHQExpr.eval q rhs) :=
  have heq : Eq (UHQExpr.norm lhs) (UHQExpr.norm rhs) := UHQExpr.uniPolyBeq_eq _ _ h
  HQ.eqv_trans (HQ.eqv_symm (UHQExpr.norm_sound q lhs))
    (Eq.subst (motive := fun x => HQ.Eqv (UHQExpr.evalUni q x) (UHQExpr.eval q rhs))
      (Eq.symm heq) (UHQExpr.norm_sound q rhs))

/-! ### Manifold Ideal, Stepped Ideal and SOS Positivstellensatz -/

def hqComp (q : HQ) : PNat -> QRat
  | PNat.zero => q.w
  | PNat.succ PNat.zero => q.x
  | PNat.succ (PNat.succ PNat.zero) => q.y
  | PNat.succ (PNat.succ (PNat.succ _)) => q.z

def qp4Comp (p : QPoly4) : PNat -> QPoly
  | PNat.zero => p.w
  | PNat.succ PNat.zero => p.x
  | PNat.succ (PNat.succ PNat.zero) => p.y
  | PNat.succ (PNat.succ (PNat.succ _)) => p.z

theorem qp4Comp_sound (vars : PNat -> QRat) (e : HQExpr) :
    forall c : PNat, QRat.Eqv (QPoly.eval vars (qp4Comp (HQExpr.norm List.nil e) c)) (hqComp (HQExpr.eval vars List.nil e) c)
  | PNat.zero => (HQExpr.norm_sound vars e List.nil List.nil True.intro).left
  | PNat.succ PNat.zero => (HQExpr.norm_sound vars e List.nil List.nil True.intro).right.left
  | PNat.succ (PNat.succ PNat.zero) => (HQExpr.norm_sound vars e List.nil List.nil True.intro).right.right.left
  | PNat.succ (PNat.succ (PNat.succ _)) => (HQExpr.norm_sound vars e List.nil List.nil True.intro).right.right.right

theorem eq_comp_zero {vars : PNat -> QRat} {lhs rhs : HQExpr} :
    forall c : PNat, HQ.Eqv (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs) ->
    QRat.Eqv (hqComp (HQExpr.eval vars List.nil (HQExpr.sub lhs rhs)) c) QRat.zero
  | PNat.zero, h => HQ.sub_w_zero h
  | PNat.succ PNat.zero, h => HQ.sub_x_zero h
  | PNat.succ (PNat.succ PNat.zero), h => HQ.sub_y_zero h
  | PNat.succ (PNat.succ (PNat.succ _)), h => HQ.sub_z_zero h

def AllEqCompZero (vars : PNat -> QRat) : List (Prod HQExpr PNat) -> Prop
  | List.nil => True
  | List.cons (Prod.mk e c) rest => And (QRat.Eqv (hqComp (HQExpr.eval vars List.nil e) c) QRat.zero) (AllEqCompZero vars rest)

def normIdealComb : List QPoly -> List (Prod HQExpr PNat) -> QPoly
  | List.nil, _ => QPoly.zero
  | _, List.nil => QPoly.zero
  | List.cons cof cs, List.cons (Prod.mk e c) es =>
    QPoly.add (QPoly.mul cof (qp4Comp (HQExpr.norm List.nil e) c)) (normIdealComb cs es)

theorem normIdealComb_zero (vars : PNat -> QRat) :
    forall (cofs : List QPoly) (eqs : List (Prod HQExpr PNat)),
      AllEqCompZero vars eqs -> QRat.Eqv (QPoly.eval vars (normIdealComb cofs eqs)) QRat.zero
  | List.nil, _, _ => QRat.eqv_refl QRat.zero
  | List.cons _ _, List.nil, _ => QRat.eqv_refl QRat.zero
  | List.cons cof cs, List.cons (Prod.mk e c) es, And.intro he0 hes =>
    have hterm : QRat.Eqv (QPoly.eval vars (QPoly.mul cof (qp4Comp (HQExpr.norm List.nil e) c))) QRat.zero :=
      QRat.eqv_trans (QPoly.mul_sound vars _ _)
        (QRat.eqv_trans
          (QRat.mul_congr (QRat.eqv_refl _) (QRat.eqv_trans (qp4Comp_sound vars e c) he0))
          (QRat.mul_zero _))
    QRat.eqv_trans (QPoly.add_sound vars _ _)
      (QRat.eqv_trans (QRat.add_congr hterm (normIdealComb_zero vars cs es hes)) (QRat.add_zero QRat.zero))

def checkIdealHQ (lhs rhs : HQExpr) (eqs : List (Prod HQExpr PNat))
    (cw cx cy cz : List QPoly) : Bool :=
  let nd := HQExpr.norm List.nil (HQExpr.sub lhs rhs)
  boolAnd (boolAnd (boolAnd (QPoly.eqCheck nd.w (normIdealComb cw eqs))
                            (QPoly.eqCheck nd.x (normIdealComb cx eqs)))
                   (QPoly.eqCheck nd.y (normIdealComb cy eqs)))
          (QPoly.eqCheck nd.z (normIdealComb cz eqs))

theorem verify_ideal_hq (vars : PNat -> QRat) (lhs rhs : HQExpr)
    (eqs : List (Prod HQExpr PNat)) (heqs : AllEqCompZero vars eqs)
    (cw cx cy cz : List QPoly)
    (hok : Eq (checkIdealHQ lhs rhs eqs cw cx cy cz) Bool.true) :
    HQ.Eqv (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs) :=
  have h123 := bool_and_left hok
  have h4 := bool_and_right hok
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  have hns := HQExpr.norm_sound vars (HQExpr.sub lhs rhs) List.nil List.nil True.intro
  have hw0 : QRat.Eqv (HQ.sub (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs)).w QRat.zero :=
    QRat.eqv_trans (QRat.eqv_symm hns.left)
      (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h1) (normIdealComb_zero vars cw eqs heqs))
  have hx0 : QRat.Eqv (HQ.sub (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs)).x QRat.zero :=
    QRat.eqv_trans (QRat.eqv_symm hns.right.left)
      (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h2) (normIdealComb_zero vars cx eqs heqs))
  have hy0 : QRat.Eqv (HQ.sub (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs)).y QRat.zero :=
    QRat.eqv_trans (QRat.eqv_symm hns.right.right.left)
      (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h3) (normIdealComb_zero vars cy eqs heqs))
  have hz0 : QRat.Eqv (HQ.sub (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs)).z QRat.zero :=
    QRat.eqv_trans (QRat.eqv_symm hns.right.right.right)
      (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h4) (normIdealComb_zero vars cz eqs heqs))
  And.intro (QRat.eqv_of_sub_eqv_zero hw0)
    (And.intro (QRat.eqv_of_sub_eqv_zero hx0)
      (And.intro (QRat.eqv_of_sub_eqv_zero hy0) (QRat.eqv_of_sub_eqv_zero hz0)))

/-! ### Stepped Manifold Ideal Normalizer (`IdealExpr`) -/

def AllQPolyZero (vars : PNat -> QRat) : List QPoly -> Prop
  | List.nil => True
  | List.cons p ps => And (QRat.Eqv (QPoly.eval vars p) QRat.zero) (AllQPolyZero vars ps)

def normQPolyComb : List QPoly -> List QPoly -> QPoly
  | List.nil, _ => QPoly.zero
  | _, List.nil => QPoly.zero
  | List.cons c cs, List.cons p ps => QPoly.add (QPoly.mul c p) (normQPolyComb cs ps)

theorem normQPolyComb_zero (vars : PNat -> QRat) :
    forall (cs ps : List QPoly), AllQPolyZero vars ps -> QRat.Eqv (QPoly.eval vars (normQPolyComb cs ps)) QRat.zero
  | List.nil, _, _ => QRat.eqv_refl QRat.zero
  | List.cons _ _, List.nil, _ => QRat.eqv_refl QRat.zero
  | List.cons c cs, List.cons p ps, And.intro hp0 hps =>
    have ht : QRat.Eqv (QPoly.eval vars (QPoly.mul c p)) QRat.zero :=
      QRat.eqv_trans (QPoly.mul_sound vars c p)
        (QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl _) hp0) (QRat.mul_zero _))
    QRat.eqv_trans (QPoly.add_sound vars _ _)
      (QRat.eqv_trans (QRat.add_congr ht (normQPolyComb_zero vars cs ps hps)) (QRat.add_zero QRat.zero))

def normEqList : List (Prod HQExpr PNat) -> List QPoly
  | List.nil => List.nil
  | List.cons (Prod.mk e c) es => List.cons (qp4Comp (HQExpr.norm List.nil e) c) (normEqList es)

theorem normEqList_zero (vars : PNat -> QRat) :
    forall (eqs : List (Prod HQExpr PNat)), AllEqCompZero vars eqs -> AllQPolyZero vars (normEqList eqs)
  | List.nil, _ => True.intro
  | List.cons (Prod.mk e c) es, And.intro he0 hes =>
    And.intro (QRat.eqv_trans (qp4Comp_sound vars e c) he0) (normEqList_zero vars es hes)

inductive IdealExpr where
  | atom (e : HQExpr) : IdealExpr
  | neg (a : IdealExpr) : IdealExpr
  | add (a b : IdealExpr) : IdealExpr
  | sub (a b : IdealExpr) : IdealExpr
  | mul (a b : IdealExpr) : IdealExpr
  | pow (a : IdealExpr) (k : PNat) : IdealExpr
  | conj (a : IdealExpr) : IdealExpr
  | re (a : IdealExpr) : IdealExpr
  | im (a : IdealExpr) : IdealExpr
  | qx (a : IdealExpr) : IdealExpr
  | qy (a : IdealExpr) : IdealExpr
  | qz (a : IdealExpr) : IdealExpr
  | normSq (a : IdealExpr) : IdealExpr
  | plaquette (a b : IdealExpr) : IdealExpr
  | reduce (child : IdealExpr) (rem : QPoly4) (cw cx cy cz : List QPoly) : IdealExpr

namespace IdealExpr

def toHQExpr : IdealExpr -> HQExpr
  | IdealExpr.atom e => e
  | IdealExpr.neg a => HQExpr.neg (toHQExpr a)
  | IdealExpr.add a b => HQExpr.add (toHQExpr a) (toHQExpr b)
  | IdealExpr.sub a b => HQExpr.sub (toHQExpr a) (toHQExpr b)
  | IdealExpr.mul a b => HQExpr.mul (toHQExpr a) (toHQExpr b)
  | IdealExpr.pow a k => HQExpr.pow (toHQExpr a) k
  | IdealExpr.conj a => HQExpr.conj (toHQExpr a)
  | IdealExpr.re a => HQExpr.re (toHQExpr a)
  | IdealExpr.im a => HQExpr.im (toHQExpr a)
  | IdealExpr.qx a => HQExpr.qx (toHQExpr a)
  | IdealExpr.qy a => HQExpr.qy (toHQExpr a)
  | IdealExpr.qz a => HQExpr.qz (toHQExpr a)
  | IdealExpr.normSq a => HQExpr.normSq (toHQExpr a)
  | IdealExpr.plaquette a b => HQExpr.plaquette (toHQExpr a) (toHQExpr b)
  | IdealExpr.reduce child _ _ _ _ _ => toHQExpr child

def evalMod (eqPolys : List QPoly) : IdealExpr -> Prod Bool QPoly4
  | IdealExpr.atom e => Prod.mk Bool.true (HQExpr.norm List.nil e)
  | IdealExpr.neg a =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.neg ra.snd)
  | IdealExpr.add a b =>
    let ra := evalMod eqPolys a
    let rb := evalMod eqPolys b
    Prod.mk (boolAnd ra.fst rb.fst) (QPoly4.add ra.snd rb.snd)
  | IdealExpr.sub a b =>
    let ra := evalMod eqPolys a
    let rb := evalMod eqPolys b
    Prod.mk (boolAnd ra.fst rb.fst) (QPoly4.sub ra.snd rb.snd)
  | IdealExpr.mul a b =>
    let ra := evalMod eqPolys a
    let rb := evalMod eqPolys b
    Prod.mk (boolAnd ra.fst rb.fst) (QPoly4.mul ra.snd rb.snd)
  | IdealExpr.pow a k =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.pow ra.snd k)
  | IdealExpr.conj a =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.conj ra.snd)
  | IdealExpr.re a =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.re ra.snd)
  | IdealExpr.im a =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.im ra.snd)
  | IdealExpr.qx a =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.qx ra.snd)
  | IdealExpr.qy a =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.qy ra.snd)
  | IdealExpr.qz a =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.qz ra.snd)
  | IdealExpr.normSq a =>
    let ra := evalMod eqPolys a
    Prod.mk ra.fst (QPoly4.norm_sq ra.snd)
  | IdealExpr.plaquette a b =>
    let ra := evalMod eqPolys a
    let rb := evalMod eqPolys b
    Prod.mk (boolAnd ra.fst rb.fst) (QPoly4.plaquette ra.snd rb.snd)
  | IdealExpr.reduce child rem cw cx cy cz =>
    let rc := evalMod eqPolys child
    let d := QPoly4.sub rc.snd rem
    let ok := boolAnd rc.fst
      (boolAnd (boolAnd (boolAnd (QPoly.eqCheck d.w (normQPolyComb cw eqPolys))
                                 (QPoly.eqCheck d.x (normQPolyComb cx eqPolys)))
                        (QPoly.eqCheck d.y (normQPolyComb cy eqPolys)))
               (QPoly.eqCheck d.z (normQPolyComb cz eqPolys)))
    Prod.mk ok rem

theorem evalMod_sound (vars : PNat -> QRat) (eqPolys : List QPoly)
    (heqs : AllQPolyZero vars eqPolys) :
    forall (ie : IdealExpr),
      Eq (evalMod eqPolys ie).fst Bool.true ->
      HQ.Eqv (QPoly4.eval vars (evalMod eqPolys ie).snd) (HQExpr.eval vars List.nil (toHQExpr ie))
  | IdealExpr.atom e, _ => HQExpr.norm_sound vars e List.nil List.nil True.intro
  | IdealExpr.neg a, h =>
    HQ.eqv_trans (QPoly4.neg_sound vars _) (HQ.neg_congr (evalMod_sound vars eqPolys heqs a h))
  | IdealExpr.add a b, h =>
    HQ.eqv_trans (QPoly4.add_sound vars _ _)
      (HQ.add_congr (evalMod_sound vars eqPolys heqs a (bool_and_left h))
                    (evalMod_sound vars eqPolys heqs b (bool_and_right h)))
  | IdealExpr.sub a b, h =>
    HQ.eqv_trans (QPoly4.sub_sound vars _ _)
      (HQ.sub_congr (evalMod_sound vars eqPolys heqs a (bool_and_left h))
                    (evalMod_sound vars eqPolys heqs b (bool_and_right h)))
  | IdealExpr.mul a b, h =>
    HQ.eqv_trans (QPoly4.mul_sound vars _ _)
      (HQ.mul_congr (evalMod_sound vars eqPolys heqs a (bool_and_left h))
                    (evalMod_sound vars eqPolys heqs b (bool_and_right h)))
  | IdealExpr.pow a k, h =>
    HQ.eqv_trans (QPoly4.pow_sound vars _ k) (HQ.pow_congr (evalMod_sound vars eqPolys heqs a h) k)
  | IdealExpr.conj a, h =>
    HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr (evalMod_sound vars eqPolys heqs a h))
  | IdealExpr.re a, h =>
    have ha := evalMod_sound vars eqPolys heqs a h
    And.intro ha.left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | IdealExpr.im a, h =>
    have ha := evalMod_sound vars eqPolys heqs a h
    And.intro (QRat.eqv_refl _) (And.intro ha.right.left (And.intro ha.right.right.left ha.right.right.right))
  | IdealExpr.qx a, h =>
    have ha := evalMod_sound vars eqPolys heqs a h
    And.intro ha.right.left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | IdealExpr.qy a, h =>
    have ha := evalMod_sound vars eqPolys heqs a h
    And.intro ha.right.right.left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | IdealExpr.qz a, h =>
    have ha := evalMod_sound vars eqPolys heqs a h
    And.intro ha.right.right.right (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | IdealExpr.normSq a, h =>
    HQ.sc_congr (QRat.eqv_trans (QPoly4.normSqPoly_sound vars _)
      (HQ.normSqScalar_congr (evalMod_sound vars eqPolys heqs a h)))
  | IdealExpr.plaquette a b, h =>
    have ha := evalMod_sound vars eqPolys heqs a (bool_and_left h)
    have hb := evalMod_sound vars eqPolys heqs b (bool_and_right h)
    HQ.eqv_trans (QPoly4.mul_sound vars _ _)
      (HQ.mul_congr
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _) (HQ.mul_congr ha hb))
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _)
          (HQ.mul_congr
            (HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr ha))
            (HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr hb)))))
  | IdealExpr.reduce child rem cw cx cy cz, h =>
    have hchild := bool_and_left h
    have hchk := bool_and_right h
    have h123 := bool_and_left hchk
    have h4 := bool_and_right hchk
    have h12 := bool_and_left h123
    have h3 := bool_and_right h123
    have h1 := bool_and_left h12
    have h2 := bool_and_right h12
    have ih := evalMod_sound vars eqPolys heqs child hchild
    have hsub := QPoly4.sub_sound vars (evalMod eqPolys child).snd rem
    have hw0 : QRat.Eqv (HQ.sub (QPoly4.eval vars (evalMod eqPolys child).snd) (QPoly4.eval vars rem)).w QRat.zero :=
      QRat.eqv_trans (QRat.eqv_symm hsub.left)
        (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h1) (normQPolyComb_zero vars cw eqPolys heqs))
    have hx0 : QRat.Eqv (HQ.sub (QPoly4.eval vars (evalMod eqPolys child).snd) (QPoly4.eval vars rem)).x QRat.zero :=
      QRat.eqv_trans (QRat.eqv_symm hsub.right.left)
        (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h2) (normQPolyComb_zero vars cx eqPolys heqs))
    have hy0 : QRat.Eqv (HQ.sub (QPoly4.eval vars (evalMod eqPolys child).snd) (QPoly4.eval vars rem)).y QRat.zero :=
      QRat.eqv_trans (QRat.eqv_symm hsub.right.right.left)
        (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h3) (normQPolyComb_zero vars cy eqPolys heqs))
    have hz0 : QRat.Eqv (HQ.sub (QPoly4.eval vars (evalMod eqPolys child).snd) (QPoly4.eval vars rem)).z QRat.zero :=
      QRat.eqv_trans (QRat.eqv_symm hsub.right.right.right)
        (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h4) (normQPolyComb_zero vars cz eqPolys heqs))
    have hpc_rem : HQ.Eqv (QPoly4.eval vars (evalMod eqPolys child).snd) (QPoly4.eval vars rem) :=
      And.intro (QRat.eqv_of_sub_eqv_zero hw0)
        (And.intro (QRat.eqv_of_sub_eqv_zero hx0)
          (And.intro (QRat.eqv_of_sub_eqv_zero hy0) (QRat.eqv_of_sub_eqv_zero hz0)))
    HQ.eqv_trans (HQ.eqv_symm hpc_rem) ih

end IdealExpr

def checkIdealSteppedPolys (ieLhs ieRhs : IdealExpr) (eqPolys : List QPoly)
    (cw cx cy cz : List QPoly) : Bool :=
  let rl := IdealExpr.evalMod eqPolys ieLhs
  let rr := IdealExpr.evalMod eqPolys ieRhs
  let d := QPoly4.sub rl.snd rr.snd
  boolAnd (boolAnd rl.fst rr.fst)
    (boolAnd (boolAnd (boolAnd (QPoly.eqCheck d.w (normQPolyComb cw eqPolys))
                               (QPoly.eqCheck d.x (normQPolyComb cx eqPolys)))
                      (QPoly.eqCheck d.y (normQPolyComb cy eqPolys)))
             (QPoly.eqCheck d.z (normQPolyComb cz eqPolys)))

def checkIdealStepped (ieLhs ieRhs : IdealExpr) (eqs : List (Prod HQExpr PNat))
    (cw cx cy cz : List QPoly) : Bool :=
  checkIdealSteppedPolys ieLhs ieRhs (normEqList eqs) cw cx cy cz

theorem verify_ideal_stepped (vars : PNat -> QRat) (ieLhs ieRhs : IdealExpr)
    (eqs : List (Prod HQExpr PNat)) (heqs : AllEqCompZero vars eqs)
    (cw cx cy cz : List QPoly)
    (hok : Eq (checkIdealStepped ieLhs ieRhs eqs cw cx cy cz) Bool.true) :
    HQ.Eqv (HQExpr.eval vars List.nil (IdealExpr.toHQExpr ieLhs))
           (HQExpr.eval vars List.nil (IdealExpr.toHQExpr ieRhs)) :=
  let eqPolys := normEqList eqs
  have heqPolys : AllQPolyZero vars eqPolys := normEqList_zero vars eqs heqs
  have hlr := bool_and_left hok
  have hchk := bool_and_right hok
  have h123 := bool_and_left hchk
  have h4 := bool_and_right hchk
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  have hl := IdealExpr.evalMod_sound vars eqPolys heqPolys ieLhs (bool_and_left hlr)
  have hr := IdealExpr.evalMod_sound vars eqPolys heqPolys ieRhs (bool_and_right hlr)
  have hsub := QPoly4.sub_sound vars (IdealExpr.evalMod eqPolys ieLhs).snd (IdealExpr.evalMod eqPolys ieRhs).snd
  have hw0 : QRat.Eqv (HQ.sub (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieLhs).snd)
                              (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieRhs).snd)).w QRat.zero :=
    QRat.eqv_trans (QRat.eqv_symm hsub.left)
      (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h1) (normQPolyComb_zero vars cw eqPolys heqPolys))
  have hx0 : QRat.Eqv (HQ.sub (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieLhs).snd)
                              (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieRhs).snd)).x QRat.zero :=
    QRat.eqv_trans (QRat.eqv_symm hsub.right.left)
      (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h2) (normQPolyComb_zero vars cx eqPolys heqPolys))
  have hy0 : QRat.Eqv (HQ.sub (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieLhs).snd)
                              (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieRhs).snd)).y QRat.zero :=
    QRat.eqv_trans (QRat.eqv_symm hsub.right.right.left)
      (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h3) (normQPolyComb_zero vars cy eqPolys heqPolys))
  have hz0 : QRat.Eqv (HQ.sub (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieLhs).snd)
                              (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieRhs).snd)).z QRat.zero :=
    QRat.eqv_trans (QRat.eqv_symm hsub.right.right.right)
      (QRat.eqv_trans (QPoly.eqCheck_sound vars _ _ h4) (normQPolyComb_zero vars cz eqPolys heqPolys))
  have hpl_pr : HQ.Eqv (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieLhs).snd)
                       (QPoly4.eval vars (IdealExpr.evalMod eqPolys ieRhs).snd) :=
    And.intro (QRat.eqv_of_sub_eqv_zero hw0)
      (And.intro (QRat.eqv_of_sub_eqv_zero hx0)
        (And.intro (QRat.eqv_of_sub_eqv_zero hy0) (QRat.eqv_of_sub_eqv_zero hz0)))
  HQ.eqv_trans (HQ.eqv_symm hl) (HQ.eqv_trans hpl_pr hr)

/-! ### SOS Positivstellensatz -/

inductive GeAtom where
  | hyp (e : HQExpr) : GeAtom
  | prod (a b : HQExpr) : GeAtom

def evalGeAtom (vars : PNat -> QRat) : GeAtom -> QRat
  | GeAtom.hyp e => (HQExpr.eval vars List.nil e).w
  | GeAtom.prod a b => QRat.mul (HQExpr.eval vars List.nil a).w (HQExpr.eval vars List.nil b).w

def normGeAtom : GeAtom -> QPoly
  | GeAtom.hyp e => (HQExpr.norm List.nil e).w
  | GeAtom.prod a b => QPoly.mul (HQExpr.norm List.nil a).w (HQExpr.norm List.nil b).w

theorem normGeAtom_sound (vars : PNat -> QRat) :
    forall (g : GeAtom), QRat.Eqv (QPoly.eval vars (normGeAtom g)) (evalGeAtom vars g)
  | GeAtom.hyp e => (HQExpr.norm_sound vars e List.nil List.nil True.intro).left
  | GeAtom.prod a b =>
    QRat.eqv_trans (QPoly.mul_sound vars _ _)
      (QRat.mul_congr (HQExpr.norm_sound vars a List.nil List.nil True.intro).left
                      (HQExpr.norm_sound vars b List.nil List.nil True.intro).left)

def AllGeZero (vars : PNat -> QRat) : List GeAtom -> Prop
  | List.nil => True
  | List.cons g gs => And (QRat.Le QRat.zero (evalGeAtom vars g)) (AllGeZero vars gs)

theorem ge_from_hq_le {vars : PNat -> QRat} {rhs lhs : HQExpr}
    (h : HQ.Le (HQExpr.eval vars List.nil rhs) (HQExpr.eval vars List.nil lhs)) :
    QRat.Le QRat.zero (evalGeAtom vars (GeAtom.hyp (HQExpr.sub lhs rhs))) :=
  QRat.sub_nonneg_of_le h

theorem ge_from_var_nonneg {vars : PNat -> QRat} (idx : PNat) (h : QRat.Le QRat.zero (vars idx)) :
    QRat.Le QRat.zero (evalGeAtom vars (GeAtom.hyp (HQExpr.varR idx))) := h

theorem allGeZero_get (vars : PNat -> QRat) :
    forall (gs : List GeAtom) (idx : PNat), AllGeZero vars gs ->
      QRat.Le QRat.zero (evalGeAtom vars (listGetD (GeAtom.hyp (HQExpr.constZInt ZInt.zero)) gs idx))
  | List.nil, _, _ => ZInt.le_refl ZInt.zero
  | List.cons _ _, PNat.zero, h => h.left
  | List.cons _ gs, PNat.succ k, h => allGeZero_get vars gs k h.right

abbrev SqCert := List (Prod ZInt (Prod Pos QPoly))
abbrev HypCert := List (Prod PNat (Prod ZInt (Prod Pos SqCert)))

def checkPosWeights : SqCert -> Bool
  | List.nil => Bool.true
  | List.cons (Prod.mk wn _) rest => boolAnd (ZInt.isPosBool wn) (checkPosWeights rest)

def normSqCert : SqCert -> QPoly
  | List.nil => QPoly.zero
  | List.cons (Prod.mk wn (Prod.mk wd sp)) rest =>
    QPoly.add (QPoly.mul (QPoly.constRat wn wd) (QPoly.mul sp sp)) (normSqCert rest)

def evalSqCert (vars : PNat -> QRat) : SqCert -> QRat
  | List.nil => QRat.zero
  | List.cons (Prod.mk wn (Prod.mk wd sp)) rest =>
    QRat.add (QRat.mul (QRat.rat wn wd) (QRat.mul (QPoly.eval vars sp) (QPoly.eval vars sp))) (evalSqCert vars rest)

theorem normSqCert_sound (vars : PNat -> QRat) :
    forall (sqs : SqCert), QRat.Eqv (QPoly.eval vars (normSqCert sqs)) (evalSqCert vars sqs)
  | List.nil => QRat.eqv_refl QRat.zero
  | List.cons (Prod.mk wn (Prod.mk wd sp)) rest =>
    QRat.eqv_trans (QPoly.add_sound vars _ _)
      (QRat.add_congr
        (QRat.eqv_trans (QPoly.mul_sound vars _ _)
          (QRat.mul_congr (QPoly.constRat_sound vars wn wd) (QPoly.mul_sound vars sp sp)))
        (normSqCert_sound vars rest))

theorem evalSqCert_nonneg (vars : PNat -> QRat) :
    forall (sqs : SqCert), Eq (checkPosWeights sqs) Bool.true -> QRat.Le QRat.zero (evalSqCert vars sqs)
  | List.nil, _ => ZInt.le_refl ZInt.zero
  | List.cons (Prod.mk wn (Prod.mk wd sp)) rest, h =>
    have hwn : ZInt.NonNeg wn := ZInt.nonneg_of_isPos (ZInt.isPos_of_bool wn (bool_and_left h))
    QRat.add_nonneg
      (QRat.mul_nonneg (QRat.rat_nonneg wd hwn) (QRat.sq_nonneg (QPoly.eval vars sp)))
      (evalSqCert_nonneg vars rest (bool_and_right h))

def checkHypCert : HypCert -> Bool
  | List.nil => Bool.true
  | List.cons (Prod.mk _ (Prod.mk cn (Prod.mk _ hsqs))) rest =>
    boolAnd (boolAnd (ZInt.isNonNegBool cn) (checkPosWeights hsqs)) (checkHypCert rest)

def normHypCert (ges : List GeAtom) : HypCert -> QPoly
  | List.nil => QPoly.zero
  | List.cons (Prod.mk hidx (Prod.mk cn (Prod.mk cd hsqs))) rest =>
    let g := normGeAtom (listGetD (GeAtom.hyp (HQExpr.constZInt ZInt.zero)) ges hidx)
    let mult := QPoly.add (QPoly.constRat cn cd) (normSqCert hsqs)
    QPoly.add (QPoly.mul g mult) (normHypCert ges rest)

theorem normHypCert_nonneg (vars : PNat -> QRat) (ges : List GeAtom) (hges : AllGeZero vars ges) :
    forall (hyps : HypCert), Eq (checkHypCert hyps) Bool.true -> QRat.Le QRat.zero (QPoly.eval vars (normHypCert ges hyps))
  | List.nil, _ => ZInt.le_refl ZInt.zero
  | List.cons (Prod.mk hidx (Prod.mk cn (Prod.mk cd hsqs))) rest, h =>
    have h12 := bool_and_left h
    have hrest_ok := bool_and_right h
    have hcn : ZInt.NonNeg cn := ZInt.isNonNeg_of_bool cn (bool_and_left h12)
    have hg_nn := allGeZero_get vars ges hidx hges
    have hmult_nn : QRat.Le QRat.zero (QRat.add (QRat.rat cn cd) (evalSqCert vars hsqs)) :=
      QRat.add_nonneg (QRat.rat_nonneg cd hcn) (evalSqCert_nonneg vars hsqs (bool_and_right h12))
    have hprod_nn := QRat.mul_nonneg hg_nn hmult_nn
    have hterm_eqv : QRat.Eqv
        (QPoly.eval vars (QPoly.mul (normGeAtom (listGetD (GeAtom.hyp (HQExpr.constZInt ZInt.zero)) ges hidx))
                                    (QPoly.add (QPoly.constRat cn cd) (normSqCert hsqs))))
        (QRat.mul (evalGeAtom vars (listGetD (GeAtom.hyp (HQExpr.constZInt ZInt.zero)) ges hidx))
                  (QRat.add (QRat.rat cn cd) (evalSqCert vars hsqs))) :=
      QRat.eqv_trans (QPoly.mul_sound vars _ _)
        (QRat.mul_congr (normGeAtom_sound vars _)
          (QRat.eqv_trans (QPoly.add_sound vars _ _)
            (QRat.add_congr (QPoly.constRat_sound vars cn cd) (normSqCert_sound vars hsqs))))
    have hterm_nn := QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm hterm_eqv) hprod_nn
    have hrest_nn := normHypCert_nonneg vars ges hges rest hrest_ok
    QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm (QPoly.add_sound vars _ _))
      (QRat.add_nonneg hterm_nn hrest_nn)

def checkSOS (lhs rhs : HQExpr) (eqs : List (Prod HQExpr PNat)) (ges : List GeAtom)
    (cofs : List QPoly) (baseSqs : SqCert) (hyps : HypCert) : Bool :=
  boolAnd (boolAnd (checkPosWeights baseSqs) (checkHypCert hyps))
    (QPoly.eqCheck (HQExpr.norm List.nil (HQExpr.sub lhs rhs)).w
      (QPoly.add (QPoly.add (normIdealComb cofs eqs) (normSqCert baseSqs)) (normHypCert ges hyps)))

theorem verify_sos_ge (vars : PNat -> QRat) (lhs rhs : HQExpr)
    (eqs : List (Prod HQExpr PNat)) (heqs : AllEqCompZero vars eqs)
    (ges : List GeAtom) (hges : AllGeZero vars ges)
    (cofs : List QPoly) (baseSqs : SqCert) (hyps : HypCert)
    (hok : Eq (checkSOS lhs rhs eqs ges cofs baseSqs hyps) Bool.true) :
    HQ.Le (HQExpr.eval vars List.nil rhs) (HQExpr.eval vars List.nil lhs) :=
  have h12 := bool_and_left hok
  have hEqOk := bool_and_right hok
  have hideal0 := normIdealComb_zero vars cofs eqs heqs
  have hbase_nn : QRat.Le QRat.zero (QPoly.eval vars (normSqCert baseSqs)) :=
    QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm (normSqCert_sound vars baseSqs))
      (evalSqCert_nonneg vars baseSqs (bool_and_left h12))
  have hhyp_nn := normHypCert_nonneg vars ges hges hyps (bool_and_right h12)
  have hsum1_eqv : QRat.Eqv (QPoly.eval vars (QPoly.add (normIdealComb cofs eqs) (normSqCert baseSqs)))
                            (QPoly.eval vars (normSqCert baseSqs)) :=
    QRat.eqv_trans (QPoly.add_sound vars (normIdealComb cofs eqs) (normSqCert baseSqs))
      (QRat.eqv_trans (QRat.add_congr hideal0 (QRat.eqv_refl _)) (QRat.zero_add _))
  have hsum1_nn := QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm hsum1_eqv) hbase_nn
  have hrhs_nn := QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm (QPoly.add_sound vars _ _))
    (QRat.add_nonneg hsum1_nn hhyp_nn)
  have hgoal_eqv : QRat.Eqv
      (QPoly.eval vars (QPoly.add (QPoly.add (normIdealComb cofs eqs) (normSqCert baseSqs)) (normHypCert ges hyps)))
      (HQ.sub (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs)).w :=
    QRat.eqv_trans (QRat.eqv_symm (QPoly.eqCheck_sound vars _ _ hEqOk))
      (HQExpr.norm_sound vars (HQExpr.sub lhs rhs) List.nil List.nil True.intro).left
  QRat.le_of_sub_nonneg (QRat.le_congr (QRat.eqv_refl _) hgoal_eqv hrhs_nn)

end NCLean

namespace N1

/-- Four rational coordinates with Hamilton multiplication. -/
abbrev HQ := NCLean.HQ

end N1

end

/-! ## Logic, categories and ω-completeness -/

noncomputable section
/-! ## Theory `FTN_Logic_And_Boundary` (Stage 0) -/

namespace FTN_Logic_And_Boundary

-- --- 1.1 Propositional Logic & Martin-Lof Identity Core ---
def Not : Type 0 -> Type 0 :=
  fun P => P -> N1.Empty

def Iff : Type 0 -> Type 0 -> Type 0 :=
  fun P Q => N1.Pair (P -> Q) (Q -> P)

-- [PROVED | CertMLTT | U(1)] iff_refl
def iff_refl : (P : Type 0) -> FTN_Logic_And_Boundary.Iff P P :=
  fun P => ⟨fun x => x, fun x => x⟩

def iff_refl_staged := N1.atStage 0 iff_refl

-- [PROVED | CertMLTT | U(1)] iff_sym
def iff_sym :
    (P : Type 0) ->
    (Q : Type 0) ->
    FTN_Logic_And_Boundary.Iff P Q ->
    FTN_Logic_And_Boundary.Iff Q P :=
  fun P Q h => ⟨N1.snd h, N1.fst h⟩

def iff_sym_staged := N1.atStage 0 iff_sym

-- [PROVED | CertMLTT | U(1)] iff_trans
def iff_trans :
    (P : Type 0) ->
    (Q : Type 0) ->
    (R : Type 0) ->
    FTN_Logic_And_Boundary.Iff P Q ->
    FTN_Logic_And_Boundary.Iff Q R ->
    FTN_Logic_And_Boundary.Iff P R :=
  fun P Q R h1 h2 => ⟨fun p => (N1.fst h2) ((N1.fst h1) p), fun r => (N1.snd h1) ((N1.snd h2) r)⟩

def iff_trans_staged := N1.atStage 0 iff_trans

-- [PROVED | CertMLTT | U(1)] eq_sym
def eq_sym : (A : Type 0) -> (x : A) -> (y : A) -> N1.Eq A x y -> N1.Eq A y x :=
  fun A x y p => N1.eq_ind A x (fun (z : A) (_ : N1.Eq A x z) => N1.Eq A z x) (@N1.Eq.refl A x) y p

def eq_sym_staged := N1.atStage 0 eq_sym

-- [PROVED | CertMLTT | U(1)] eq_trans
def eq_trans : (A : Type 0) -> (x : A) -> (y : A) -> (z : A) -> N1.Eq A x y -> N1.Eq A y z -> N1.Eq A x z :=
  fun A x y z p q => N1.eq_ind A y (fun (w : A) (_ : N1.Eq A y w) => N1.Eq A x w) p z q

def eq_trans_staged := N1.atStage 0 eq_trans

-- [PROVED | CertMLTT | U(1)] eq_cong
def eq_cong :
    (A : Type 0) ->
    (B : Type 0) ->
    (f : A -> B) ->
    (x : A) ->
    (y : A) ->
    N1.Eq A x y ->
    N1.Eq B (f x) (f y) :=
  fun A B f x y p =>
    N1.eq_ind A x (fun (z : A) (_ : N1.Eq A x z) => N1.Eq B (f x) (f z)) (@N1.Eq.refl B (f x)) y p

def eq_cong_staged := N1.atStage 0 eq_cong

-- [PROVED | CertMLTT | U(1)] transport
def transport : (A : Type 0) -> (P : A -> Type 0) -> (x : A) -> (y : A) -> N1.Eq A x y -> P x -> P y :=
  fun A P x y p px => N1.eq_ind A x (fun (z : A) (_ : N1.Eq A x z) => P z) px y p

def transport_staged := N1.atStage 0 transport

-- [PROVED | CertMLTT | U(0)] unit_eta
def unit_eta : (u : N1.Unit) -> N1.Eq N1.Unit u N1.Unit.tt :=
  fun u =>
    N1.unit_ind (fun (w : N1.Unit) => N1.Eq N1.Unit w N1.Unit.tt) u (@N1.Eq.refl N1.Unit N1.Unit.tt)

def unit_eta_staged := N1.atStage 0 unit_eta

-- [PROVED | CertMLTT | U(0)] unit_eq
def unit_eq : (u : N1.Unit) -> (v : N1.Unit) -> N1.Eq N1.Unit u v :=
  fun u v =>
    FTN_Logic_And_Boundary.eq_trans N1.Unit u N1.Unit.tt v (FTN_Logic_And_Boundary.unit_eta u)
        (FTN_Logic_And_Boundary.eq_sym N1.Unit v N1.Unit.tt (FTN_Logic_And_Boundary.unit_eta v))

def unit_eq_staged := N1.atStage 0 unit_eq

-- [PROVED | CertMLTT | U(0)] unit_ne_empty_iff
def unit_ne_empty_iff : FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Iff N1.Unit N1.Empty) :=
  fun h => (N1.fst h) N1.Unit.tt

def unit_ne_empty_iff_staged := N1.atStage 0 unit_ne_empty_iff

-- --- 1.2 Boolean Negation & Large-Elimination Discriminator (`btrue != bfalse`) ---
def bool_neg : N1.Bool -> N1.Bool :=
  fun b => N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) b N1.Bool.bfalse N1.Bool.btrue

def BoolIsTrue : N1.Bool -> Type 0 :=
  fun b => N1.bool_ind (fun (_ : N1.Bool) => Type 0) b N1.Unit N1.Empty

-- [PROVED | CertMLTT | U(0)] btrue_ne_bfalse
def btrue_ne_bfalse : FTN_Logic_And_Boundary.Not (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.bfalse) :=
  fun h =>
    FTN_Logic_And_Boundary.transport N1.Bool FTN_Logic_And_Boundary.BoolIsTrue N1.Bool.btrue N1.Bool.bfalse h
        N1.Unit.tt

def btrue_ne_bfalse_staged := N1.atStage 0 btrue_ne_bfalse

-- [PROVED | CertMLTT | U(0)] bool_neg_involution
def bool_neg_involution :
    (b : N1.Bool) ->
    N1.Eq N1.Bool (FTN_Logic_And_Boundary.bool_neg (FTN_Logic_And_Boundary.bool_neg b)) b :=
  fun b =>
    N1.bool_ind
        (fun (x : N1.Bool) => N1.Eq N1.Bool
          (FTN_Logic_And_Boundary.bool_neg (FTN_Logic_And_Boundary.bool_neg x)) x) b
        (@N1.Eq.refl N1.Bool (FTN_Logic_And_Boundary.bool_neg (FTN_Logic_And_Boundary.bool_neg N1.Bool.btrue)))
        (@N1.Eq.refl N1.Bool (FTN_Logic_And_Boundary.bool_neg (FTN_Logic_And_Boundary.bool_neg N1.Bool.bfalse)))

def bool_neg_involution_staged := N1.atStage 0 bool_neg_involution

-- [PROVED | CertMLTT | U(0)] bool_neg_no_fixpoint
def bool_neg_no_fixpoint :
    (b : N1.Bool) ->
    FTN_Logic_And_Boundary.Not (N1.Eq N1.Bool (FTN_Logic_And_Boundary.bool_neg b) b) :=
  fun b =>
    N1.bool_ind
        (fun (x : N1.Bool) => FTN_Logic_And_Boundary.Not (N1.Eq N1.Bool (FTN_Logic_And_Boundary.bool_neg x) x))
        b
        (fun
          (h : N1.Eq N1.Bool (FTN_Logic_And_Boundary.bool_neg N1.Bool.btrue) N1.Bool.btrue) =>
          FTN_Logic_And_Boundary.btrue_ne_bfalse
          (FTN_Logic_And_Boundary.eq_sym N1.Bool N1.Bool.bfalse N1.Bool.btrue h))
        FTN_Logic_And_Boundary.btrue_ne_bfalse

def bool_neg_no_fixpoint_staged := N1.atStage 0 bool_neg_no_fixpoint

-- --- 1.3 Lawvere's Fixed-Point Theorem & Cantor's Theorem ---
def Surjective : (X : Type 0) -> (Y : Type 0) -> (X -> Y) -> Type 0 :=
  fun X Y f => (y : Y) -> N1.Sig X (fun (x : X) => N1.Eq Y (f x) y)

def PointSurj : (A : Type 0) -> (B : Type 0) -> (A -> A -> B) -> Type 0 :=
  fun A B f => (h : A -> B) -> N1.Sig A (fun (a : A) => (x : A) -> N1.Eq B (f a x) (h x))

-- [PROVED | CertMLTT | U(1)] surj_to_point_surj
def surj_to_point_surj :
    (A : Type 0) ->
    (B : Type 0) ->
    (f : A -> A -> B) ->
    FTN_Logic_And_Boundary.Surjective A (A -> B) f ->
    FTN_Logic_And_Boundary.PointSurj A B f :=
  fun A B f surj h =>
    let s := (surj h);
    ⟨N1.fst s,
      fun x =>
        FTN_Logic_And_Boundary.eq_cong (A -> B) B (fun (k : A -> B) => k x) (f (N1.fst s)) h (N1.snd s)⟩

def surj_to_point_surj_staged := N1.atStage 0 surj_to_point_surj

-- [PROVED | CertMLTT | U(1)] lawvere_fixed_point_pointwise
def lawvere_fixed_point_pointwise :
    (A : Type 0) ->
    (B : Type 0) ->
    (f : A -> A -> B) ->
    FTN_Logic_And_Boundary.PointSurj A B f ->
    (g : B -> B) ->
    N1.Sig B (fun (b : B) => N1.Eq B (g b) b) :=
  fun A B f psurj g =>
    let w := (psurj (fun (x : A) => g (f x x)));
    ⟨f (N1.fst w) (N1.fst w),
      FTN_Logic_And_Boundary.eq_sym B (f (N1.fst w) (N1.fst w)) (g (f (N1.fst w) (N1.fst w)))
          ((N1.snd w) (N1.fst w))⟩

def lawvere_fixed_point_pointwise_staged := N1.atStage 0 lawvere_fixed_point_pointwise

-- [PROVED | CertMLTT | U(1)] lawvere_fixed_point
def lawvere_fixed_point :
    (A : Type 0) ->
    (B : Type 0) ->
    (f : A -> A -> B) ->
    FTN_Logic_And_Boundary.Surjective A (A -> B) f ->
    (g : B -> B) ->
    N1.Sig B (fun (b : B) => N1.Eq B (g b) b) :=
  fun A B f surj g =>
    FTN_Logic_And_Boundary.lawvere_fixed_point_pointwise A B f
        (FTN_Logic_And_Boundary.surj_to_point_surj A B f surj) g

def lawvere_fixed_point_staged := N1.atStage 0 lawvere_fixed_point

-- [PROVED | CertMLTT | U(1)] cantor_no_point_surjection
def cantor_no_point_surjection :
    (A : Type 0) ->
    (f : A -> A -> N1.Bool) ->
    FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.PointSurj A N1.Bool f) :=
  fun A f psurj =>
    let fp :=
        (FTN_Logic_And_Boundary.lawvere_fixed_point_pointwise A N1.Bool f psurj
          FTN_Logic_And_Boundary.bool_neg);
    FTN_Logic_And_Boundary.bool_neg_no_fixpoint (N1.fst fp) (N1.snd fp)

def cantor_no_point_surjection_staged := N1.atStage 0 cantor_no_point_surjection

-- [PROVED | CertMLTT | U(1)] cantor_no_surjection
def cantor_no_surjection :
    (A : Type 0) ->
    (f : A -> A -> N1.Bool) ->
    FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Surjective A (A -> N1.Bool) f) :=
  fun A f surj =>
    let fp := (FTN_Logic_And_Boundary.lawvere_fixed_point A N1.Bool f surj FTN_Logic_And_Boundary.bool_neg);
    FTN_Logic_And_Boundary.bool_neg_no_fixpoint (N1.fst fp) (N1.snd fp)

def cantor_no_surjection_staged := N1.atStage 0 cantor_no_surjection

-- [PROVED | CertMLTT | U(0)] cantor_nat_no_surjection
def cantor_nat_no_surjection :
    (f : Nat -> Nat -> N1.Bool) ->
    FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Surjective Nat (Nat -> N1.Bool) f) :=
  fun f => FTN_Logic_And_Boundary.cantor_no_surjection Nat f

def cantor_nat_no_surjection_staged := N1.atStage 0 cantor_nat_no_surjection

-- [PROVED | CertMLTT | U(1)] prop_not_no_fixpoint
-- --- 1.4 Propositional Diagonal & Russell Comprehension Boundary ---
def prop_not_no_fixpoint :
    (P : Type 0) ->
    FTN_Logic_And_Boundary.Not (FTN_Logic_And_Boundary.Iff (FTN_Logic_And_Boundary.Not P) P) :=
  fun P h =>
    let np : (FTN_Logic_And_Boundary.Not P) := ((fun (p : P) => (N1.snd h) p p));
    np ((N1.fst h) np)

def prop_not_no_fixpoint_staged := N1.atStage 0 prop_not_no_fixpoint

-- [PROVED | CertMLTT | U(1)] russell_no_naive_comprehension
def russell_no_naive_comprehension :
    (A : Type 0) ->
    (mem : A -> A -> Type 0) ->
    ((P : A -> Type 0) -> N1.Sig A (fun (r : A) => (x : A) -> FTN_Logic_And_Boundary.Iff (mem r x) (P x))) ->
    N1.Empty :=
  fun A mem comp =>
    let w := (comp (fun (x : A) => FTN_Logic_And_Boundary.Not (mem x x)));
    let m := (mem (N1.fst w) (N1.fst w));
    FTN_Logic_And_Boundary.prop_not_no_fixpoint m
        (FTN_Logic_And_Boundary.iff_sym m (FTN_Logic_And_Boundary.Not m) ((N1.snd w) (N1.fst w)))

def russell_no_naive_comprehension_staged := N1.atStage 0 russell_no_naive_comprehension

-- [PARADOX PROBE BLOCKED] girard_flat_u0 : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PARADOX PROBE BLOCKED] girard_flat_u1 : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PARADOX PROBE BLOCKED] false_bool_eq_refl : Type mismatch: refl requires convertible lhs and rhs

-- [PARADOX PROBE BLOCKED] empty_inhabited_by_tt : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PROVED | CertMLTT | U(2)] univ_u0_in_u1
def univ_u0_in_u1 : Type 1 :=
  Type 0

def univ_u0_in_u1_staged := N1.atStage 0 univ_u0_in_u1

-- [PROVED | CertMLTT | U(3)] univ_u1_in_u2
def univ_u1_in_u2 : Type 2 :=
  Type 1

def univ_u1_in_u2_staged := N1.atStage 0 univ_u1_in_u2

-- [PROVED | CertMLTT | U(3)] univ_cumul_u0_in_u2
def univ_cumul_u0_in_u2 : Type 2 :=
  @N1.ULift.{1, 2} (Type 0)

def univ_cumul_u0_in_u2_staged := N1.atStage 0 univ_cumul_u0_in_u2

end FTN_Logic_And_Boundary

/-! ## Theory `FTN_Topos_NNO_Yoneda` (Stage 1) -/

namespace FTN_Topos_NNO_Yoneda

-- [PROVED | CertReflected] reflected_lawvere from FTN_Logic_And_Boundary.lawvere_fixed_point (Stage 0 -> Stage 1)
def reflected_lawvere_staged : N1.Staged 1
    ((A : Type 0) -> (B : Type 0) -> (f : A -> A -> B) -> FTN_Logic_And_Boundary.Surjective A (A -> B) f ->
      (g : B -> B) -> N1.Sig B (fun (b : B) => N1.Eq B (g b) b)) :=
  N1.Staged.reflect (N1.NatLe.refl 1) FTN_Logic_And_Boundary.lawvere_fixed_point_staged

def reflected_lawvere : (A : Type 0) -> (B : Type 0) ->
    (f : A -> A -> B) -> FTN_Logic_And_Boundary.Surjective A (A -> B) f -> (g : B -> B) -> N1.Sig B
    (fun (b : B) => N1.Eq B (g b) b) :=
  N1.Staged.proof reflected_lawvere_staged

-- [PROVED | CertReflected] reflected_cantor from FTN_Logic_And_Boundary.cantor_no_surjection (Stage 0 -> Stage 1)
def reflected_cantor_staged : N1.Staged 1
    ((A : Type 0) -> (f : A -> A -> N1.Bool) -> FTN_Logic_And_Boundary.Not
      (FTN_Logic_And_Boundary.Surjective A (A -> N1.Bool) f)) :=
  N1.Staged.reflect (N1.NatLe.refl 1) FTN_Logic_And_Boundary.cantor_no_surjection_staged

def reflected_cantor : (A : Type 0) -> (f : A -> A -> N1.Bool) -> FTN_Logic_And_Boundary.Not
    (FTN_Logic_And_Boundary.Surjective A (A -> N1.Bool) f) :=
  N1.Staged.proof reflected_cantor_staged

-- [LOB ARROW-OF-TIME GUARD BLOCKED] lob_same_stage_blocked : stage 1 cannot reflect stage 1 (requires s < t)

-- --- 2.1 Small Categories in `U(1)` & Terminal Object Unique Up To Unique Iso ---
def SmallCat : Type 1 :=
  N1.Sig (Type 0)
      (fun (Obj : Type 0) => N1.Sig (Obj -> Obj -> Type 0)
        (fun (Hom : Obj -> Obj -> Type 0) => N1.Sig ((A : Obj) -> Hom A A)
          (fun (id : (A : Obj) -> Hom A A) => N1.Sig
            ((A : Obj) -> (B : Obj) -> (C : Obj) -> Hom B C -> Hom A B -> Hom A C)
            (fun (comp : (A : Obj) -> (B : Obj) -> (C : Obj) -> Hom B C -> Hom A B -> Hom A C) => N1.Sig
              ((A : Obj) -> (B : Obj) -> (f : Hom A B) -> N1.Eq (Hom A B) (comp A B B (id B) f) f)
              (fun
                (id_l : (A : Obj) -> (B : Obj) -> (f : Hom A B) -> N1.Eq (Hom A B) (comp A B B (id B) f) f) =>
                N1.Sig ((A : Obj) -> (B : Obj) -> (f : Hom A B) -> N1.Eq (Hom A B) (comp A A B f (id A)) f)
                (fun
                  (id_r : (A : Obj) -> (B : Obj) -> (f : Hom A B) -> N1.Eq (Hom A B) (comp A A B f (id A)) f)
                  => (A : Obj) -> (B : Obj) -> (C : Obj) -> (D : Obj) -> (h : Hom C D) -> (g : Hom B C) ->
                  (f : Hom A B) -> N1.Eq (Hom A D) (comp A B D (comp B C D h g) f)
                  (comp A C D h (comp A B C g f))))))))

def CatObj : FTN_Topos_NNO_Yoneda.SmallCat -> Type 0 :=
  fun C => N1.fst C

def CatHom :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    FTN_Topos_NNO_Yoneda.CatObj C ->
    FTN_Topos_NNO_Yoneda.CatObj C ->
    Type 0 :=
  fun C => N1.fst (N1.snd C)

def CatId :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    FTN_Topos_NNO_Yoneda.CatHom C A A :=
  fun C => N1.fst (N1.snd (N1.snd C))

def CatComp :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (D : FTN_Topos_NNO_Yoneda.CatObj C) ->
    FTN_Topos_NNO_Yoneda.CatHom C B D ->
    FTN_Topos_NNO_Yoneda.CatHom C A B ->
    FTN_Topos_NNO_Yoneda.CatHom C A D :=
  fun C => N1.fst (N1.snd (N1.snd (N1.snd C)))

def CatIdL :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (f : FTN_Topos_NNO_Yoneda.CatHom C A B) ->
    N1.Eq (FTN_Topos_NNO_Yoneda.CatHom C A B)
        (FTN_Topos_NNO_Yoneda.CatComp C A B B (FTN_Topos_NNO_Yoneda.CatId C B) f) f :=
  fun C => N1.fst (N1.snd (N1.snd (N1.snd (N1.snd C))))

def CatIdR :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (f : FTN_Topos_NNO_Yoneda.CatHom C A B) ->
    N1.Eq (FTN_Topos_NNO_Yoneda.CatHom C A B)
        (FTN_Topos_NNO_Yoneda.CatComp C A A B f (FTN_Topos_NNO_Yoneda.CatId C A)) f :=
  fun C => N1.fst (N1.snd (N1.snd (N1.snd (N1.snd (N1.snd C)))))

def CatAssoc :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (D : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (E : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (h : FTN_Topos_NNO_Yoneda.CatHom C D E) ->
    (g : FTN_Topos_NNO_Yoneda.CatHom C B D) ->
    (f : FTN_Topos_NNO_Yoneda.CatHom C A B) ->
    N1.Eq (FTN_Topos_NNO_Yoneda.CatHom C A E)
        (FTN_Topos_NNO_Yoneda.CatComp C A B E (FTN_Topos_NNO_Yoneda.CatComp C B D E h g) f)
        (FTN_Topos_NNO_Yoneda.CatComp C A D E h (FTN_Topos_NNO_Yoneda.CatComp C A B D g f)) :=
  fun C => N1.snd (N1.snd (N1.snd (N1.snd (N1.snd (N1.snd C)))))

def Iso :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    FTN_Topos_NNO_Yoneda.CatObj C ->
    FTN_Topos_NNO_Yoneda.CatObj C ->
    Type 0 :=
  fun C A B =>
    N1.Sig (FTN_Topos_NNO_Yoneda.CatHom C A B)
        (fun (to : FTN_Topos_NNO_Yoneda.CatHom C A B) => N1.Sig (FTN_Topos_NNO_Yoneda.CatHom C B A)
          (fun (v_from : FTN_Topos_NNO_Yoneda.CatHom C B A) => N1.Pair
            (N1.Eq (FTN_Topos_NNO_Yoneda.CatHom C A A) (FTN_Topos_NNO_Yoneda.CatComp C A B A v_from to)
              (FTN_Topos_NNO_Yoneda.CatId C A))
            (N1.Eq (FTN_Topos_NNO_Yoneda.CatHom C B B) (FTN_Topos_NNO_Yoneda.CatComp C B A B to v_from)
              (FTN_Topos_NNO_Yoneda.CatId C B))))

def IsTerminal : (C : FTN_Topos_NNO_Yoneda.SmallCat) -> FTN_Topos_NNO_Yoneda.CatObj C -> Type 0 :=
  fun C T =>
    N1.Sig ((X : FTN_Topos_NNO_Yoneda.CatObj C) -> FTN_Topos_NNO_Yoneda.CatHom C X T)
        (fun (bang : (X : FTN_Topos_NNO_Yoneda.CatObj C) -> FTN_Topos_NNO_Yoneda.CatHom C X T) =>
          (X : FTN_Topos_NNO_Yoneda.CatObj C) -> (f : FTN_Topos_NNO_Yoneda.CatHom C X T) -> N1.Eq
          (FTN_Topos_NNO_Yoneda.CatHom C X T) f (bang X))

-- [PROVED | CertMLTT | U(1)] terminal_iso_unique
def terminal_iso_unique :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (T1 : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (T2 : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (h1 : FTN_Topos_NNO_Yoneda.IsTerminal C T1) ->
    (h2 : FTN_Topos_NNO_Yoneda.IsTerminal C T2) ->
    N1.Sig (FTN_Topos_NNO_Yoneda.Iso C T1 T2)
        (fun (iso : FTN_Topos_NNO_Yoneda.Iso C T1 T2) => (other : FTN_Topos_NNO_Yoneda.Iso C T1 T2) -> N1.Pair
          (N1.Eq (FTN_Topos_NNO_Yoneda.CatHom C T1 T2) (N1.fst other) (N1.fst iso))
          (N1.Eq (FTN_Topos_NNO_Yoneda.CatHom C T2 T1) (N1.fst (N1.snd other)) (N1.fst (N1.snd iso)))) :=
  fun C T1 T2 h1 h2 =>
    let f := ((N1.fst h2) T1);
    let g := ((N1.fst h1) T2);
    ⟨⟨f,
        ⟨g,
          ⟨FTN_Logic_And_Boundary.eq_trans (FTN_Topos_NNO_Yoneda.CatHom C T1 T1)
              (FTN_Topos_NNO_Yoneda.CatComp C T1 T2 T1 g f) ((N1.fst h1) T1) (FTN_Topos_NNO_Yoneda.CatId C T1)
              ((N1.snd h1) T1 (FTN_Topos_NNO_Yoneda.CatComp C T1 T2 T1 g f))
              (FTN_Logic_And_Boundary.eq_sym (FTN_Topos_NNO_Yoneda.CatHom C T1 T1)
                (FTN_Topos_NNO_Yoneda.CatId C T1) ((N1.fst h1) T1)
                ((N1.snd h1) T1 (FTN_Topos_NNO_Yoneda.CatId C T1))),
            FTN_Logic_And_Boundary.eq_trans (FTN_Topos_NNO_Yoneda.CatHom C T2 T2)
                (FTN_Topos_NNO_Yoneda.CatComp C T2 T1 T2 f g) ((N1.fst h2) T2)
                (FTN_Topos_NNO_Yoneda.CatId C T2)
                ((N1.snd h2) T2 (FTN_Topos_NNO_Yoneda.CatComp C T2 T1 T2 f g))
                (FTN_Logic_And_Boundary.eq_sym (FTN_Topos_NNO_Yoneda.CatHom C T2 T2)
                  (FTN_Topos_NNO_Yoneda.CatId C T2) ((N1.fst h2) T2)
                  ((N1.snd h2) T2 (FTN_Topos_NNO_Yoneda.CatId C T2)))⟩⟩⟩,
      fun other => ⟨(N1.snd h2) T1 (N1.fst other), (N1.snd h1) T2 (N1.fst (N1.snd other))⟩⟩

def terminal_iso_unique_staged := N1.atStage 1 terminal_iso_unique

-- --- 2.2 Constructive Pullbacks, Boolean Classifier & Subobject Classifier `Omega = U(0)` ---
def PullbackObj : (A : Type 0) -> (B : Type 0) -> (D : Type 0) -> (A -> D) -> (B -> D) -> Type 0 :=
  fun A B D f g => N1.Sig A (fun (a : A) => N1.Sig B (fun (b : B) => N1.Eq D (f a) (g b)))

-- [PROVED | CertMLTT | U(1)] pullback_universal
def pullback_universal :
    (A : Type 0) ->
    (B : Type 0) ->
    (D : Type 0) ->
    (f : A -> D) ->
    (g : B -> D) ->
    (X : Type 0) ->
    (u : X -> A) ->
    (v : X -> B) ->
    (h : (x : X) -> N1.Eq D (f (u x)) (g (v x))) ->
    N1.Sig (X -> FTN_Topos_NNO_Yoneda.PullbackObj A B D f g)
        (fun (med : X -> FTN_Topos_NNO_Yoneda.PullbackObj A B D f g) => N1.Pair
          ((x : X) -> N1.Eq A (N1.fst (med x)) (u x))
          (N1.Pair ((x : X) -> N1.Eq B (N1.fst (N1.snd (med x))) (v x))
            ((m : X -> FTN_Topos_NNO_Yoneda.PullbackObj A B D f g) ->
              ((x : X) -> N1.Eq A (N1.fst (m x)) (u x)) ->
              ((x : X) -> N1.Eq B (N1.fst (N1.snd (m x))) (v x)) -> (x : X) -> N1.Pair
              (N1.Eq A (N1.fst (m x)) (N1.fst (med x)))
              (N1.Eq B (N1.fst (N1.snd (m x))) (N1.fst (N1.snd (med x))))))) :=
  fun A B D f g X u v h =>
    ⟨fun x => ⟨u x, ⟨v x, h x⟩⟩,
      ⟨fun x =>
          @N1.Eq.refl A
              (N1.fst
                ((fun (x1 : X) => @N1.Sig.mk A (fun (a : A) => N1.Sig B (fun (b : B) => N1.Eq D (f a) (g b)))
                    (u x1) (@N1.Sig.mk B (fun (b : B) => N1.Eq D (f (u x1)) (g b)) (v x1) (h x1))) x)),
        ⟨fun x =>
            @N1.Eq.refl B
                (N1.fst
                  (N1.snd
                    ((fun (x1 : X) => @N1.Sig.mk A
                        (fun (a : A) => N1.Sig B (fun (b : B) => N1.Eq D (f a) (g b))) (u x1)
                        (@N1.Sig.mk B (fun (b : B) => N1.Eq D (f (u x1)) (g b)) (v x1) (h x1))) x))),
          fun m hu hv x => ⟨hu x, hv x⟩⟩⟩⟩

def pullback_universal_staged := N1.atStage 1 pullback_universal

def true_arrow : N1.Unit -> N1.Bool :=
  fun (_ : N1.Unit) => N1.Bool.btrue

def bang_unit : (A : Type 0) -> A -> N1.Unit :=
  fun A (_ : A) => N1.Unit.tt

def SubBool : (B : Type 0) -> (B -> N1.Bool) -> Type 0 :=
  fun B chi => N1.Sig B (fun (b : B) => N1.Eq N1.Bool (chi b) N1.Bool.btrue)

def SubMed :
    (B : Type 0) ->
    (S : Type 0) ->
    (pr : S -> B) ->
    (X : Type 0) ->
    (X -> B) ->
    (X -> N1.Unit) ->
    Type 0 :=
  fun B S pr X u v =>
    N1.Sig (X -> S)
        (fun (med : X -> S) => N1.Pair ((x : X) -> N1.Eq B (pr (med x)) (u x))
          (N1.Pair ((x : X) -> N1.Eq N1.Unit (FTN_Topos_NNO_Yoneda.bang_unit S (med x)) (v x))
            ((m : X -> S) -> ((x : X) -> N1.Eq B (pr (m x)) (u x)) -> (x : X) -> N1.Eq B (pr (m x))
              (pr (med x)))))

-- [PROVED | CertMLTT | U(1)] true_bool_pullback_square
def true_bool_pullback_square :
    (B : Type 0) ->
    (chi : B -> N1.Bool) ->
    N1.Pair
        ((s : FTN_Topos_NNO_Yoneda.SubBool B chi) -> N1.Eq N1.Bool (chi (N1.fst s))
          (FTN_Topos_NNO_Yoneda.true_arrow
            (FTN_Topos_NNO_Yoneda.bang_unit (FTN_Topos_NNO_Yoneda.SubBool B chi) s)))
        ((X : Type 0) -> (u : X -> B) -> (v : X -> N1.Unit) ->
          (comm : (x : X) -> N1.Eq N1.Bool (chi (u x)) (FTN_Topos_NNO_Yoneda.true_arrow (v x))) ->
          FTN_Topos_NNO_Yoneda.SubMed B (FTN_Topos_NNO_Yoneda.SubBool B chi)
          (fun (s : FTN_Topos_NNO_Yoneda.SubBool B chi) => N1.fst s) X u v) :=
  fun B chi =>
    ⟨fun s => N1.snd s,
      fun X u v comm =>
        ⟨fun x => ⟨u x, comm x⟩,
          ⟨fun x =>
              @N1.Eq.refl B
                  ((fun (s : FTN_Topos_NNO_Yoneda.SubBool B chi) => N1.fst s)
                    ((fun (x1 : X) => @N1.Sig.mk B (fun (b : B) => N1.Eq N1.Bool (chi b) N1.Bool.btrue) (u x1)
                        (comm x1)) x)),
            ⟨fun x => FTN_Logic_And_Boundary.unit_eq N1.Unit.tt (v x), fun m hu x => hu x⟩⟩⟩⟩

def true_bool_pullback_square_staged := N1.atStage 1 true_bool_pullback_square

-- [PROVED | CertMLTT | U(0)] true_point_classified_by_id
def true_point_classified_by_id :
    FTN_Logic_And_Boundary.Iff (FTN_Topos_NNO_Yoneda.SubBool N1.Bool (fun (b : N1.Bool) => b)) N1.Unit :=
  ⟨fun (_ : FTN_Topos_NNO_Yoneda.SubBool N1.Bool (fun (b : N1.Bool) => b)) => N1.Unit.tt,
    fun (_ : N1.Unit) =>
      ⟨N1.Bool.btrue, @N1.Eq.refl N1.Bool ((fun (b : N1.Bool) => b) N1.Bool.btrue)⟩⟩

def true_point_classified_by_id_staged := N1.atStage 1 true_point_classified_by_id

def Omega : Type 1 :=
  Type 0

def omega_true : N1.Unit -> FTN_Topos_NNO_Yoneda.Omega :=
  fun (_ : N1.Unit) => N1.Unit

def Sub : (B : Type 0) -> (B -> FTN_Topos_NNO_Yoneda.Omega) -> Type 0 :=
  fun B P => N1.Sig B (fun (b : B) => P b)

-- [PROVED | CertMLTT | U(1)] omega_subobject_classifier_pullback
def omega_subobject_classifier_pullback :
    (B : Type 0) ->
    (P : B -> FTN_Topos_NNO_Yoneda.Omega) ->
    N1.Pair
        ((s : FTN_Topos_NNO_Yoneda.Sub B P) -> FTN_Logic_And_Boundary.Iff (P (N1.fst s))
          (FTN_Topos_NNO_Yoneda.omega_true (FTN_Topos_NNO_Yoneda.bang_unit (FTN_Topos_NNO_Yoneda.Sub B P) s)))
        ((X : Type 0) -> (u : X -> B) -> (v : X -> N1.Unit) ->
          (comm : (x : X) -> FTN_Topos_NNO_Yoneda.omega_true (v x) -> P (u x)) -> FTN_Topos_NNO_Yoneda.SubMed B
          (FTN_Topos_NNO_Yoneda.Sub B P) (fun (s : FTN_Topos_NNO_Yoneda.Sub B P) => N1.fst s) X u v) :=
  fun B P =>
    ⟨fun s =>
        ⟨fun (_ : P (N1.fst s)) => N1.Unit.tt,
          fun
              (_ : FTN_Topos_NNO_Yoneda.omega_true
                (FTN_Topos_NNO_Yoneda.bang_unit (FTN_Topos_NNO_Yoneda.Sub B P) s)) =>
            N1.snd s⟩,
      fun X u v comm =>
        ⟨fun x => ⟨u x, comm x N1.Unit.tt⟩,
          ⟨fun x =>
              @N1.Eq.refl B
                  ((fun (s : FTN_Topos_NNO_Yoneda.Sub B P) => N1.fst s)
                    ((fun (x1 : X) => @N1.Sig.mk B (fun (b : B) => P b) (u x1) (comm x1 N1.Unit.tt)) x)),
            ⟨fun x => FTN_Logic_And_Boundary.unit_eq N1.Unit.tt (v x), fun m hu x => hu x⟩⟩⟩⟩

def omega_subobject_classifier_pullback_staged := N1.atStage 1 omega_subobject_classifier_pullback

-- [PROVED | CertMLTT | U(1)] omega_classifier_unique_iff
def omega_classifier_unique_iff :
    (B : Type 0) ->
    (P : B -> FTN_Topos_NNO_Yoneda.Omega) ->
    (Q : B -> FTN_Topos_NNO_Yoneda.Omega) ->
    ((b : B) -> FTN_Logic_And_Boundary.Iff (P b) (Q b)) ->
    FTN_Logic_And_Boundary.Iff (FTN_Topos_NNO_Yoneda.Sub B P) (FTN_Topos_NNO_Yoneda.Sub B Q) :=
  fun B P Q eqv =>
    ⟨fun s => ⟨N1.fst s, (N1.fst (eqv (N1.fst s))) (N1.snd s)⟩,
      fun s => ⟨N1.fst s, (N1.snd (eqv (N1.fst s))) (N1.snd s)⟩⟩

def omega_classifier_unique_iff_staged := N1.atStage 1 omega_classifier_unique_iff

-- --- 2.3 Natural Numbers Object (NNO) & Constructive Lambek's Lemma (`1 + Nat ~= Nat`) ---
def nno_rec : (X : Type 0) -> X -> (X -> X) -> Nat -> X :=
  fun X z s n =>
    N1.nat_ind (fun (_ : Nat) => X) n z (fun (nk : Nat) (ih : (fun (_ : Nat) => X) nk) => s ih)

-- [PROVED | CertMLTT | U(1)] nno_universal
def nno_universal :
    (X : Type 0) ->
    (z : X) ->
    (s : X -> X) ->
    N1.Sig (Nat -> X)
        (fun (v_rec : Nat -> X) => N1.Pair (N1.Eq X (v_rec 0) z)
          (N1.Pair ((n : Nat) -> N1.Eq X (v_rec (Nat.succ n)) (s (v_rec n)))
            ((h : Nat -> X) -> N1.Eq X (h 0) z -> ((n : Nat) -> N1.Eq X (h (Nat.succ n)) (s (h n))) ->
              (n : Nat) -> N1.Eq X (h n) (v_rec n)))) :=
  fun X z s =>
    ⟨FTN_Topos_NNO_Yoneda.nno_rec X z s,
      ⟨@N1.Eq.refl X (FTN_Topos_NNO_Yoneda.nno_rec X z s 0),
        ⟨fun n => @N1.Eq.refl X (FTN_Topos_NNO_Yoneda.nno_rec X z s (Nat.succ n)),
          fun h hz hs n =>
            N1.nat_ind (fun (k : Nat) => N1.Eq X (h k) (FTN_Topos_NNO_Yoneda.nno_rec X z s k)) n hz
                (fun (k : Nat)
                  (ih : (fun (k1 : Nat) => N1.Eq X (h k1) (FTN_Topos_NNO_Yoneda.nno_rec X z s k1)) k) =>
                  FTN_Logic_And_Boundary.eq_trans X (h (Nat.succ k)) (s (h k))
                  (s (FTN_Topos_NNO_Yoneda.nno_rec X z s k)) (hs k)
                  (FTN_Logic_And_Boundary.eq_cong X X s (h k)
                    (FTN_Topos_NNO_Yoneda.nno_rec X z s k) ih))⟩⟩⟩

def nno_universal_staged := N1.atStage 1 nno_universal

def lambek_to : N1.Sum N1.Unit Nat -> Nat :=
  fun s =>
    @N1.sum_ind N1.Unit Nat (fun (_ : N1.Sum N1.Unit Nat) => Nat) s (fun (xl : N1.Unit) => 0)
        (fun (n : Nat) => Nat.succ n)

def lambek_from : Nat -> N1.Sum N1.Unit Nat :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => N1.Sum N1.Unit Nat) n (@N1.Sum.inl N1.Unit Nat N1.Unit.tt)
        (fun (k : Nat) (_ : (fun (_ : Nat) => N1.Sum N1.Unit Nat) k) => @N1.Sum.inr N1.Unit Nat k)

-- [PROVED | CertMLTT | U(0)] lambek_to_from
def lambek_to_from : (n : Nat) -> N1.Eq Nat
    (FTN_Topos_NNO_Yoneda.lambek_to (FTN_Topos_NNO_Yoneda.lambek_from n)) n :=
  fun n =>
    N1.nat_ind
        (fun (k : Nat) => N1.Eq Nat (FTN_Topos_NNO_Yoneda.lambek_to (FTN_Topos_NNO_Yoneda.lambek_from k)) k) n
        (@N1.Eq.refl Nat (FTN_Topos_NNO_Yoneda.lambek_to (FTN_Topos_NNO_Yoneda.lambek_from 0)))
        (fun (k : Nat)
          (_ :
            (fun (k1 : Nat) => N1.Eq Nat
              (FTN_Topos_NNO_Yoneda.lambek_to (FTN_Topos_NNO_Yoneda.lambek_from k1)) k1) k) => @N1.Eq.refl Nat
          (FTN_Topos_NNO_Yoneda.lambek_to (FTN_Topos_NNO_Yoneda.lambek_from (Nat.succ k))))

def lambek_to_from_staged := N1.atStage 1 lambek_to_from

-- [PROVED | CertMLTT | U(0)] lambek_from_to
def lambek_from_to :
    (s : N1.Sum N1.Unit Nat) ->
    N1.Eq (N1.Sum N1.Unit Nat) (FTN_Topos_NNO_Yoneda.lambek_from (FTN_Topos_NNO_Yoneda.lambek_to s)) s :=
  fun s =>
    @N1.sum_ind N1.Unit Nat
        (fun (x : N1.Sum N1.Unit Nat) => N1.Eq (N1.Sum N1.Unit Nat)
          (FTN_Topos_NNO_Yoneda.lambek_from (FTN_Topos_NNO_Yoneda.lambek_to x)) x) s
        (fun (u : N1.Unit) => FTN_Logic_And_Boundary.eq_cong N1.Unit (N1.Sum N1.Unit Nat)
          (fun (w : N1.Unit) => @N1.Sum.inl N1.Unit Nat w) N1.Unit.tt u
          (FTN_Logic_And_Boundary.unit_eq N1.Unit.tt u))
        (fun (n : Nat) => @N1.Eq.refl (N1.Sum N1.Unit Nat)
          (FTN_Topos_NNO_Yoneda.lambek_from (FTN_Topos_NNO_Yoneda.lambek_to (@N1.Sum.inr N1.Unit Nat n))))

def lambek_from_to_staged := N1.atStage 1 lambek_from_to

-- [PROVED | CertMLTT | U(0)] lambek_nat_iso
def lambek_nat_iso :
    N1.Sig (N1.Sum N1.Unit Nat -> Nat)
        (fun (to : N1.Sum N1.Unit Nat -> Nat) => N1.Sig (Nat -> N1.Sum N1.Unit Nat)
          (fun (v_from : Nat -> N1.Sum N1.Unit Nat) => N1.Pair ((n : Nat) -> N1.Eq Nat (to (v_from n)) n)
            ((s : N1.Sum N1.Unit Nat) -> N1.Eq (N1.Sum N1.Unit Nat) (v_from (to s)) s))) :=
  ⟨FTN_Topos_NNO_Yoneda.lambek_to,
    ⟨FTN_Topos_NNO_Yoneda.lambek_from,
      ⟨FTN_Topos_NNO_Yoneda.lambek_to_from, FTN_Topos_NNO_Yoneda.lambek_from_to⟩⟩⟩

def lambek_nat_iso_staged := N1.atStage 1 lambek_nat_iso

-- --- 2.4 Yoneda Lemma & Full-and-Faithful Yoneda Embedding ---
def CovFunctor : FTN_Topos_NNO_Yoneda.SmallCat -> Type 1 :=
  fun C =>
    N1.Sig (FTN_Topos_NNO_Yoneda.CatObj C -> Type 0)
        (fun (ObjM : FTN_Topos_NNO_Yoneda.CatObj C -> Type 0) => N1.Sig
          ((X : FTN_Topos_NNO_Yoneda.CatObj C) ->
            (Y : FTN_Topos_NNO_Yoneda.CatObj C) -> FTN_Topos_NNO_Yoneda.CatHom C X Y -> ObjM X -> ObjM Y)
          (fun
            (MapM : (X : FTN_Topos_NNO_Yoneda.CatObj C) ->
              (Y : FTN_Topos_NNO_Yoneda.CatObj C) -> FTN_Topos_NNO_Yoneda.CatHom C X Y -> ObjM X -> ObjM Y) =>
            N1.Sig
            ((X : FTN_Topos_NNO_Yoneda.CatObj C) -> (x : ObjM X) -> N1.Eq (ObjM X)
              (MapM X X (FTN_Topos_NNO_Yoneda.CatId C X) x) x)
            (fun
              (IdM : (X : FTN_Topos_NNO_Yoneda.CatObj C) -> (x : ObjM X) -> N1.Eq (ObjM X)
                (MapM X X (FTN_Topos_NNO_Yoneda.CatId C X) x) x) => (X : FTN_Topos_NNO_Yoneda.CatObj C) ->
              (Y : FTN_Topos_NNO_Yoneda.CatObj C) -> (Z : FTN_Topos_NNO_Yoneda.CatObj C) ->
              (g : FTN_Topos_NNO_Yoneda.CatHom C Y Z) -> (f : FTN_Topos_NNO_Yoneda.CatHom C X Y) ->
              (x : ObjM X) -> N1.Eq (ObjM Z) (MapM X Z (FTN_Topos_NNO_Yoneda.CatComp C X Y Z g f) x)
              (MapM Y Z g (MapM X Y f x)))))

def FObj :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    FTN_Topos_NNO_Yoneda.CovFunctor C ->
    FTN_Topos_NNO_Yoneda.CatObj C ->
    Type 0 :=
  fun C F => N1.fst F

def FMap :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    (X : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (Y : FTN_Topos_NNO_Yoneda.CatObj C) ->
    FTN_Topos_NNO_Yoneda.CatHom C X Y ->
    FTN_Topos_NNO_Yoneda.FObj C F X ->
    FTN_Topos_NNO_Yoneda.FObj C F Y :=
  fun C F => N1.fst (N1.snd F)

def FId :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    (X : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (x : FTN_Topos_NNO_Yoneda.FObj C F X) ->
    N1.Eq (FTN_Topos_NNO_Yoneda.FObj C F X)
        (FTN_Topos_NNO_Yoneda.FMap C F X X (FTN_Topos_NNO_Yoneda.CatId C X) x) x :=
  fun C F => N1.fst (N1.snd (N1.snd F))

def FComp :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    (X : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (Y : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (Z : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (g : FTN_Topos_NNO_Yoneda.CatHom C Y Z) ->
    (f : FTN_Topos_NNO_Yoneda.CatHom C X Y) ->
    (x : FTN_Topos_NNO_Yoneda.FObj C F X) ->
    N1.Eq (FTN_Topos_NNO_Yoneda.FObj C F Z)
        (FTN_Topos_NNO_Yoneda.FMap C F X Z (FTN_Topos_NNO_Yoneda.CatComp C X Y Z g f) x)
        (FTN_Topos_NNO_Yoneda.FMap C F Y Z g (FTN_Topos_NNO_Yoneda.FMap C F X Y f x)) :=
  fun C F => N1.snd (N1.snd (N1.snd F))

def HomFunctor :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    FTN_Topos_NNO_Yoneda.CatObj C ->
    FTN_Topos_NNO_Yoneda.CovFunctor C :=
  fun C A =>
    ⟨fun X => FTN_Topos_NNO_Yoneda.CatHom C A X,
      ⟨fun X Y f h => FTN_Topos_NNO_Yoneda.CatComp C A X Y f h,
        ⟨fun X h => FTN_Topos_NNO_Yoneda.CatIdL C A X h,
          fun X Y Z g f h => FTN_Topos_NNO_Yoneda.CatAssoc C A X Y Z g f h⟩⟩⟩

def NatTrans :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    FTN_Topos_NNO_Yoneda.CovFunctor C ->
    FTN_Topos_NNO_Yoneda.CovFunctor C ->
    Type 0 :=
  fun C F G =>
    N1.Sig
        ((X : FTN_Topos_NNO_Yoneda.CatObj C) -> FTN_Topos_NNO_Yoneda.FObj C F X -> FTN_Topos_NNO_Yoneda.FObj C
          G X)
        (fun
          (eta :
            (X : FTN_Topos_NNO_Yoneda.CatObj C) -> FTN_Topos_NNO_Yoneda.FObj C F X -> FTN_Topos_NNO_Yoneda.FObj
            C G X) => (X : FTN_Topos_NNO_Yoneda.CatObj C) -> (Y : FTN_Topos_NNO_Yoneda.CatObj C) ->
          (f : FTN_Topos_NNO_Yoneda.CatHom C X Y) -> (x : FTN_Topos_NNO_Yoneda.FObj C F X) -> N1.Eq
          (FTN_Topos_NNO_Yoneda.FObj C G Y) (eta Y (FTN_Topos_NNO_Yoneda.FMap C F X Y f x))
          (FTN_Topos_NNO_Yoneda.FMap C G X Y f (eta X x)))

def NatEq :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    (G : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    FTN_Topos_NNO_Yoneda.NatTrans C F G ->
    FTN_Topos_NNO_Yoneda.NatTrans C F G ->
    Type 0 :=
  fun C F G a b =>
    (X : FTN_Topos_NNO_Yoneda.CatObj C) -> (x : FTN_Topos_NNO_Yoneda.FObj C F X) -> N1.Eq
        (FTN_Topos_NNO_Yoneda.FObj C G X) ((N1.fst a) X x) ((N1.fst b) X x)

def nat_id :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    FTN_Topos_NNO_Yoneda.NatTrans C F F :=
  fun C F =>
    ⟨fun X x => x,
      fun X Y f x =>
        @N1.Eq.refl (FTN_Topos_NNO_Yoneda.FObj C F Y)
            ((fun (X1 : FTN_Topos_NNO_Yoneda.CatObj C) (x1 : FTN_Topos_NNO_Yoneda.FObj C F X1) => x1) Y
              (FTN_Topos_NNO_Yoneda.FMap C F X Y f x))⟩

def nat_comp :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    (G : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    (H : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    FTN_Topos_NNO_Yoneda.NatTrans C G H ->
    FTN_Topos_NNO_Yoneda.NatTrans C F G ->
    FTN_Topos_NNO_Yoneda.NatTrans C F H :=
  fun C F G H beta alpha =>
    ⟨fun X x => (N1.fst beta) X ((N1.fst alpha) X x),
      fun X Y f x =>
        FTN_Logic_And_Boundary.eq_trans (FTN_Topos_NNO_Yoneda.FObj C H Y)
            ((N1.fst beta) Y ((N1.fst alpha) Y (FTN_Topos_NNO_Yoneda.FMap C F X Y f x)))
            ((N1.fst beta) Y (FTN_Topos_NNO_Yoneda.FMap C G X Y f ((N1.fst alpha) X x)))
            (FTN_Topos_NNO_Yoneda.FMap C H X Y f ((N1.fst beta) X ((N1.fst alpha) X x)))
            (FTN_Logic_And_Boundary.eq_cong (FTN_Topos_NNO_Yoneda.FObj C G Y) (FTN_Topos_NNO_Yoneda.FObj C H Y)
              ((N1.fst beta) Y) ((N1.fst alpha) Y (FTN_Topos_NNO_Yoneda.FMap C F X Y f x))
              (FTN_Topos_NNO_Yoneda.FMap C G X Y f ((N1.fst alpha) X x)) ((N1.snd alpha) X Y f x))
            ((N1.snd beta) X Y f ((N1.fst alpha) X x))⟩

def yoneda_to :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    FTN_Topos_NNO_Yoneda.NatTrans C (FTN_Topos_NNO_Yoneda.HomFunctor C A) F ->
    FTN_Topos_NNO_Yoneda.FObj C F A :=
  fun C A F alpha => (N1.fst alpha) A (FTN_Topos_NNO_Yoneda.CatId C A)

def yoneda_from :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    FTN_Topos_NNO_Yoneda.FObj C F A ->
    FTN_Topos_NNO_Yoneda.NatTrans C (FTN_Topos_NNO_Yoneda.HomFunctor C A) F :=
  fun C A F u =>
    ⟨fun X h => FTN_Topos_NNO_Yoneda.FMap C F A X h u,
      fun X Y f h => FTN_Topos_NNO_Yoneda.FComp C F A X Y f h u⟩

-- [PROVED | CertMLTT | U(1)] yoneda_to_from
def yoneda_to_from :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    (u : FTN_Topos_NNO_Yoneda.FObj C F A) ->
    N1.Eq (FTN_Topos_NNO_Yoneda.FObj C F A)
        (FTN_Topos_NNO_Yoneda.yoneda_to C A F (FTN_Topos_NNO_Yoneda.yoneda_from C A F u)) u :=
  fun C A F u => FTN_Topos_NNO_Yoneda.FId C F A u

def yoneda_to_from_staged := N1.atStage 1 yoneda_to_from

-- [PROVED | CertMLTT | U(1)] yoneda_from_to
def yoneda_from_to :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    (alpha : FTN_Topos_NNO_Yoneda.NatTrans C (FTN_Topos_NNO_Yoneda.HomFunctor C A) F) ->
    FTN_Topos_NNO_Yoneda.NatEq C (FTN_Topos_NNO_Yoneda.HomFunctor C A) F
        (FTN_Topos_NNO_Yoneda.yoneda_from C A F (FTN_Topos_NNO_Yoneda.yoneda_to C A F alpha)) alpha :=
  fun C A F alpha X h =>
    FTN_Logic_And_Boundary.eq_trans (FTN_Topos_NNO_Yoneda.FObj C F X)
        (FTN_Topos_NNO_Yoneda.FMap C F A X h ((N1.fst alpha) A (FTN_Topos_NNO_Yoneda.CatId C A)))
        ((N1.fst alpha) X (FTN_Topos_NNO_Yoneda.CatComp C A A X h (FTN_Topos_NNO_Yoneda.CatId C A)))
        ((N1.fst alpha) X h)
        (FTN_Logic_And_Boundary.eq_sym (FTN_Topos_NNO_Yoneda.FObj C F X)
          ((N1.fst alpha) X (FTN_Topos_NNO_Yoneda.CatComp C A A X h (FTN_Topos_NNO_Yoneda.CatId C A)))
          (FTN_Topos_NNO_Yoneda.FMap C F A X h ((N1.fst alpha) A (FTN_Topos_NNO_Yoneda.CatId C A)))
          ((N1.snd alpha) A X h (FTN_Topos_NNO_Yoneda.CatId C A)))
        (FTN_Logic_And_Boundary.eq_cong (FTN_Topos_NNO_Yoneda.CatHom C A X) (FTN_Topos_NNO_Yoneda.FObj C F X)
          ((N1.fst alpha) X) (FTN_Topos_NNO_Yoneda.CatComp C A A X h (FTN_Topos_NNO_Yoneda.CatId C A)) h
          (FTN_Topos_NNO_Yoneda.CatIdR C A X h))

def yoneda_from_to_staged := N1.atStage 1 yoneda_from_to

def YonedaIso :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    Type 0 :=
  fun C A F =>
    N1.Sig
        (FTN_Topos_NNO_Yoneda.NatTrans C
          (FTN_Topos_NNO_Yoneda.HomFunctor C A) F -> FTN_Topos_NNO_Yoneda.FObj C F A)
        (fun
          (to : FTN_Topos_NNO_Yoneda.NatTrans C
            (FTN_Topos_NNO_Yoneda.HomFunctor C A) F -> FTN_Topos_NNO_Yoneda.FObj C F A) => N1.Sig
          (FTN_Topos_NNO_Yoneda.FObj C F A -> FTN_Topos_NNO_Yoneda.NatTrans C
            (FTN_Topos_NNO_Yoneda.HomFunctor C A) F)
          (fun
            (v_from : FTN_Topos_NNO_Yoneda.FObj C F A -> FTN_Topos_NNO_Yoneda.NatTrans C
              (FTN_Topos_NNO_Yoneda.HomFunctor C A) F) => N1.Pair
            ((u : FTN_Topos_NNO_Yoneda.FObj C F A) -> N1.Eq (FTN_Topos_NNO_Yoneda.FObj C F A)
              (to (v_from u)) u)
            ((alpha : FTN_Topos_NNO_Yoneda.NatTrans C (FTN_Topos_NNO_Yoneda.HomFunctor C A) F) ->
              FTN_Topos_NNO_Yoneda.NatEq C (FTN_Topos_NNO_Yoneda.HomFunctor C A) F (v_from (to alpha)) alpha)))

-- [PROVED | CertMLTT | U(1)] yoneda_lemma
def yoneda_lemma :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (F : FTN_Topos_NNO_Yoneda.CovFunctor C) ->
    FTN_Topos_NNO_Yoneda.YonedaIso C A F :=
  fun C A F =>
    ⟨FTN_Topos_NNO_Yoneda.yoneda_to C A F,
      ⟨FTN_Topos_NNO_Yoneda.yoneda_from C A F,
        ⟨FTN_Topos_NNO_Yoneda.yoneda_to_from C A F, FTN_Topos_NNO_Yoneda.yoneda_from_to C A F⟩⟩⟩

def yoneda_lemma_staged := N1.atStage 1 yoneda_lemma

def yoneda_map :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    FTN_Topos_NNO_Yoneda.CatHom C B A ->
    FTN_Topos_NNO_Yoneda.NatTrans C (FTN_Topos_NNO_Yoneda.HomFunctor C A)
        (FTN_Topos_NNO_Yoneda.HomFunctor C B) :=
  fun C A B f => FTN_Topos_NNO_Yoneda.yoneda_from C A (FTN_Topos_NNO_Yoneda.HomFunctor C B) f

-- [PROVED | CertMLTT | U(1)] yoneda_preserves_id
def yoneda_preserves_id :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    FTN_Topos_NNO_Yoneda.NatEq C (FTN_Topos_NNO_Yoneda.HomFunctor C A) (FTN_Topos_NNO_Yoneda.HomFunctor C A)
        (FTN_Topos_NNO_Yoneda.yoneda_map C A A (FTN_Topos_NNO_Yoneda.CatId C A))
        (FTN_Topos_NNO_Yoneda.nat_id C (FTN_Topos_NNO_Yoneda.HomFunctor C A)) :=
  fun C A X h => FTN_Topos_NNO_Yoneda.CatIdR C A X h

def yoneda_preserves_id_staged := N1.atStage 1 yoneda_preserves_id

-- [PROVED | CertMLTT | U(1)] yoneda_preserves_comp
def yoneda_preserves_comp :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (D : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (g : FTN_Topos_NNO_Yoneda.CatHom C D B) ->
    (f : FTN_Topos_NNO_Yoneda.CatHom C B A) ->
    FTN_Topos_NNO_Yoneda.NatEq C (FTN_Topos_NNO_Yoneda.HomFunctor C A) (FTN_Topos_NNO_Yoneda.HomFunctor C D)
        (FTN_Topos_NNO_Yoneda.yoneda_map C A D (FTN_Topos_NNO_Yoneda.CatComp C D B A f g))
        (FTN_Topos_NNO_Yoneda.nat_comp C (FTN_Topos_NNO_Yoneda.HomFunctor C A)
          (FTN_Topos_NNO_Yoneda.HomFunctor C B) (FTN_Topos_NNO_Yoneda.HomFunctor C D)
          (FTN_Topos_NNO_Yoneda.yoneda_map C B D g) (FTN_Topos_NNO_Yoneda.yoneda_map C A B f)) :=
  fun C A B D g f X h =>
    FTN_Logic_And_Boundary.eq_sym (FTN_Topos_NNO_Yoneda.CatHom C D X)
        (FTN_Topos_NNO_Yoneda.CatComp C D B X (FTN_Topos_NNO_Yoneda.CatComp C B A X h f) g)
        (FTN_Topos_NNO_Yoneda.CatComp C D A X h (FTN_Topos_NNO_Yoneda.CatComp C D B A f g))
        (FTN_Topos_NNO_Yoneda.CatAssoc C D B A X h f g)

def yoneda_preserves_comp_staged := N1.atStage 1 yoneda_preserves_comp

-- [PROVED | CertMLTT | U(1)] yoneda_faithful
def yoneda_faithful :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (f : FTN_Topos_NNO_Yoneda.CatHom C B A) ->
    (g : FTN_Topos_NNO_Yoneda.CatHom C B A) ->
    FTN_Topos_NNO_Yoneda.NatEq C (FTN_Topos_NNO_Yoneda.HomFunctor C A) (FTN_Topos_NNO_Yoneda.HomFunctor C B)
        (FTN_Topos_NNO_Yoneda.yoneda_map C A B f) (FTN_Topos_NNO_Yoneda.yoneda_map C A B g) ->
    N1.Eq (FTN_Topos_NNO_Yoneda.CatHom C B A) f g :=
  fun C A B f g heq =>
    FTN_Logic_And_Boundary.eq_trans (FTN_Topos_NNO_Yoneda.CatHom C B A) f
        (FTN_Topos_NNO_Yoneda.CatComp C B A A (FTN_Topos_NNO_Yoneda.CatId C A) f) g
        (FTN_Logic_And_Boundary.eq_sym (FTN_Topos_NNO_Yoneda.CatHom C B A)
          (FTN_Topos_NNO_Yoneda.CatComp C B A A (FTN_Topos_NNO_Yoneda.CatId C A) f) f
          (FTN_Topos_NNO_Yoneda.CatIdL C B A f))
        (FTN_Logic_And_Boundary.eq_trans (FTN_Topos_NNO_Yoneda.CatHom C B A)
          (FTN_Topos_NNO_Yoneda.CatComp C B A A (FTN_Topos_NNO_Yoneda.CatId C A) f)
          (FTN_Topos_NNO_Yoneda.CatComp C B A A (FTN_Topos_NNO_Yoneda.CatId C A) g) g
          (heq A (FTN_Topos_NNO_Yoneda.CatId C A)) (FTN_Topos_NNO_Yoneda.CatIdL C B A g))

def yoneda_faithful_staged := N1.atStage 1 yoneda_faithful

-- [PROVED | CertMLTT | U(1)] yoneda_full
def yoneda_full :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (alpha : FTN_Topos_NNO_Yoneda.NatTrans C (FTN_Topos_NNO_Yoneda.HomFunctor C A)
          (FTN_Topos_NNO_Yoneda.HomFunctor C B)) ->
    N1.Sig (FTN_Topos_NNO_Yoneda.CatHom C B A)
        (fun (f : FTN_Topos_NNO_Yoneda.CatHom C B A) => FTN_Topos_NNO_Yoneda.NatEq C
          (FTN_Topos_NNO_Yoneda.HomFunctor C A) (FTN_Topos_NNO_Yoneda.HomFunctor C B)
          (FTN_Topos_NNO_Yoneda.yoneda_map C A B f) alpha) :=
  fun C A B alpha =>
    ⟨FTN_Topos_NNO_Yoneda.yoneda_to C A (FTN_Topos_NNO_Yoneda.HomFunctor C B) alpha,
      FTN_Topos_NNO_Yoneda.yoneda_from_to C A (FTN_Topos_NNO_Yoneda.HomFunctor C B) alpha⟩

def yoneda_full_staged := N1.atStage 1 yoneda_full

def YonedaFF :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    Type 0 :=
  fun C A B =>
    N1.Pair (FTN_Topos_NNO_Yoneda.YonedaIso C A (FTN_Topos_NNO_Yoneda.HomFunctor C B))
        (N1.Pair
          ((f : FTN_Topos_NNO_Yoneda.CatHom C B A) ->
            (g : FTN_Topos_NNO_Yoneda.CatHom C B A) -> FTN_Topos_NNO_Yoneda.NatEq C
            (FTN_Topos_NNO_Yoneda.HomFunctor C A) (FTN_Topos_NNO_Yoneda.HomFunctor C B)
            (FTN_Topos_NNO_Yoneda.yoneda_map C A B f) (FTN_Topos_NNO_Yoneda.yoneda_map C A B g) -> N1.Eq
            (FTN_Topos_NNO_Yoneda.CatHom C B A) f g)
          ((alpha : FTN_Topos_NNO_Yoneda.NatTrans C (FTN_Topos_NNO_Yoneda.HomFunctor C A)
              (FTN_Topos_NNO_Yoneda.HomFunctor C B)) -> N1.Sig (FTN_Topos_NNO_Yoneda.CatHom C B A)
            (fun (f : FTN_Topos_NNO_Yoneda.CatHom C B A) => FTN_Topos_NNO_Yoneda.NatEq C
              (FTN_Topos_NNO_Yoneda.HomFunctor C A) (FTN_Topos_NNO_Yoneda.HomFunctor C B)
              (FTN_Topos_NNO_Yoneda.yoneda_map C A B f) alpha)))

-- [PROVED | CertMLTT | U(1)] yoneda_full_faithful
def yoneda_full_faithful :
    (C : FTN_Topos_NNO_Yoneda.SmallCat) ->
    (A : FTN_Topos_NNO_Yoneda.CatObj C) ->
    (B : FTN_Topos_NNO_Yoneda.CatObj C) ->
    FTN_Topos_NNO_Yoneda.YonedaFF C A B :=
  fun C A B =>
    ⟨FTN_Topos_NNO_Yoneda.yoneda_lemma C A (FTN_Topos_NNO_Yoneda.HomFunctor C B),
      ⟨FTN_Topos_NNO_Yoneda.yoneda_faithful C A B, FTN_Topos_NNO_Yoneda.yoneda_full C A B⟩⟩

def yoneda_full_faithful_staged := N1.atStage 1 yoneda_full_faithful

end FTN_Topos_NNO_Yoneda

/-! ## Theory `FTN_Omega_Maximality` (Stage 0) -/

namespace FTN_Omega_Maximality

-- --- 1. Logic, Equality & Boolean Core ---
def Not : Type 0 -> Type 0 :=
  fun A => A -> N1.Empty

def Iff : Type 0 -> Type 0 -> Type 0 :=
  fun A B => N1.Pair (A -> B) (B -> A)

def sym : (A : Type 0) -> (x : A) -> (y : A) -> N1.Eq A x y -> N1.Eq A y x :=
  fun A x y p => N1.eq_ind A x (fun (z : A) (_ : N1.Eq A x z) => N1.Eq A z x) (@N1.Eq.refl A x) y p

def trans : (A : Type 0) -> (x : A) -> (y : A) -> (z : A) -> N1.Eq A x y -> N1.Eq A y z -> N1.Eq A x z :=
  fun A x y z p q => N1.eq_ind A y (fun (w : A) (_ : N1.Eq A y w) => N1.Eq A x w) p z q

def cong :
    (A : Type 0) ->
    (B : Type 0) ->
    (f : A -> B) ->
    (x : A) ->
    (y : A) ->
    N1.Eq A x y ->
    N1.Eq B (f x) (f y) :=
  fun A B f x y p =>
    N1.eq_ind A x (fun (z : A) (_ : N1.Eq A x z) => N1.Eq B (f x) (f z)) (@N1.Eq.refl B (f x)) y p

def subst : (A : Type 0) -> (P : A -> Type 0) -> (x : A) -> (y : A) -> N1.Eq A x y -> P x -> P y :=
  fun A P x y p hx => N1.eq_ind A x (fun (z : A) (_ : N1.Eq A x z) => P z) hx y p

def bnot : N1.Bool -> N1.Bool :=
  fun b => N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) b N1.Bool.bfalse N1.Bool.btrue

def IsBTrue : N1.Bool -> Type 0 :=
  fun b => N1.bool_ind (fun (_ : N1.Bool) => Type 0) b N1.Unit N1.Empty

-- [PROVED | CertMLTT | U(0)] btrue_ne_bfalse
def btrue_ne_bfalse : FTN_Omega_Maximality.Not (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.bfalse) :=
  fun p =>
    FTN_Omega_Maximality.subst N1.Bool FTN_Omega_Maximality.IsBTrue N1.Bool.btrue N1.Bool.bfalse p N1.Unit.tt

def btrue_ne_bfalse_staged := N1.atStage 0 btrue_ne_bfalse

-- [PROVED | CertMLTT | U(0)] bfalse_ne_btrue
def bfalse_ne_btrue : FTN_Omega_Maximality.Not (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue) :=
  fun p =>
    FTN_Omega_Maximality.btrue_ne_bfalse (FTN_Omega_Maximality.sym N1.Bool N1.Bool.bfalse N1.Bool.btrue p)

def bfalse_ne_btrue_staged := N1.atStage 0 bfalse_ne_btrue

-- [PROVED | CertMLTT | U(0)] bnot_no_fixpoint
def bnot_no_fixpoint : (b : N1.Bool) -> FTN_Omega_Maximality.Not
    (N1.Eq N1.Bool (FTN_Omega_Maximality.bnot b) b) :=
  fun b =>
    N1.bool_ind
        (fun (x : N1.Bool) => FTN_Omega_Maximality.Not (N1.Eq N1.Bool (FTN_Omega_Maximality.bnot x) x)) b
        FTN_Omega_Maximality.bfalse_ne_btrue FTN_Omega_Maximality.btrue_ne_bfalse

def bnot_no_fixpoint_staged := N1.atStage 0 bnot_no_fixpoint

-- --- 2. Constructive `Nat` Arithmetic via `nat_ind` ---
def add : Nat -> Nat -> Nat :=
  fun n m =>
    N1.nat_ind (fun (_ : Nat) => Nat) n m (fun (nk : Nat) (acc : (fun (_ : Nat) => Nat) nk) => Nat.succ acc)

def pred : Nat -> Nat :=
  fun n => N1.nat_ind (fun (_ : Nat) => Nat) n 0 (fun (k : Nat) (_ : (fun (_ : Nat) => Nat) k) => k)

def IsZero : Nat -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n N1.Unit
        (fun (nk : Nat) (_ : (fun (_ : Nat) => Type 0) nk) => N1.Empty)

-- [PROVED | CertMLTT | U(0)] nat_zero_ne_succ
def nat_zero_ne_succ : (n : Nat) -> FTN_Omega_Maximality.Not (N1.Eq Nat 0 (Nat.succ n)) :=
  fun n p => FTN_Omega_Maximality.subst Nat FTN_Omega_Maximality.IsZero 0 (Nat.succ n) p N1.Unit.tt

def nat_zero_ne_succ_staged := N1.atStage 0 nat_zero_ne_succ

-- [PROVED | CertMLTT | U(0)] nat_succ_ne_zero
def nat_succ_ne_zero : (n : Nat) -> FTN_Omega_Maximality.Not (N1.Eq Nat (Nat.succ n) 0) :=
  fun n p => FTN_Omega_Maximality.nat_zero_ne_succ n (FTN_Omega_Maximality.sym Nat (Nat.succ n) 0 p)

def nat_succ_ne_zero_staged := N1.atStage 0 nat_succ_ne_zero

-- [PROVED | CertMLTT | U(0)] nat_succ_inj
def nat_succ_inj : (a : Nat) -> (b : Nat) -> N1.Eq Nat (Nat.succ a) (Nat.succ b) -> N1.Eq Nat a b :=
  fun a b p => FTN_Omega_Maximality.cong Nat Nat FTN_Omega_Maximality.pred (Nat.succ a) (Nat.succ b) p

def nat_succ_inj_staged := N1.atStage 0 nat_succ_inj

-- [PROVED | CertMLTT | U(0)] add_zero
def add_zero : (n : Nat) -> N1.Eq Nat (FTN_Omega_Maximality.add n 0) n :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add k 0) k) n
        (@N1.Eq.refl Nat (FTN_Omega_Maximality.add 0 0))
        (fun (k : Nat)
          (ih : (fun (k1 : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add k1 0) k1) k) =>
          FTN_Omega_Maximality.cong Nat Nat (fun (x : Nat) => Nat.succ x) (FTN_Omega_Maximality.add k 0) k ih)

def add_zero_staged := N1.atStage 0 add_zero

-- [PROVED | CertMLTT | U(0)] add_succ
def add_succ :
    (n : Nat) ->
    (m : Nat) ->
    N1.Eq Nat (FTN_Omega_Maximality.add n (Nat.succ m)) (Nat.succ (FTN_Omega_Maximality.add n m)) :=
  fun n m =>
    N1.nat_ind
        (fun (k : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add k (Nat.succ m))
          (Nat.succ (FTN_Omega_Maximality.add k m))) n
        (@N1.Eq.refl Nat (FTN_Omega_Maximality.add 0 (Nat.succ m)))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add k1 (Nat.succ m))
              (Nat.succ (FTN_Omega_Maximality.add k1 m))) k) => FTN_Omega_Maximality.cong Nat Nat
          (fun (x : Nat) => Nat.succ x) (FTN_Omega_Maximality.add k (Nat.succ m))
          (Nat.succ (FTN_Omega_Maximality.add k m)) ih)

def add_succ_staged := N1.atStage 0 add_succ

-- [PROVED | CertMLTT | U(0)] add_comm
def add_comm :
    (n : Nat) ->
    (m : Nat) ->
    N1.Eq Nat (FTN_Omega_Maximality.add n m) (FTN_Omega_Maximality.add m n) :=
  fun n m =>
    N1.nat_ind (fun (k : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add k m) (FTN_Omega_Maximality.add m k)) n
        (FTN_Omega_Maximality.sym Nat (FTN_Omega_Maximality.add m 0) m (FTN_Omega_Maximality.add_zero m))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add k1 m) (FTN_Omega_Maximality.add m k1)) k) =>
          FTN_Omega_Maximality.trans Nat (Nat.succ (FTN_Omega_Maximality.add k m))
          (Nat.succ (FTN_Omega_Maximality.add m k)) (FTN_Omega_Maximality.add m (Nat.succ k))
          (FTN_Omega_Maximality.cong Nat Nat (fun (x : Nat) => Nat.succ x) (FTN_Omega_Maximality.add k m)
            (FTN_Omega_Maximality.add m k) ih)
          (FTN_Omega_Maximality.sym Nat (FTN_Omega_Maximality.add m (Nat.succ k))
            (Nat.succ (FTN_Omega_Maximality.add m k)) (FTN_Omega_Maximality.add_succ m k)))

def add_comm_staged := N1.atStage 0 add_comm

-- [PROVED | CertMLTT | U(0)] add_assoc
def add_assoc :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    N1.Eq Nat (FTN_Omega_Maximality.add (FTN_Omega_Maximality.add a b) c)
        (FTN_Omega_Maximality.add a (FTN_Omega_Maximality.add b c)) :=
  fun a b c =>
    N1.nat_ind
        (fun (k : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add (FTN_Omega_Maximality.add k b) c)
          (FTN_Omega_Maximality.add k (FTN_Omega_Maximality.add b c))) a
        (@N1.Eq.refl Nat (FTN_Omega_Maximality.add (FTN_Omega_Maximality.add 0 b) c))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => N1.Eq Nat (FTN_Omega_Maximality.add (FTN_Omega_Maximality.add k1 b) c)
              (FTN_Omega_Maximality.add k1 (FTN_Omega_Maximality.add b c))) k) => FTN_Omega_Maximality.cong Nat
          Nat (fun (x : Nat) => Nat.succ x) (FTN_Omega_Maximality.add (FTN_Omega_Maximality.add k b) c)
          (FTN_Omega_Maximality.add k (FTN_Omega_Maximality.add b c)) ih)

def add_assoc_staged := N1.atStage 0 add_assoc

-- [PROVED | CertMLTT | U(0)] nat_eq_dec
def nat_eq_dec : (a : Nat) -> (b : Nat) -> N1.Sum (N1.Eq Nat a b) (FTN_Omega_Maximality.Not (N1.Eq Nat a b)) :=
  fun a =>
    N1.nat_ind
        (fun (x : Nat) => (y : Nat) -> N1.Sum (N1.Eq Nat x y) (FTN_Omega_Maximality.Not (N1.Eq Nat x y))) a
        (fun (y : Nat) => N1.nat_ind
          (fun (z : Nat) => N1.Sum (N1.Eq Nat 0 z) (FTN_Omega_Maximality.Not (N1.Eq Nat 0 z))) y
          (@N1.Sum.inl (N1.Eq Nat 0 0) (FTN_Omega_Maximality.Not (N1.Eq Nat 0 0)) (@N1.Eq.refl Nat 0))
          (fun (k : Nat)
            (_ : (fun (z : Nat) => N1.Sum (N1.Eq Nat 0 z) (FTN_Omega_Maximality.Not (N1.Eq Nat 0 z))) k) =>
            @N1.Sum.inr (N1.Eq Nat 0 (Nat.succ k)) (FTN_Omega_Maximality.Not (N1.Eq Nat 0 (Nat.succ k)))
            (FTN_Omega_Maximality.nat_zero_ne_succ k)))
        (fun (k : Nat)
          (ih :
            (fun (x : Nat) => (y : Nat) -> N1.Sum (N1.Eq Nat x y) (FTN_Omega_Maximality.Not (N1.Eq Nat x y)))
            k) (y : Nat) => N1.nat_ind
          (fun (z : Nat) => N1.Sum (N1.Eq Nat (Nat.succ k) z)
            (FTN_Omega_Maximality.Not (N1.Eq Nat (Nat.succ k) z))) y
          (@N1.Sum.inr (N1.Eq Nat (Nat.succ k) 0) (FTN_Omega_Maximality.Not (N1.Eq Nat (Nat.succ k) 0))
            (FTN_Omega_Maximality.nat_succ_ne_zero k))
          (fun (j : Nat)
            (_ :
              (fun (z : Nat) => N1.Sum (N1.Eq Nat (Nat.succ k) z)
                (FTN_Omega_Maximality.Not (N1.Eq Nat (Nat.succ k) z))) j) => @N1.sum_ind (N1.Eq Nat k j)
            (FTN_Omega_Maximality.Not (N1.Eq Nat k j))
            (fun (_ : N1.Sum (N1.Eq Nat k j) (FTN_Omega_Maximality.Not (N1.Eq Nat k j))) => N1.Sum
              (N1.Eq Nat (Nat.succ k) (Nat.succ j))
              (FTN_Omega_Maximality.Not (N1.Eq Nat (Nat.succ k) (Nat.succ j)))) (ih j)
            (fun (heq : N1.Eq Nat k j) => @N1.Sum.inl (N1.Eq Nat (Nat.succ k) (Nat.succ j))
              (FTN_Omega_Maximality.Not (N1.Eq Nat (Nat.succ k) (Nat.succ j)))
              (FTN_Omega_Maximality.cong Nat Nat (fun (x : Nat) => Nat.succ x) k j heq))
            (fun (hne : FTN_Omega_Maximality.Not (N1.Eq Nat k j)) => @N1.Sum.inr
              (N1.Eq Nat (Nat.succ k) (Nat.succ j))
              (FTN_Omega_Maximality.Not (N1.Eq Nat (Nat.succ k) (Nat.succ j)))
              (fun (h : N1.Eq Nat (Nat.succ k) (Nat.succ j)) => hne
                (FTN_Omega_Maximality.nat_succ_inj k j h)))))

def nat_eq_dec_staged := N1.atStage 0 nat_eq_dec

-- --- 3. Small `omega`-Completeness & Global `omega`-Maximality ---
def Form : Type 1 :=
  Type 0

def HoldsInN : FTN_Omega_Maximality.Form -> Type 0 :=
  fun f => f

def OmegaProof : FTN_Omega_Maximality.Form -> Type 0 :=
  fun f => (k : Nat) -> f

def TheorySound : (FTN_Omega_Maximality.Form -> Type 0) -> Type 1 :=
  fun T => (f : FTN_Omega_Maximality.Form) -> T f -> FTN_Omega_Maximality.HoldsInN f

def TheoryOmegaComplete : (FTN_Omega_Maximality.Form -> Type 0) -> Type 1 :=
  fun T => (f : FTN_Omega_Maximality.Form) -> FTN_Omega_Maximality.HoldsInN f -> T f

-- [PROVED | CertMLTT | U(1)] omega_rule
def omega_rule :
    (P : Nat -> FTN_Omega_Maximality.Form) ->
    ((n : Nat) -> FTN_Omega_Maximality.OmegaProof (P n)) ->
    FTN_Omega_Maximality.OmegaProof ((n : Nat) -> P n) :=
  fun P h k n => h n k

def omega_rule_staged := N1.atStage 0 omega_rule

-- [PROVED | CertMLTT | U(1)] omega_sound
def omega_sound : FTN_Omega_Maximality.TheorySound FTN_Omega_Maximality.OmegaProof :=
  fun f p => p 0

def omega_sound_staged := N1.atStage 0 omega_sound

-- [PROVED | CertMLTT | U(1)] omega_complete
def omega_complete : FTN_Omega_Maximality.TheoryOmegaComplete FTN_Omega_Maximality.OmegaProof :=
  fun f h k => h

def omega_complete_staged := N1.atStage 0 omega_complete

-- [PROVED | CertMLTT | U(0)] omega_consistent
def omega_consistent : FTN_Omega_Maximality.Not (FTN_Omega_Maximality.OmegaProof N1.Empty) :=
  fun p => FTN_Omega_Maximality.omega_sound N1.Empty p

def omega_consistent_staged := N1.atStage 0 omega_consistent

-- [PROVED | CertMLTT | U(1)] omega_no_contradiction
def omega_no_contradiction :
    (f : FTN_Omega_Maximality.Form) ->
    FTN_Omega_Maximality.Not
        (N1.Pair (FTN_Omega_Maximality.OmegaProof f)
          (FTN_Omega_Maximality.OmegaProof (FTN_Omega_Maximality.Not f))) :=
  fun f pr =>
    FTN_Omega_Maximality.omega_sound (FTN_Omega_Maximality.Not f) (N1.snd pr)
        (FTN_Omega_Maximality.omega_sound f (N1.fst pr))

def omega_no_contradiction_staged := N1.atStage 0 omega_no_contradiction

-- [PROVED | CertMLTT | U(1)] omega_cut
def omega_cut :
    (A : FTN_Omega_Maximality.Form) ->
    (B : FTN_Omega_Maximality.Form) ->
    FTN_Omega_Maximality.OmegaProof A ->
    FTN_Omega_Maximality.OmegaProof (A -> B) ->
    FTN_Omega_Maximality.OmegaProof B :=
  fun A B pA pAB =>
    FTN_Omega_Maximality.omega_complete B
        (FTN_Omega_Maximality.omega_sound (A -> B) pAB (FTN_Omega_Maximality.omega_sound A pA))

def omega_cut_staged := N1.atStage 0 omega_cut

-- [PROVED | CertMLTT | U(0)] omega_proves_add_comm
def omega_proves_add_comm :
    FTN_Omega_Maximality.OmegaProof
        ((n : Nat) -> (m : Nat) -> N1.Eq Nat (FTN_Omega_Maximality.add n m) (FTN_Omega_Maximality.add m n)) :=
  FTN_Omega_Maximality.omega_complete
      ((n : Nat) -> (m : Nat) -> N1.Eq Nat (FTN_Omega_Maximality.add n m) (FTN_Omega_Maximality.add m n))
      FTN_Omega_Maximality.add_comm

def omega_proves_add_comm_staged := N1.atStage 0 omega_proves_add_comm

-- [PROVED | CertMLTT | U(1)] sound_theory_embeds_in_omega
def sound_theory_embeds_in_omega :
    (T : FTN_Omega_Maximality.Form -> Type 0) ->
    FTN_Omega_Maximality.TheorySound T ->
    (f : FTN_Omega_Maximality.Form) ->
    T f ->
    FTN_Omega_Maximality.OmegaProof f :=
  fun T hs f ht => FTN_Omega_Maximality.omega_complete f (hs f ht)

def sound_theory_embeds_in_omega_staged := N1.atStage 0 sound_theory_embeds_in_omega

-- [PROVED | CertMLTT | U(1)] omega_no_proper_sound_extension
def omega_no_proper_sound_extension :
    (T : FTN_Omega_Maximality.Form -> Type 0) ->
    ((f : FTN_Omega_Maximality.Form) -> FTN_Omega_Maximality.OmegaProof f -> T f) ->
    FTN_Omega_Maximality.TheorySound T ->
    (f : FTN_Omega_Maximality.Form) ->
    FTN_Omega_Maximality.Iff (T f) (FTN_Omega_Maximality.OmegaProof f) :=
  fun T hext hs f =>
    ⟨fun ht => FTN_Omega_Maximality.omega_complete f (hs f ht), fun dp => hext f dp⟩

def omega_no_proper_sound_extension_staged := N1.atStage 0 omega_no_proper_sound_extension

-- [PROVED | CertMLTT | U(1)] omega_maximality
def omega_maximality :
    (T1 : FTN_Omega_Maximality.Form -> Type 0) ->
    (T2 : FTN_Omega_Maximality.Form -> Type 0) ->
    FTN_Omega_Maximality.TheorySound T1 ->
    FTN_Omega_Maximality.TheoryOmegaComplete T1 ->
    FTN_Omega_Maximality.TheorySound T2 ->
    FTN_Omega_Maximality.TheoryOmegaComplete T2 ->
    (f : FTN_Omega_Maximality.Form) ->
    FTN_Omega_Maximality.Iff (T1 f) (T2 f) :=
  fun T1 T2 hs1 hc1 hs2 hc2 f => ⟨fun h1 => hc2 f (hs1 f h1), fun h2 => hc1 f (hs2 f h2)⟩

def omega_maximality_staged := N1.atStage 0 omega_maximality

-- [PROVED | CertMLTT | U(1)] truth_sound
def truth_sound : FTN_Omega_Maximality.TheorySound FTN_Omega_Maximality.HoldsInN :=
  fun f h => h

def truth_sound_staged := N1.atStage 0 truth_sound

-- [PROVED | CertMLTT | U(1)] truth_omega_complete
def truth_omega_complete : FTN_Omega_Maximality.TheoryOmegaComplete FTN_Omega_Maximality.HoldsInN :=
  fun f h => h

def truth_omega_complete_staged := N1.atStage 0 truth_omega_complete

-- [PROVED | CertMLTT | U(1)] omega_vs_truth_unique
def omega_vs_truth_unique :
    (f : FTN_Omega_Maximality.Form) ->
    FTN_Omega_Maximality.Iff (FTN_Omega_Maximality.OmegaProof f) (FTN_Omega_Maximality.HoldsInN f) :=
  FTN_Omega_Maximality.omega_maximality FTN_Omega_Maximality.OmegaProof FTN_Omega_Maximality.HoldsInN
      FTN_Omega_Maximality.omega_sound FTN_Omega_Maximality.omega_complete FTN_Omega_Maximality.truth_sound
      FTN_Omega_Maximality.truth_omega_complete

def omega_vs_truth_unique_staged := N1.atStage 0 omega_vs_truth_unique

-- [PROVED | CertMLTT | U(0)] qf_nat_eq_syntactic_dichotomy
def qf_nat_eq_syntactic_dichotomy :
    (a : Nat) ->
    (b : Nat) ->
    N1.Sum (FTN_Omega_Maximality.OmegaProof (N1.Eq Nat a b))
        (FTN_Omega_Maximality.OmegaProof (FTN_Omega_Maximality.Not (N1.Eq Nat a b))) :=
  fun a b =>
    @N1.sum_ind (N1.Eq Nat a b) (FTN_Omega_Maximality.Not (N1.Eq Nat a b))
        (fun (_ : N1.Sum (N1.Eq Nat a b) (FTN_Omega_Maximality.Not (N1.Eq Nat a b))) => N1.Sum
          (FTN_Omega_Maximality.OmegaProof (N1.Eq Nat a b))
          (FTN_Omega_Maximality.OmegaProof (FTN_Omega_Maximality.Not (N1.Eq Nat a b))))
        (FTN_Omega_Maximality.nat_eq_dec a b)
        (fun (heq : N1.Eq Nat a b) => @N1.Sum.inl (FTN_Omega_Maximality.OmegaProof (N1.Eq Nat a b))
          (FTN_Omega_Maximality.OmegaProof (FTN_Omega_Maximality.Not (N1.Eq Nat a b)))
          (FTN_Omega_Maximality.omega_complete (N1.Eq Nat a b) heq))
        (fun (hne : FTN_Omega_Maximality.Not (N1.Eq Nat a b)) => @N1.Sum.inr
          (FTN_Omega_Maximality.OmegaProof (N1.Eq Nat a b))
          (FTN_Omega_Maximality.OmegaProof (FTN_Omega_Maximality.Not (N1.Eq Nat a b)))
          (FTN_Omega_Maximality.omega_complete (FTN_Omega_Maximality.Not (N1.Eq Nat a b)) hne))

def qf_nat_eq_syntactic_dichotomy_staged := N1.atStage 0 qf_nat_eq_syntactic_dichotomy

end FTN_Omega_Maximality

namespace FTN_V2_Four_Pillars

def Not.{nu_u} : Type nu_u -> Type nu_u :=
  fun P => P -> N1.Empty

end FTN_V2_Four_Pillars

end

/-! ## Axiom Audit (`#print axioms` -- Literal Zero Axioms) -/
#print axioms FTN_Logic_And_Boundary.iff_refl
#print axioms FTN_Logic_And_Boundary.iff_sym
#print axioms FTN_Logic_And_Boundary.iff_trans
#print axioms FTN_Logic_And_Boundary.eq_sym
#print axioms FTN_Logic_And_Boundary.eq_trans
#print axioms FTN_Logic_And_Boundary.eq_cong
#print axioms FTN_Logic_And_Boundary.transport
#print axioms FTN_Logic_And_Boundary.unit_eta
#print axioms FTN_Logic_And_Boundary.unit_eq
#print axioms FTN_Logic_And_Boundary.unit_ne_empty_iff
#print axioms FTN_Logic_And_Boundary.btrue_ne_bfalse
#print axioms FTN_Logic_And_Boundary.bool_neg_involution
#print axioms FTN_Logic_And_Boundary.bool_neg_no_fixpoint
#print axioms FTN_Logic_And_Boundary.surj_to_point_surj
#print axioms FTN_Logic_And_Boundary.lawvere_fixed_point_pointwise
#print axioms FTN_Logic_And_Boundary.lawvere_fixed_point
#print axioms FTN_Logic_And_Boundary.cantor_no_point_surjection
#print axioms FTN_Logic_And_Boundary.cantor_no_surjection
#print axioms FTN_Logic_And_Boundary.cantor_nat_no_surjection
#print axioms FTN_Logic_And_Boundary.prop_not_no_fixpoint
#print axioms FTN_Logic_And_Boundary.russell_no_naive_comprehension
#print axioms FTN_Logic_And_Boundary.univ_u0_in_u1
#print axioms FTN_Logic_And_Boundary.univ_u1_in_u2
#print axioms FTN_Logic_And_Boundary.univ_cumul_u0_in_u2
#print axioms FTN_Topos_NNO_Yoneda.reflected_lawvere
#print axioms FTN_Topos_NNO_Yoneda.reflected_cantor
#print axioms FTN_Topos_NNO_Yoneda.terminal_iso_unique
#print axioms FTN_Topos_NNO_Yoneda.pullback_universal
#print axioms FTN_Topos_NNO_Yoneda.true_bool_pullback_square
#print axioms FTN_Topos_NNO_Yoneda.true_point_classified_by_id
#print axioms FTN_Topos_NNO_Yoneda.omega_subobject_classifier_pullback
#print axioms FTN_Topos_NNO_Yoneda.omega_classifier_unique_iff
#print axioms FTN_Topos_NNO_Yoneda.nno_universal
#print axioms FTN_Topos_NNO_Yoneda.lambek_to_from
#print axioms FTN_Topos_NNO_Yoneda.lambek_from_to
#print axioms FTN_Topos_NNO_Yoneda.lambek_nat_iso
#print axioms FTN_Topos_NNO_Yoneda.yoneda_to_from
#print axioms FTN_Topos_NNO_Yoneda.yoneda_from_to
#print axioms FTN_Topos_NNO_Yoneda.yoneda_lemma
#print axioms FTN_Topos_NNO_Yoneda.yoneda_preserves_id
#print axioms FTN_Topos_NNO_Yoneda.yoneda_preserves_comp
#print axioms FTN_Topos_NNO_Yoneda.yoneda_faithful
#print axioms FTN_Topos_NNO_Yoneda.yoneda_full
#print axioms FTN_Topos_NNO_Yoneda.yoneda_full_faithful
#print axioms FTN_Omega_Maximality.btrue_ne_bfalse
#print axioms FTN_Omega_Maximality.bfalse_ne_btrue
#print axioms FTN_Omega_Maximality.bnot_no_fixpoint
#print axioms FTN_Omega_Maximality.nat_zero_ne_succ
#print axioms FTN_Omega_Maximality.nat_succ_ne_zero
#print axioms FTN_Omega_Maximality.nat_succ_inj
#print axioms FTN_Omega_Maximality.add_zero
#print axioms FTN_Omega_Maximality.add_succ
#print axioms FTN_Omega_Maximality.add_comm
#print axioms FTN_Omega_Maximality.add_assoc
#print axioms FTN_Omega_Maximality.nat_eq_dec
#print axioms FTN_Omega_Maximality.omega_rule
#print axioms FTN_Omega_Maximality.omega_sound
#print axioms FTN_Omega_Maximality.omega_complete
#print axioms FTN_Omega_Maximality.omega_consistent
#print axioms FTN_Omega_Maximality.omega_no_contradiction
#print axioms FTN_Omega_Maximality.omega_cut
#print axioms FTN_Omega_Maximality.omega_proves_add_comm
#print axioms FTN_Omega_Maximality.sound_theory_embeds_in_omega
#print axioms FTN_Omega_Maximality.omega_no_proper_sound_extension
#print axioms FTN_Omega_Maximality.omega_maximality
#print axioms FTN_Omega_Maximality.truth_sound
#print axioms FTN_Omega_Maximality.truth_omega_complete
#print axioms FTN_Omega_Maximality.omega_vs_truth_unique
#print axioms FTN_Omega_Maximality.qf_nat_eq_syntactic_dichotomy

/-! ## Polarized constructions, evolution and interaction -/

noncomputable section

namespace FTN_NTheory_Ceiling

-- 1. All-universe polarized N-algebra (`NAlg.{u} : U(u + 1)`):
def Not.{nu_u} : Type nu_u -> Type nu_u :=
  fun P => P -> N1.Empty

def NAlg.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Sig (Type nu_u) (fun (P : Type nu_u) => N1.Sig (Type nu_u) (fun (N : Type nu_u) => P -> N -> N1.Empty))

def NPos.{nu_u} : FTN_NTheory_Ceiling.NAlg.{nu_u} -> Type nu_u :=
  fun X => N1.fst X

def NNeg.{nu_u} : FTN_NTheory_Ceiling.NAlg.{nu_u} -> Type nu_u :=
  fun X => N1.fst (N1.snd X)

def NClash.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    FTN_NTheory_Ceiling.NPos.{nu_u} X ->
    FTN_NTheory_Ceiling.NNeg.{nu_u} X ->
    N1.Empty :=
  fun X => N1.snd (N1.snd X)

def NHom.{nu_u} : FTN_NTheory_Ceiling.NAlg.{nu_u} -> FTN_NTheory_Ceiling.NAlg.{nu_u} -> Type nu_u :=
  fun X Y =>
    N1.Sig (FTN_NTheory_Ceiling.NPos.{nu_u} X -> FTN_NTheory_Ceiling.NPos.{nu_u} Y)
        (fun (f : FTN_NTheory_Ceiling.NPos.{nu_u} X -> FTN_NTheory_Ceiling.NPos.{nu_u} Y) => N1.Sig
          (FTN_NTheory_Ceiling.NNeg.{nu_u} Y -> FTN_NTheory_Ceiling.NNeg.{nu_u} X)
          (fun (b : FTN_NTheory_Ceiling.NNeg.{nu_u} Y -> FTN_NTheory_Ceiling.NNeg.{nu_u} X) =>
            (p : FTN_NTheory_Ceiling.NPos.{nu_u} X) ->
            (r : FTN_NTheory_Ceiling.NNeg.{nu_u} Y) -> N1.Eq N1.Empty
            (FTN_NTheory_Ceiling.NClash.{nu_u} Y (f p) r) (FTN_NTheory_Ceiling.NClash.{nu_u} X p (b r))))

-- 2. Core polarized operations (`NTop`, `NBot`, `NDual`, `NTensor`, `NPlus`, `NLift`):
def NTop : FTN_NTheory_Ceiling.NAlg.{0} :=
  ⟨N1.Unit, ⟨N1.Empty, fun (_ : N1.Unit) e => e⟩⟩

def NBot : FTN_NTheory_Ceiling.NAlg.{0} :=
  ⟨N1.Empty, ⟨N1.Unit, fun e (_ : N1.Unit) => e⟩⟩

def NDual.{nu_u} : FTN_NTheory_Ceiling.NAlg.{nu_u} -> FTN_NTheory_Ceiling.NAlg.{nu_u} :=
  fun X =>
    ⟨FTN_NTheory_Ceiling.NNeg.{nu_u} X,
      ⟨FTN_NTheory_Ceiling.NPos.{nu_u} X, fun r p => FTN_NTheory_Ceiling.NClash.{nu_u} X p r⟩⟩

def NTensor.{nu_u} :
    FTN_NTheory_Ceiling.NAlg.{nu_u} ->
    FTN_NTheory_Ceiling.NAlg.{nu_u} ->
    FTN_NTheory_Ceiling.NAlg.{nu_u} :=
  fun X Y =>
    ⟨N1.Pair (FTN_NTheory_Ceiling.NPos.{nu_u} X) (FTN_NTheory_Ceiling.NPos.{nu_u} Y),
      ⟨N1.Sum (FTN_NTheory_Ceiling.NNeg.{nu_u} X) (FTN_NTheory_Ceiling.NNeg.{nu_u} Y),
        fun pq sr =>
          @N1.sum_ind (FTN_NTheory_Ceiling.NNeg.{nu_u} X) (FTN_NTheory_Ceiling.NNeg.{nu_u} Y)
              (fun
                (_ : N1.Sum (FTN_NTheory_Ceiling.NNeg.{nu_u} X) (FTN_NTheory_Ceiling.NNeg.{nu_u} Y)) =>
                N1.Empty) sr
              (fun (rx : FTN_NTheory_Ceiling.NNeg.{nu_u} X) => FTN_NTheory_Ceiling.NClash.{nu_u} X
                (N1.fst pq) rx)
              (fun (ry : FTN_NTheory_Ceiling.NNeg.{nu_u} Y) => FTN_NTheory_Ceiling.NClash.{nu_u} Y
                (N1.snd pq) ry)⟩⟩

def NPlus.{nu_u} :
    FTN_NTheory_Ceiling.NAlg.{nu_u} ->
    FTN_NTheory_Ceiling.NAlg.{nu_u} ->
    FTN_NTheory_Ceiling.NAlg.{nu_u} :=
  fun X Y =>
    FTN_NTheory_Ceiling.NDual.{nu_u}
        (FTN_NTheory_Ceiling.NTensor.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} X)
          (FTN_NTheory_Ceiling.NDual.{nu_u} Y))

def NLift.{nu_u} : FTN_NTheory_Ceiling.NAlg.{nu_u} -> FTN_NTheory_Ceiling.NAlg.{max 1 (nu_u + 1)} :=
  fun X =>
    ⟨N1.Pair (Type nu_u) (FTN_NTheory_Ceiling.NPos.{nu_u} X),
      ⟨N1.Pair (Type nu_u) (FTN_NTheory_Ceiling.NNeg.{nu_u} X),
        fun p r => FTN_NTheory_Ceiling.NClash.{nu_u} X (N1.snd p) (N1.snd r)⟩⟩

-- [PROVED | CertMLTT | U(u + 1)] NDual_involution
-- 3. Carrier duality involution, NPlus carriers, category structure & functoriality across all u:
def NDual_involution.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    N1.Pair
        (N1.Eq (Type nu_u)
          (FTN_NTheory_Ceiling.NPos.{nu_u}
            (FTN_NTheory_Ceiling.NDual.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} X)))
          (FTN_NTheory_Ceiling.NPos.{nu_u} X))
        (N1.Eq (Type nu_u)
          (FTN_NTheory_Ceiling.NNeg.{nu_u}
            (FTN_NTheory_Ceiling.NDual.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} X)))
          (FTN_NTheory_Ceiling.NNeg.{nu_u} X)) :=
  fun X =>
    ⟨@N1.Eq.refl (Type nu_u)
        (FTN_NTheory_Ceiling.NPos.{nu_u}
          (FTN_NTheory_Ceiling.NDual.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} X))),
      @N1.Eq.refl (Type nu_u)
          (FTN_NTheory_Ceiling.NNeg.{nu_u}
            (FTN_NTheory_Ceiling.NDual.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} X)))⟩

def NDual_involution_staged.{nu_u} := N1.atStage 6 NDual_involution.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NPlus_carriers
def NPlus_carriers.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    N1.Pair
        (N1.Eq (Type nu_u) (FTN_NTheory_Ceiling.NPos.{nu_u} (FTN_NTheory_Ceiling.NPlus.{nu_u} X Y))
          (N1.Sum (FTN_NTheory_Ceiling.NPos.{nu_u} X) (FTN_NTheory_Ceiling.NPos.{nu_u} Y)))
        (N1.Eq (Type nu_u) (FTN_NTheory_Ceiling.NNeg.{nu_u} (FTN_NTheory_Ceiling.NPlus.{nu_u} X Y))
          (N1.Pair (FTN_NTheory_Ceiling.NNeg.{nu_u} X) (FTN_NTheory_Ceiling.NNeg.{nu_u} Y))) :=
  fun X Y =>
    ⟨@N1.Eq.refl (Type nu_u) (FTN_NTheory_Ceiling.NPos.{nu_u} (FTN_NTheory_Ceiling.NPlus.{nu_u} X Y)),
      @N1.Eq.refl (Type nu_u) (FTN_NTheory_Ceiling.NNeg.{nu_u} (FTN_NTheory_Ceiling.NPlus.{nu_u} X Y))⟩

def NPlus_carriers_staged.{nu_u} := N1.atStage 6 NPlus_carriers.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NId
def NId.{nu_u} : (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) -> FTN_NTheory_Ceiling.NHom.{nu_u} X X :=
  fun X =>
    ⟨fun p => p,
      ⟨fun r => r,
        fun p r =>
          @N1.Eq.refl N1.Empty
              (FTN_NTheory_Ceiling.NClash.{nu_u} X
                ((fun (p1 : FTN_NTheory_Ceiling.NPos.{nu_u} X) => p1) p) r)⟩⟩

def NId_staged.{nu_u} := N1.atStage 6 NId.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NComp
def NComp.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Z : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    FTN_NTheory_Ceiling.NHom.{nu_u} X Y ->
    FTN_NTheory_Ceiling.NHom.{nu_u} Y Z ->
    FTN_NTheory_Ceiling.NHom.{nu_u} X Z :=
  fun X Y Z m n =>
    ⟨fun p => (N1.fst n) ((N1.fst m) p),
      ⟨fun r => (N1.fst (N1.snd m)) ((N1.fst (N1.snd n)) r),
        fun p r =>
          N1.empty_elim
              (N1.Eq N1.Empty
                (FTN_NTheory_Ceiling.NClash.{nu_u} Z
                  ((fun (p1 : FTN_NTheory_Ceiling.NPos.{nu_u} X) => (N1.fst n) ((N1.fst m) p1)) p) r)
                (FTN_NTheory_Ceiling.NClash.{nu_u} X p
                  ((fun (r1 : FTN_NTheory_Ceiling.NNeg.{nu_u} Z) => (N1.fst (N1.snd m))
                      ((N1.fst (N1.snd n)) r1)) r)))
              (FTN_NTheory_Ceiling.NClash.{nu_u} X p ((N1.fst (N1.snd m)) ((N1.fst (N1.snd n)) r)))⟩⟩

def NComp_staged.{nu_u} := N1.atStage 6 NComp.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NComp_unit_left
def NComp_unit_left.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (m : FTN_NTheory_Ceiling.NHom.{nu_u} X Y) ->
    N1.Pair
        ((p : FTN_NTheory_Ceiling.NPos.{nu_u} X) -> N1.Eq (FTN_NTheory_Ceiling.NPos.{nu_u} Y)
          ((N1.fst (FTN_NTheory_Ceiling.NComp.{nu_u} X X Y (FTN_NTheory_Ceiling.NId.{nu_u} X) m)) p)
          ((N1.fst m) p))
        ((r : FTN_NTheory_Ceiling.NNeg.{nu_u} Y) -> N1.Eq (FTN_NTheory_Ceiling.NNeg.{nu_u} X)
          ((N1.fst (N1.snd (FTN_NTheory_Ceiling.NComp.{nu_u} X X Y (FTN_NTheory_Ceiling.NId.{nu_u} X) m))) r)
          ((N1.fst (N1.snd m)) r)) :=
  fun X Y m =>
    ⟨fun p =>
        @N1.Eq.refl (FTN_NTheory_Ceiling.NPos.{nu_u} Y)
            ((N1.fst (FTN_NTheory_Ceiling.NComp.{nu_u} X X Y (FTN_NTheory_Ceiling.NId.{nu_u} X) m)) p),
      fun r =>
        @N1.Eq.refl (FTN_NTheory_Ceiling.NNeg.{nu_u} X)
            ((N1.fst (N1.snd (FTN_NTheory_Ceiling.NComp.{nu_u} X X Y (FTN_NTheory_Ceiling.NId.{nu_u} X) m)))
              r)⟩

def NComp_unit_left_staged.{nu_u} := N1.atStage 6 NComp_unit_left.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NComp_unit_right
def NComp_unit_right.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (m : FTN_NTheory_Ceiling.NHom.{nu_u} X Y) ->
    N1.Pair
        ((p : FTN_NTheory_Ceiling.NPos.{nu_u} X) -> N1.Eq (FTN_NTheory_Ceiling.NPos.{nu_u} Y)
          ((N1.fst (FTN_NTheory_Ceiling.NComp.{nu_u} X Y Y m (FTN_NTheory_Ceiling.NId.{nu_u} Y))) p)
          ((N1.fst m) p))
        ((r : FTN_NTheory_Ceiling.NNeg.{nu_u} Y) -> N1.Eq (FTN_NTheory_Ceiling.NNeg.{nu_u} X)
          ((N1.fst (N1.snd (FTN_NTheory_Ceiling.NComp.{nu_u} X Y Y m (FTN_NTheory_Ceiling.NId.{nu_u} Y)))) r)
          ((N1.fst (N1.snd m)) r)) :=
  fun X Y m =>
    ⟨fun p =>
        @N1.Eq.refl (FTN_NTheory_Ceiling.NPos.{nu_u} Y)
            ((N1.fst (FTN_NTheory_Ceiling.NComp.{nu_u} X Y Y m (FTN_NTheory_Ceiling.NId.{nu_u} Y))) p),
      fun r =>
        @N1.Eq.refl (FTN_NTheory_Ceiling.NNeg.{nu_u} X)
            ((N1.fst (N1.snd (FTN_NTheory_Ceiling.NComp.{nu_u} X Y Y m (FTN_NTheory_Ceiling.NId.{nu_u} Y))))
              r)⟩

def NComp_unit_right_staged.{nu_u} := N1.atStage 6 NComp_unit_right.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NComp_assoc
def NComp_assoc.{nu_u} :
    (W : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Z : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (k : FTN_NTheory_Ceiling.NHom.{nu_u} W X) ->
    (m : FTN_NTheory_Ceiling.NHom.{nu_u} X Y) ->
    (n : FTN_NTheory_Ceiling.NHom.{nu_u} Y Z) ->
    N1.Pair
        ((p : FTN_NTheory_Ceiling.NPos.{nu_u} W) -> N1.Eq (FTN_NTheory_Ceiling.NPos.{nu_u} Z)
          ((N1.fst (FTN_NTheory_Ceiling.NComp.{nu_u} W Y Z (FTN_NTheory_Ceiling.NComp.{nu_u} W X Y k m) n)) p)
          ((N1.fst (FTN_NTheory_Ceiling.NComp.{nu_u} W X Z k (FTN_NTheory_Ceiling.NComp.{nu_u} X Y Z m n))) p))
        ((r : FTN_NTheory_Ceiling.NNeg.{nu_u} Z) -> N1.Eq (FTN_NTheory_Ceiling.NNeg.{nu_u} W)
          ((N1.fst
              (N1.snd (FTN_NTheory_Ceiling.NComp.{nu_u} W Y Z (FTN_NTheory_Ceiling.NComp.{nu_u} W X Y k m) n)))
            r)
          ((N1.fst
              (N1.snd (FTN_NTheory_Ceiling.NComp.{nu_u} W X Z k (FTN_NTheory_Ceiling.NComp.{nu_u} X Y Z m n))))
            r)) :=
  fun W X Y Z k m n =>
    ⟨fun p =>
        @N1.Eq.refl (FTN_NTheory_Ceiling.NPos.{nu_u} Z)
            ((N1.fst (FTN_NTheory_Ceiling.NComp.{nu_u} W Y Z (FTN_NTheory_Ceiling.NComp.{nu_u} W X Y k m) n))
              p),
      fun r =>
        @N1.Eq.refl (FTN_NTheory_Ceiling.NNeg.{nu_u} W)
            ((N1.fst
                (N1.snd
                  (FTN_NTheory_Ceiling.NComp.{nu_u} W Y Z (FTN_NTheory_Ceiling.NComp.{nu_u} W X Y k m) n)))
              r)⟩

def NComp_assoc_staged.{nu_u} := N1.atStage 6 NComp_assoc.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NDualHom
def NDualHom.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    FTN_NTheory_Ceiling.NHom.{nu_u} X Y ->
    FTN_NTheory_Ceiling.NHom.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} Y) (FTN_NTheory_Ceiling.NDual.{nu_u} X) :=
  fun X Y m =>
    ⟨N1.fst (N1.snd m),
      ⟨N1.fst m,
        fun r p =>
          N1.empty_elim
              (N1.Eq N1.Empty
                (FTN_NTheory_Ceiling.NClash.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} X)
                  ((N1.fst (N1.snd m)) r) p)
                (FTN_NTheory_Ceiling.NClash.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} Y) r ((N1.fst m) p)))
              (FTN_NTheory_Ceiling.NClash.{nu_u} X p ((N1.fst (N1.snd m)) r))⟩⟩

def NDualHom_staged.{nu_u} := N1.atStage 6 NDualHom.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NLiftHom
def NLiftHom.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    FTN_NTheory_Ceiling.NHom.{nu_u} X Y ->
    FTN_NTheory_Ceiling.NHom.{max 1 (nu_u + 1)} (FTN_NTheory_Ceiling.NLift.{nu_u} X)
        (FTN_NTheory_Ceiling.NLift.{nu_u} Y) :=
  fun X Y m =>
    ⟨fun up => ⟨N1.fst up, (N1.fst m) (N1.snd up)⟩,
      ⟨fun ur => ⟨N1.fst ur, (N1.fst (N1.snd m)) (N1.snd ur)⟩,
        fun up ur =>
          N1.empty_elim
              (N1.Eq N1.Empty
                (FTN_NTheory_Ceiling.NClash.{max 1 (nu_u + 1)} (FTN_NTheory_Ceiling.NLift.{nu_u} Y)
                  ((fun
                      (up1 : FTN_NTheory_Ceiling.NPos.{max 1 (nu_u + 1)} (FTN_NTheory_Ceiling.NLift.{nu_u} X))
                      => @N1.Sig.mk (Type nu_u) (fun (_ : Type nu_u) => FTN_NTheory_Ceiling.NPos.{nu_u} Y)
                      (N1.fst up1) ((N1.fst m) (N1.snd up1))) up) ur)
                (FTN_NTheory_Ceiling.NClash.{max 1 (nu_u + 1)} (FTN_NTheory_Ceiling.NLift.{nu_u} X) up
                  ((fun
                      (ur1 : FTN_NTheory_Ceiling.NNeg.{max 1 (nu_u + 1)} (FTN_NTheory_Ceiling.NLift.{nu_u} Y))
                      => @N1.Sig.mk (Type nu_u) (fun (_ : Type nu_u) => FTN_NTheory_Ceiling.NNeg.{nu_u} X)
                      (N1.fst ur1) ((N1.fst (N1.snd m)) (N1.snd ur1))) ur)))
              (FTN_NTheory_Ceiling.NClash.{nu_u} X (N1.snd up) ((N1.fst (N1.snd m)) (N1.snd ur)))⟩⟩

def NLiftHom_staged.{nu_u} := N1.atStage 6 NLiftHom.{nu_u}

-- [PROVED | CertMLTT | U(u + 2)] NLift_commutes_dual
def NLift_commutes_dual.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    N1.Eq FTN_NTheory_Ceiling.NAlg.{max 1 (nu_u + 1)}
        (FTN_NTheory_Ceiling.NLift.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} X))
        (FTN_NTheory_Ceiling.NDual.{max 1 (nu_u + 1)} (FTN_NTheory_Ceiling.NLift.{nu_u} X)) :=
  fun X =>
    @N1.Eq.refl FTN_NTheory_Ceiling.NAlg.{max 1 (nu_u + 1)}
        (FTN_NTheory_Ceiling.NLift.{nu_u} (FTN_NTheory_Ceiling.NDual.{nu_u} X))

def NLift_commutes_dual_staged.{nu_u} := N1.atStage 6 NLift_commutes_dual.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NBuild
-- 4. Dual Constructive / Refutation Horizon Engines (`NBuild` / `NKill`):
def NBuild.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    FTN_NTheory_Ceiling.NHom.{nu_u} X Y ->
    FTN_NTheory_Ceiling.NPos.{nu_u} X ->
    FTN_NTheory_Ceiling.NPos.{nu_u} Y :=
  fun X Y m p => (N1.fst m) p

def NBuild_staged.{nu_u} := N1.atStage 6 NBuild.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] NKill
def NKill.{nu_u} :
    (X : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    (Y : FTN_NTheory_Ceiling.NAlg.{nu_u}) ->
    FTN_NTheory_Ceiling.NHom.{nu_u} X Y ->
    FTN_NTheory_Ceiling.NNeg.{nu_u} Y ->
    FTN_NTheory_Ceiling.NNeg.{nu_u} X :=
  fun X Y m r => (N1.fst (N1.snd m)) r

def NKill_staged.{nu_u} := N1.atStage 6 NKill.{nu_u}

-- [PROVED | CertMLTT | U(0)] bool_cases_ceiling
-- 5. Base-Level (`u = 0`) Markov-Free Pi^0_1 Boundary, Terminal/Initial Maps, & Separations:
def bool_cases_ceiling : (b : N1.Bool) -> N1.Sum (N1.Eq N1.Bool b N1.Bool.btrue)
    (N1.Eq N1.Bool b N1.Bool.bfalse) :=
  fun b =>
    N1.bool_ind
        (fun (x : N1.Bool) => N1.Sum (N1.Eq N1.Bool x N1.Bool.btrue) (N1.Eq N1.Bool x N1.Bool.bfalse)) b
        (@N1.Sum.inl (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.btrue) (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.bfalse)
          (@N1.Eq.refl N1.Bool N1.Bool.btrue))
        (@N1.Sum.inr (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue) (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.bfalse)
          (@N1.Eq.refl N1.Bool N1.Bool.bfalse))

def bool_cases_ceiling_staged := N1.atStage 6 bool_cases_ceiling

-- [PROVED | CertMLTT | U(0)] unrefutable_u0_proves_pi01
def unrefutable_u0_proves_pi01 :
    (f : Nat -> N1.Bool) ->
    FTN_NTheory_Ceiling.Not.{0} (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (f n) N1.Bool.bfalse)) ->
    (n : Nat) ->
    N1.Eq N1.Bool (f n) N1.Bool.btrue :=
  fun f no_ce n =>
    @N1.sum_ind (N1.Eq N1.Bool (f n) N1.Bool.btrue) (N1.Eq N1.Bool (f n) N1.Bool.bfalse)
        (fun
          (_ : N1.Sum (N1.Eq N1.Bool (f n) N1.Bool.btrue) (N1.Eq N1.Bool (f n) N1.Bool.bfalse)) => N1.Eq
          N1.Bool (f n) N1.Bool.btrue) (FTN_NTheory_Ceiling.bool_cases_ceiling (f n))
        (fun (ht : N1.Eq N1.Bool (f n) N1.Bool.btrue) => ht)
        (fun (hf : N1.Eq N1.Bool (f n) N1.Bool.bfalse) => N1.empty_elim
          ((fun
              (_ : N1.Sum (N1.Eq N1.Bool (f n) N1.Bool.btrue) (N1.Eq N1.Bool (f n) N1.Bool.bfalse)) => N1.Eq
              N1.Bool (f n) N1.Bool.btrue)
            (@N1.Sum.inr (N1.Eq N1.Bool (f n) N1.Bool.btrue) (N1.Eq N1.Bool (f n) N1.Bool.bfalse) hf))
          (no_ce (@N1.Sig.mk Nat (fun (n1 : Nat) => N1.Eq N1.Bool (f n1) N1.Bool.bfalse) n hf)))

def unrefutable_u0_proves_pi01_staged := N1.atStage 6 unrefutable_u0_proves_pi01

-- [PROVED | CertMLTT | U(1)] NDual_NTop_eq_NBot
def NDual_NTop_eq_NBot :
    N1.Eq FTN_NTheory_Ceiling.NAlg.{0}
        (FTN_NTheory_Ceiling.NDual.{0} FTN_NTheory_Ceiling.NTop) FTN_NTheory_Ceiling.NBot :=
  @N1.Eq.refl FTN_NTheory_Ceiling.NAlg.{0} (FTN_NTheory_Ceiling.NDual.{0} FTN_NTheory_Ceiling.NTop)

def NDual_NTop_eq_NBot_staged := N1.atStage 6 NDual_NTop_eq_NBot

-- [PROVED | CertMLTT | U(1)] NTop_terminal
def NTop_terminal :
    (X : FTN_NTheory_Ceiling.NAlg.{0}) -> FTN_NTheory_Ceiling.NHom.{0} X FTN_NTheory_Ceiling.NTop :=
  fun X =>
    ⟨fun (_ : FTN_NTheory_Ceiling.NPos.{0} X) => N1.Unit.tt,
      ⟨fun e => N1.empty_elim (FTN_NTheory_Ceiling.NNeg.{0} X) e,
        fun p e =>
          N1.empty_elim
              (N1.Eq N1.Empty
                (FTN_NTheory_Ceiling.NClash.{0} FTN_NTheory_Ceiling.NTop
                  ((fun (_ : FTN_NTheory_Ceiling.NPos.{0} X) => N1.Unit.tt) p) e)
                (FTN_NTheory_Ceiling.NClash.{0} X p
                  ((fun (e1 : FTN_NTheory_Ceiling.NNeg.{0} FTN_NTheory_Ceiling.NTop) => N1.empty_elim
                      (FTN_NTheory_Ceiling.NNeg.{0} X) e1) e))) e⟩⟩

def NTop_terminal_staged := N1.atStage 6 NTop_terminal

-- [PROVED | CertMLTT | U(1)] NBot_initial
def NBot_initial :
    (X : FTN_NTheory_Ceiling.NAlg.{0}) -> FTN_NTheory_Ceiling.NHom.{0} FTN_NTheory_Ceiling.NBot X :=
  fun X =>
    ⟨fun e => N1.empty_elim (FTN_NTheory_Ceiling.NPos.{0} X) e,
      ⟨fun (_ : FTN_NTheory_Ceiling.NNeg.{0} X) => N1.Unit.tt,
        fun e r =>
          N1.empty_elim
              (N1.Eq N1.Empty
                (FTN_NTheory_Ceiling.NClash.{0} X
                  ((fun (e1 : FTN_NTheory_Ceiling.NPos.{0} FTN_NTheory_Ceiling.NBot) => N1.empty_elim
                      (FTN_NTheory_Ceiling.NPos.{0} X) e1) e) r)
                (FTN_NTheory_Ceiling.NClash.{0} FTN_NTheory_Ceiling.NBot e
                  ((fun (_ : FTN_NTheory_Ceiling.NNeg.{0} X) => N1.Unit.tt) r))) e⟩⟩

def NBot_initial_staged := N1.atStage 6 NBot_initial

def IsEmptyObj.{nu_u} : FTN_NTheory_Ceiling.NAlg.{nu_u} -> Type nu_u :=
  fun X =>
    N1.Pair (FTN_NTheory_Ceiling.Not.{nu_u} (FTN_NTheory_Ceiling.NPos.{nu_u} X))
        (FTN_NTheory_Ceiling.Not.{nu_u} (FTN_NTheory_Ceiling.NNeg.{nu_u} X))

def IsPosOnly.{nu_u} : FTN_NTheory_Ceiling.NAlg.{nu_u} -> Type nu_u :=
  fun X => FTN_NTheory_Ceiling.Not.{nu_u} (FTN_NTheory_Ceiling.NNeg.{nu_u} X)

-- [PROVED | CertMLTT | U(0)] inl_ne_inr_ceiling
def inl_ne_inr_ceiling :
    N1.Eq (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)
        (@N1.Sum.inr N1.Unit N1.Unit N1.Unit.tt) ->
    N1.Empty :=
  fun h =>
    N1.eq_ind (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)
        (fun (s : N1.Sum N1.Unit N1.Unit)
          (_ : N1.Eq (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt) s) => @N1.sum_ind
          N1.Unit N1.Unit (fun (_ : N1.Sum N1.Unit N1.Unit) => Type 0) s (fun (xl : N1.Unit) => N1.Unit)
          (fun (xr : N1.Unit) => N1.Empty)) N1.Unit.tt (@N1.Sum.inr N1.Unit N1.Unit N1.Unit.tt) h

def inl_ne_inr_ceiling_staged := N1.atStage 6 inl_ne_inr_ceiling

-- [PROVED | CertMLTT | U(0)] N_generators_irreducible
def N_generators_irreducible :
    N1.Pair (FTN_NTheory_Ceiling.Not.{0} (FTN_NTheory_Ceiling.IsEmptyObj.{0} FTN_NTheory_Ceiling.NTop))
        (N1.Pair (FTN_NTheory_Ceiling.Not.{0} (FTN_NTheory_Ceiling.IsPosOnly.{0} FTN_NTheory_Ceiling.NBot))
          (FTN_NTheory_Ceiling.Not.{0}
            ((a : FTN_NTheory_Ceiling.NPos.{0}
                (FTN_NTheory_Ceiling.NPlus.{0} FTN_NTheory_Ceiling.NTop FTN_NTheory_Ceiling.NTop)) ->
              (b : FTN_NTheory_Ceiling.NPos.{0}
                (FTN_NTheory_Ceiling.NPlus.{0} FTN_NTheory_Ceiling.NTop FTN_NTheory_Ceiling.NTop)) -> N1.Eq
              (FTN_NTheory_Ceiling.NPos.{0}
                (FTN_NTheory_Ceiling.NPlus.{0} FTN_NTheory_Ceiling.NTop FTN_NTheory_Ceiling.NTop)) a b))) :=
  ⟨fun h => (N1.fst h) N1.Unit.tt,
    ⟨fun h => h N1.Unit.tt,
      fun h =>
        FTN_NTheory_Ceiling.inl_ne_inr_ceiling
            (h
              (@N1.Sum.inl
                (FTN_NTheory_Ceiling.NNeg.{0} (FTN_NTheory_Ceiling.NDual.{0} FTN_NTheory_Ceiling.NTop))
                (FTN_NTheory_Ceiling.NNeg.{0} (FTN_NTheory_Ceiling.NDual.{0} FTN_NTheory_Ceiling.NTop))
                N1.Unit.tt)
              (@N1.Sum.inr
                (FTN_NTheory_Ceiling.NNeg.{0} (FTN_NTheory_Ceiling.NDual.{0} FTN_NTheory_Ceiling.NTop))
                (FTN_NTheory_Ceiling.NNeg.{0} (FTN_NTheory_Ceiling.NDual.{0} FTN_NTheory_Ceiling.NTop))
                N1.Unit.tt))⟩⟩

def N_generators_irreducible_staged := N1.atStage 6 N_generators_irreducible

-- 6. Constructive Cardinal Spectrum (`N2`, `NOmega`, `NCont`, `NUniv.{u}`):
def N2 : FTN_NTheory_Ceiling.NAlg.{0} :=
  FTN_NTheory_Ceiling.NPlus.{0} FTN_NTheory_Ceiling.NTop FTN_NTheory_Ceiling.NTop

def NOmega : FTN_NTheory_Ceiling.NAlg.{0} :=
  ⟨Nat, ⟨N1.Empty, fun (_ : Nat) e => e⟩⟩

def NCont : FTN_NTheory_Ceiling.NAlg.{0} :=
  ⟨Nat -> N1.Bool, ⟨N1.Empty, fun (_ : Nat -> N1.Bool) e => e⟩⟩

def NUniv.{nu_u} : FTN_NTheory_Ceiling.NAlg.{max 1 (nu_u + 1)} :=
  ⟨Type nu_u, ⟨FTN_NTheory_Ceiling.Not.{max 1 (nu_u + 1)} (Type nu_u), fun A nA => nA A⟩⟩

end FTN_NTheory_Ceiling

namespace FTN_V2_NTheory_Core

def Not.{nu_u} : Type nu_u -> Type nu_u :=
  fun P => P -> N1.Empty

def DN.{nu_u} : Type nu_u -> Type nu_u :=
  fun P => FTN_V2_NTheory_Core.Not.{nu_u} (FTN_V2_NTheory_Core.Not.{nu_u} P)

-- Polarized Chu carrier `𝒩.{u}` (witness +, fault/refutation -, exact disjointness pairing):
def _u240_u157_u146_u169.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Sig (Type nu_u) (fun (P : Type nu_u) => N1.Sig (Type nu_u) (fun (N : Type nu_u) => P -> N -> N1.Empty))

def _u240_u157_u146_u169_u226_u129_u186.{nu_u} : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} -> Type nu_u :=
  fun X => N1.fst X

def _u240_u157_u146_u169_u226_u129_u187.{nu_u} : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} -> Type nu_u :=
  fun X => N1.fst (N1.snd X)

def _u240_u157_u146_u169_u226_u154_u161.{nu_u} :
    (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X ->
    N1.Empty :=
  fun X => N1.snd (N1.snd X)

def _u240_u157_u146_u169_u226_u134_u146.{nu_u} :
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    Type nu_u :=
  fun X Y =>
    N1.Sig
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X ->
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} Y)
        (fun
          (f : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X ->
            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} Y) => N1.Sig
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} Y ->
            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X)
          (fun
            (b : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} Y ->
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X) =>
            (p : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) ->
            (r : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} Y) -> N1.Eq N1.Empty
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y (f p) r)
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} X p (b r))))

-- 6 Irreducible Primitives {𝒩⊤, 𝒩⊥, 𝒩⊗, 𝒩∘, 𝒩↑, 𝒩▸}:
def _u240_u157_u146_u169_u226_u138_u164 : FTN_V2_NTheory_Core._u240_u157_u146_u169.{0} :=
  ⟨N1.Unit, ⟨N1.Empty, fun (_ : N1.Unit) e => e⟩⟩

def _u240_u157_u146_u169_u226_u138_u165.{nu_u} :
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} :=
  fun X =>
    ⟨FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X,
      ⟨FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X,
        fun r p => FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} X p r⟩⟩

def _u240_u157_u146_u169_u226_u138_u151.{nu_u} :
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} :=
  fun X Y =>
    ⟨N1.Pair (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X)
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} Y),
      ⟨N1.Sum (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X)
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} Y),
        fun p s =>
          @N1.sum_ind (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X)
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} Y)
              (fun
                (_ : N1.Sum (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X)
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} Y)) => N1.Empty) s
              (fun
                (nx : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X) =>
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} X (N1.fst p) nx)
              (fun
                (ny : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} Y) =>
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y (N1.snd p) ny)⟩⟩

-- [PROVED | CertMLTT | U(u + 1)] 𝒩Id
def _u240_u157_u146_u169Id.{nu_u} :
    (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{nu_u} X X :=
  fun X =>
    ⟨fun p => p,
      ⟨fun r => r,
        fun p r =>
          @N1.Eq.refl N1.Empty
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} X
                ((fun (p1 : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) => p1) p) r)⟩⟩

def _u240_u157_u146_u169Id_staged.{nu_u} := N1.atStage 6 _u240_u157_u146_u169Id.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] 𝒩∘
def _u240_u157_u146_u169_u226_u136_u152.{nu_u} :
    (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    (Y : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    (Z : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{nu_u} X Y ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{nu_u} Y Z ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{nu_u} X Z :=
  fun X Y Z m1 m2 =>
    let f1 := (N1.fst m1);
    let b1 := (N1.fst (N1.snd m1));
    let c1 := (N1.snd (N1.snd m1));
    let f2 := (N1.fst m2);
    let b2 := (N1.fst (N1.snd m2));
    let c2 := (N1.snd (N1.snd m2));
    ⟨fun p => f2 (f1 p),
      ⟨fun s => b1 (b2 s),
        fun p s =>
          N1.eq_ind N1.Empty (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y (f1 p) (b2 s))
              (fun (e : N1.Empty)
                (_ : N1.Eq N1.Empty
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y (f1 p) (b2 s)) e) => N1.Eq
                N1.Empty (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Z (f2 (f1 p)) s) e)
              (c2 (f1 p) s) (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} X p (b1 (b2 s)))
              (c1 p (b2 s))⟩⟩

def _u240_u157_u146_u169_u226_u136_u152_staged.{nu_u} := N1.atStage 6 _u240_u157_u146_u169_u226_u136_u152.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] 𝒩⊥→
def _u240_u157_u146_u169_u226_u138_u165_u226_u134_u146.{nu_u} :
    (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    (Y : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{nu_u} X Y ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{nu_u}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} Y)
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X) :=
  fun X Y m =>
    let f := (N1.fst m);
    let b := (N1.fst (N1.snd m));
    let c := (N1.snd (N1.snd m));
    ⟨b,
      ⟨f,
        fun r p =>
          N1.eq_ind N1.Empty (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y (f p) r)
              (fun (e : N1.Empty)
                (_ : N1.Eq N1.Empty
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y (f p) r) e) => N1.Eq
                N1.Empty e (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y (f p) r))
              (@N1.Eq.refl N1.Empty (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y (f p) r))
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} X p (b r)) (c p r)⟩⟩

def _u240_u157_u146_u169_u226_u138_u165_u226_u134_u146_staged.{nu_u} := N1.atStage 6
    _u240_u157_u146_u169_u226_u138_u165_u226_u134_u146.{nu_u}

-- Cross-universe elevator `𝒩↑.{u} : 𝒩.{u} -> 𝒩.{u + 1}`:
def _u240_u157_u146_u169_u226_u134_u145.{nu_u} :
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{max 1 (nu_u + 1)} :=
  fun X =>
    ⟨N1.Pair (Type nu_u) (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X),
      ⟨N1.Pair (Type nu_u) (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X),
        fun p r => FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} X (N1.snd p) (N1.snd r)⟩⟩

-- Strict forward stage reflection `𝒩▸.{u}` (`s < t`, excluding circular `s < s`):
def StageAdd : Nat -> Nat -> Nat :=
  fun a b =>
    N1.nat_ind (fun (_ : Nat) => Nat) a b (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat) nk) => Nat.succ ih)

def StageLT : Nat -> Nat -> Type 0 :=
  fun s t => N1.Sig Nat (fun (g : Nat) => N1.Eq Nat (Nat.succ (FTN_V2_NTheory_Core.StageAdd g s)) t)

def _u240_u157_u146_u169_u226_u150_u184.{nu_u} :
    Nat ->
    Nat ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} :=
  fun s t X =>
    ⟨N1.Pair (FTN_V2_NTheory_Core.StageLT s t)
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X),
      ⟨N1.Sum (FTN_V2_NTheory_Core.Not.{0} (FTN_V2_NTheory_Core.StageLT s t))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X),
        fun p r =>
          @N1.sum_ind (FTN_V2_NTheory_Core.Not.{0} (FTN_V2_NTheory_Core.StageLT s t))
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X)
              (fun
                (_ : N1.Sum (FTN_V2_NTheory_Core.Not.{0} (FTN_V2_NTheory_Core.StageLT s t))
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X)) => N1.Empty) r
              (fun (nlt : FTN_V2_NTheory_Core.Not.{0} (FTN_V2_NTheory_Core.StageLT s t)) => nlt (N1.fst p))
              (fun
                (nx : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X) =>
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} X (N1.snd p) nx)⟩⟩

def stage_add_succ_r :
    (a : Nat) ->
    (b : Nat) ->
    N1.Eq Nat (FTN_V2_NTheory_Core.StageAdd a (Nat.succ b)) (Nat.succ (FTN_V2_NTheory_Core.StageAdd a b)) :=
  fun a b =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (FTN_V2_NTheory_Core.StageAdd x (Nat.succ b))
          (Nat.succ (FTN_V2_NTheory_Core.StageAdd x b))) a
        (@N1.Eq.refl Nat (FTN_V2_NTheory_Core.StageAdd 0 (Nat.succ b)))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (FTN_V2_NTheory_Core.StageAdd x1 (Nat.succ b))
              (Nat.succ (FTN_V2_NTheory_Core.StageAdd x1 b))) x) => N1.eq_ind Nat
          (FTN_V2_NTheory_Core.StageAdd x (Nat.succ b))
          (fun (y : Nat) (_ : N1.Eq Nat (FTN_V2_NTheory_Core.StageAdd x (Nat.succ b)) y) => N1.Eq Nat
            (Nat.succ (FTN_V2_NTheory_Core.StageAdd x (Nat.succ b))) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (FTN_V2_NTheory_Core.StageAdd x (Nat.succ b))))
          (Nat.succ (FTN_V2_NTheory_Core.StageAdd x b)) ih)

def stage_zero_ne_succ : (n : Nat) -> N1.Eq Nat (Nat.succ n) 0 -> N1.Empty :=
  fun n h =>
    N1.eq_ind Nat (Nat.succ n)
        (fun (k : Nat) (_ : N1.Eq Nat (Nat.succ n) k) => N1.nat_ind (fun (_ : Nat) => Type 0) k N1.Empty
          (fun (nk : Nat) (_ : (fun (_ : Nat) => Type 0) nk) => N1.Unit)) N1.Unit.tt 0 h

def stage_pred : Nat -> Nat :=
  fun n => N1.nat_ind (fun (_ : Nat) => Nat) n 0 (fun (k : Nat) (_ : (fun (_ : Nat) => Nat) k) => k)

def stage_succ_inj : (a : Nat) -> (b : Nat) -> N1.Eq Nat (Nat.succ a) (Nat.succ b) -> N1.Eq Nat a b :=
  fun a b h =>
    N1.eq_ind Nat (Nat.succ a)
        (fun (k : Nat) (_ : N1.Eq Nat (Nat.succ a) k) => N1.Eq Nat a (FTN_V2_NTheory_Core.stage_pred k))
        (@N1.Eq.refl Nat a) (Nat.succ b) h

def stage_lt_unshift :
    (s : Nat) ->
    (t : Nat) ->
    FTN_V2_NTheory_Core.StageLT (Nat.succ s) (Nat.succ t) ->
    FTN_V2_NTheory_Core.StageLT s t :=
  fun s t h =>
    let g := (N1.fst h);
    let e1 := (FTN_V2_NTheory_Core.stage_succ_inj (FTN_V2_NTheory_Core.StageAdd g (Nat.succ s)) t (N1.snd h));
    ⟨g,
      N1.eq_ind Nat (FTN_V2_NTheory_Core.StageAdd g (Nat.succ s))
          (fun (y : Nat) (_ : N1.Eq Nat (FTN_V2_NTheory_Core.StageAdd g (Nat.succ s)) y) => N1.Eq Nat y t) e1
          (Nat.succ (FTN_V2_NTheory_Core.StageAdd g s)) (FTN_V2_NTheory_Core.stage_add_succ_r g s)⟩

-- [PROVED | CertMLTT | U(0)] 𝒩▸_irreflexive
def _u240_u157_u146_u169_u226_u150_u184_irreflexive :
    (s : Nat) -> FTN_V2_NTheory_Core.StageLT s s -> N1.Empty :=
  fun s =>
    N1.nat_ind (fun (n : Nat) => FTN_V2_NTheory_Core.StageLT n n -> N1.Empty) s
        (fun (h : FTN_V2_NTheory_Core.StageLT 0 0) => FTN_V2_NTheory_Core.stage_zero_ne_succ
          (FTN_V2_NTheory_Core.StageAdd (N1.fst h) 0) (N1.snd h))
        (fun (n : Nat) (ih : (fun (n1 : Nat) => FTN_V2_NTheory_Core.StageLT n1 n1 -> N1.Empty) n)
          (h : FTN_V2_NTheory_Core.StageLT (Nat.succ n) (Nat.succ n)) => ih
          (FTN_V2_NTheory_Core.stage_lt_unshift n n h))

def _u240_u157_u146_u169_u226_u150_u184_irreflexive_staged := N1.atStage 6
    _u240_u157_u146_u169_u226_u150_u184_irreflexive

-- Derived core (`𝒩₀`, `𝒩⊕`, elevator-dual commutation, `𝒩Build`, `𝒩Kill`):
def _u240_u157_u146_u1690 : FTN_V2_NTheory_Core._u240_u157_u146_u169.{0} :=
  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164

def _u240_u157_u146_u169_u226_u138_u149.{nu_u} :
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} :=
  fun X Y =>
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u151.{nu_u}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} Y))

-- [PROVED | CertMLTT | U(u + 2)] 𝒩↑_commutes_dual
def _u240_u157_u146_u169_u226_u134_u145_commutes_dual.{nu_u} :
    (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    N1.Pair
        (N1.Eq (Type (max 1 (nu_u + 1)))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X))))
        (N1.Eq (Type (max 1 (nu_u + 1)))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{max 1 (nu_u + 1)}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u} X)))) :=
  fun X =>
    ⟨@N1.Eq.refl (Type (max 1 (nu_u + 1)))
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{max 1 (nu_u + 1)}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X))),
      @N1.Eq.refl (Type (max 1 (nu_u + 1)))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{max 1 (nu_u + 1)}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{nu_u}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{nu_u} X)))⟩

def _u240_u157_u146_u169_u226_u134_u145_commutes_dual_staged.{nu_u} := N1.atStage 6
    _u240_u157_u146_u169_u226_u134_u145_commutes_dual.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] 𝒩Build
def _u240_u157_u146_u169Build.{nu_u} :
    (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    (Y : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{nu_u} X Y ->
    (FTN_V2_NTheory_Core.DN.{nu_u}
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} Y) ->
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} Y) ->
    FTN_V2_NTheory_Core.DN.{nu_u} (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} Y :=
  fun X Y m stab nn_px =>
    stab
        (fun
          (npy : FTN_V2_NTheory_Core.Not.{nu_u}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} Y)) => nn_px
          (fun (px : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) => npy ((N1.fst m) px)))

def _u240_u157_u146_u169Build_staged.{nu_u} := N1.atStage 6 _u240_u157_u146_u169Build.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] 𝒩Kill
def _u240_u157_u146_u169Kill.{nu_u} :
    (X : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    (Y : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u}) ->
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{nu_u} X Y ->
    FTN_V2_NTheory_Core.DN.{nu_u} (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) ->
    FTN_V2_NTheory_Core.Not.{nu_u} (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} Y) :=
  fun X Y m nn_px ny =>
    nn_px
        (fun
          (px : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) =>
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{nu_u} Y ((N1.fst m) px) ny)

def _u240_u157_u146_u169Kill_staged.{nu_u} := N1.atStage 6 _u240_u157_u146_u169Kill.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] unrefutable_u0_proves_pi01
-- Unrefutable `U(0)` classifier decides `Pi^0_1`:
def unrefutable_u0_proves_pi01.{nu_u} :
    (check : Nat -> N1.Bool) ->
    (Prov0_Neg : Type nu_u) ->
    (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (check n) N1.Bool.bfalse) -> Prov0_Neg) ->
    FTN_V2_NTheory_Core.Not.{nu_u} Prov0_Neg ->
    (n : Nat) ->
    N1.Eq N1.Bool (check n) N1.Bool.btrue :=
  fun check Prov0_Neg s01 not_ref n =>
    (N1.bool_ind (fun (b : N1.Bool) => N1.Eq N1.Bool (check n) b -> N1.Eq N1.Bool (check n) N1.Bool.btrue)
          (check n) (fun (ht : N1.Eq N1.Bool (check n) N1.Bool.btrue) => ht)
          (fun (hf : N1.Eq N1.Bool (check n) N1.Bool.bfalse) => N1.empty_elim
            (N1.Eq N1.Bool (check n) N1.Bool.btrue)
            (not_ref (s01 (@N1.Sig.mk Nat (fun (n1 : Nat) => N1.Eq N1.Bool (check n1) N1.Bool.bfalse) n hf)))))
        (@N1.Eq.refl N1.Bool (check n))

def unrefutable_u0_proves_pi01_staged.{nu_u} := N1.atStage 6 unrefutable_u0_proves_pi01.{nu_u}

-- 6-Primitive Irreducibility witnesses (`𝒩⊤`, `𝒩⊥`, `𝒩⊗`, `𝒩∘`, `𝒩↑`, `𝒩▸`):
def IsEmptyObj.{nu_u} : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} -> Type nu_u :=
  fun X =>
    N1.Pair (FTN_V2_NTheory_Core.Not.{nu_u} (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X))
        (FTN_V2_NTheory_Core.Not.{nu_u} (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X))

def IsPosOnly.{nu_u} : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} -> Type nu_u :=
  fun X =>
    FTN_V2_NTheory_Core.Not.{nu_u} (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X)

def IsSubSing.{nu_u} : FTN_V2_NTheory_Core._u240_u157_u146_u169.{nu_u} -> Type nu_u :=
  fun X =>
    N1.Pair
        ((a : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) ->
          (b : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) -> N1.Eq
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{nu_u} X) a b)
        ((a : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X) ->
          (b : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X) -> N1.Eq
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{nu_u} X) a b)

def _u240_u157_u146_u169swap2 :
    FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) :=
  ⟨fun s =>
      @N1.sum_ind
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
            (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
          (fun
            (_ : N1.Sum
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))) => N1.Sum N1.Unit N1.Unit) s
          (fun
            (xl : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) => @N1.Sum.inr N1.Unit N1.Unit
            N1.Unit.tt)
          (fun
            (xr : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) => @N1.Sum.inl N1.Unit N1.Unit
            N1.Unit.tt),
    ⟨fun r => r,
      fun p r =>
        N1.empty_elim
            (N1.Eq N1.Empty
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{0}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                ((fun
                    (s : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) => @N1.sum_ind
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                    (fun
                      (_ : N1.Sum
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))) => N1.Sum N1.Unit
                      N1.Unit) s
                    (fun
                      (xl : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) => @N1.Sum.inr N1.Unit
                      N1.Unit N1.Unit.tt)
                    (fun
                      (xr : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) => @N1.Sum.inl N1.Unit
                      N1.Unit N1.Unit.tt)) p) r)
              (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u154_u161.{0}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) p
                ((fun
                    (r1 : FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) => r1) r))) (N1.fst r)⟩⟩

-- [PROVED | CertMLTT | U(1)] 𝒩_generators_irreducible
def _u240_u157_u146_u169_generators_irreducible :
    N1.Pair
        (FTN_V2_NTheory_Core.Not.{0}
          (FTN_V2_NTheory_Core.IsEmptyObj.{0} FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
        (N1.Pair
          (FTN_V2_NTheory_Core.Not.{0}
            (FTN_V2_NTheory_Core.IsPosOnly.{0} FTN_V2_NTheory_Core._u240_u157_u146_u1690))
          (N1.Pair
            (FTN_V2_NTheory_Core.Not.{0}
              (FTN_V2_NTheory_Core.IsSubSing.{0}
                (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
            (N1.Pair
              (N1.Pair
                (FTN_V2_NTheory_Core.Not.{0}
                  (N1.Eq (N1.Sum N1.Unit N1.Unit)
                    ((N1.fst FTN_V2_NTheory_Core._u240_u157_u146_u169swap2)
                      (@N1.Sum.inl
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                          (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                            FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
                    (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
                (N1.Eq (N1.Sum N1.Unit N1.Unit)
                  ((N1.fst
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u136_u152.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                        FTN_V2_NTheory_Core._u240_u157_u146_u169swap2
                        FTN_V2_NTheory_Core._u240_u157_u146_u169swap2))
                    (@N1.Sum.inl
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                        (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))
                  (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
              (N1.Pair
                (FTN_V2_NTheory_Core.Not.{1}
                  (FTN_V2_NTheory_Core.IsSubSing.{1}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
                ((s : Nat) -> N1.Pair
                  (FTN_V2_NTheory_Core.Not.{0}
                    (FTN_V2_NTheory_Core.IsEmptyObj.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                        (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))
                  (FTN_V2_NTheory_Core.Not.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u146.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s
                        (Nat.succ s) FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184.{0} s s
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)))))))) :=
  ⟨fun h => (N1.fst h) N1.Unit.tt,
    ⟨fun h => h N1.Unit.tt,
      ⟨fun h =>
          N1.eq_ind (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)
              (fun (s : N1.Sum N1.Unit N1.Unit)
                (_ : N1.Eq (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt) s) => @N1.sum_ind
                N1.Unit N1.Unit (fun (_ : N1.Sum N1.Unit N1.Unit) => Type 0) s (fun (xl : N1.Unit) => N1.Unit)
                (fun (xr : N1.Unit) => N1.Empty)) N1.Unit.tt (@N1.Sum.inr N1.Unit N1.Unit N1.Unit.tt)
              ((N1.fst h)
                (@N1.Sum.inl
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt)
                (@N1.Sum.inr
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                  (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                      FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt)),
        ⟨⟨fun e =>
              N1.eq_ind (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inr N1.Unit N1.Unit N1.Unit.tt)
                  (fun (s : N1.Sum N1.Unit N1.Unit)
                    (_ : N1.Eq (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inr N1.Unit N1.Unit N1.Unit.tt) s) =>
                    @N1.sum_ind N1.Unit N1.Unit (fun (_ : N1.Sum N1.Unit N1.Unit) => Type 0) s
                    (fun (xl : N1.Unit) => N1.Empty) (fun (xr : N1.Unit) => N1.Unit)) N1.Unit.tt
                  (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt) e,
            @N1.Eq.refl (N1.Sum N1.Unit N1.Unit)
                ((N1.fst
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u136_u152.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u149.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                      FTN_V2_NTheory_Core._u240_u157_u146_u169swap2
                      FTN_V2_NTheory_Core._u240_u157_u146_u169swap2))
                  (@N1.Sum.inl
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164))
                    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u187.{0}
                      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)) N1.Unit.tt))⟩,
          ⟨fun h =>
              N1.eq_ind (N1.Pair (Type 0) N1.Unit)
                  (@N1.Sig.mk (Type 0) (fun (_ : Type 0) => N1.Unit) N1.Unit N1.Unit.tt)
                  (fun (p : N1.Pair (Type 0) N1.Unit)
                    (_ : N1.Eq (N1.Pair (Type 0) N1.Unit)
                      (@N1.Sig.mk (Type 0) (fun (_ : Type 0) => N1.Unit) N1.Unit N1.Unit.tt) p) => N1.fst p)
                  N1.Unit.tt (@N1.Sig.mk (Type 0) (fun (_ : Type 0) => N1.Unit) N1.Empty N1.Unit.tt)
                  ((N1.fst h)
                    (@N1.Sig.mk (Type 0)
                      (fun
                        (_ : Type 0) => FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) N1.Unit N1.Unit.tt)
                    (@N1.Sig.mk (Type 0)
                      (fun
                        (_ : Type 0) => FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                        FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164) N1.Empty N1.Unit.tt)),
            fun s =>
              ⟨fun h =>
                  (N1.fst h)
                      (@N1.Sig.mk (FTN_V2_NTheory_Core.StageLT s (Nat.succ s))
                        (fun
                          (_ : FTN_V2_NTheory_Core.StageLT s (Nat.succ s)) =>
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                          FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                        (@N1.Sig.mk Nat
                          (fun (g : Nat) => N1.Eq Nat (Nat.succ (FTN_V2_NTheory_Core.StageAdd g s))
                            (Nat.succ s)) 0 (@N1.Eq.refl Nat (Nat.succ (FTN_V2_NTheory_Core.StageAdd 0 s))))
                        N1.Unit.tt),
                fun m =>
                  FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184_irreflexive s
                      (N1.fst
                        ((N1.fst m)
                          (@N1.Sig.mk (FTN_V2_NTheory_Core.StageLT s (Nat.succ s))
                            (fun
                              (_ : FTN_V2_NTheory_Core.StageLT s (Nat.succ s)) =>
                              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u129_u186.{0}
                              FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u164)
                            (@N1.Sig.mk Nat
                              (fun (g : Nat) => N1.Eq Nat (Nat.succ (FTN_V2_NTheory_Core.StageAdd g s))
                                (Nat.succ s)) 0
                              (@N1.Eq.refl Nat (Nat.succ (FTN_V2_NTheory_Core.StageAdd 0 s))))
                            N1.Unit.tt)))⟩⟩⟩⟩⟩⟩

def _u240_u157_u146_u169_generators_irreducible_staged := N1.atStage 6
    _u240_u157_u146_u169_generators_irreducible

def _u240_u157_u146_u169_U.{nu_u} : FTN_V2_NTheory_Core._u240_u157_u146_u169.{max 1 (nu_u + 1)} :=
  ⟨Type nu_u, ⟨FTN_V2_NTheory_Core.Not.{max 1 (nu_u + 1)} (Type nu_u), fun A nA => nA A⟩⟩

end FTN_V2_NTheory_Core

end

/-! # Trajectories and the six generators

The following development uses the polarized carriers and witness terms
above directly, in the same prelude. No generated declaration is replaced.
-/

/-! ## The action language. Storage retains a sequence. Interaction executes it. -/
namespace FTN.Action
noncomputable section
set_option genCtorIdx false
set_option bootstrap.genMatcherCode false

inductive Tree where
  | yes | no
  | lift (x : Tree)
  | tick (x : Tree)
  | par (x y : Tree)
  | seq (x y : Tree)

open Tree

def dual : Tree → Tree :=
  Tree.rec no yes (fun _ => lift) (fun _ => tick) (fun _ _ => par) (fun _ _ a b => seq b a)

def evolve : Tree → Tree :=
  Tree.rec (tick yes) (tick no) (fun _ => lift) (fun _ => tick) (fun _ _ => par) (fun _ _ => seq)

def act : Tree → Tree → Tree :=
  Tree.rec (fun x => x) dual (fun _ a x => lift (a x)) (fun _ a x => tick (a x))
    (fun _ _ a b x => par (a x) (b x)) (fun _ _ a b x => a (b x))

theorem unique (f : Tree → Tree) (a : Eq (f yes) (tick yes)) (b : Eq (f no) (tick no))
    (l : ∀ x, Eq (f (lift x)) (lift (f x))) (k : ∀ x, Eq (f (tick x)) (tick (f x)))
    (p : ∀ x y, Eq (f (par x y)) (par (f x) (f y)))
    (s : ∀ x y, Eq (f (seq x y)) (seq (f x) (f y))) : ∀ x, Eq (f x) (evolve x) :=
  Tree.rec a b (fun x h => (l x).trans (congrArg lift h)) (fun x h => (k x).trans (congrArg tick h))
    (fun x y h g => (p x y).trans (congrArg2 par h g)) (fun x y h g => (s x y).trans (congrArg2 seq h g))

theorem evolveDual : ∀ x, Eq (evolve (dual x)) (dual (evolve x)) :=
  Tree.rec (Eq.refl _) (Eq.refl _) (fun _ => congrArg lift) (fun _ => congrArg tick)
    (fun _ _ => congrArg2 par) (fun _ _ h g => congrArg2 seq g h)

theorem evolveAct : ∀ a x, Eq (evolve (act a x)) (act a (evolve x)) :=
  Tree.rec (fun _ => Eq.refl _) evolveDual (fun _ h x => congrArg lift (h x))
    (fun _ h x => congrArg tick (h x)) (fun _ _ h g x => congrArg2 par (h x) (g x))
    (fun a b h g x => (h (act b x)).trans (congrArg (act a) (g x)))

def advance (n : Nat) (x : Tree) : Tree := Nat.rec x (fun _ => evolve) n

theorem advanceMap (f : Tree → Tree) (h : ∀ x, Eq (evolve (f x)) (f (evolve x))) (x : Tree) :
    ∀ n, Eq (advance n (f x)) (f (advance n x)) :=
  Nat.rec (Eq.refl _) (fun n e => (congrArg evolve e).trans (h (advance n x)))

theorem advancePair (f : Tree → Tree → Tree)
    (h : ∀ x y, Eq (evolve (f x y)) (f (evolve x) (evolve y))) (x y : Tree) :
    ∀ n, Eq (advance n (f x y)) (f (advance n x) (advance n y)) :=
  Nat.rec (Eq.refl _) (fun n e => (congrArg evolve e).trans (h (advance n x) (advance n y)))

theorem throughAction (n : Nat) (a x : Tree) : Eq (advance n (act a x)) (act a (advance n x)) :=
  advanceMap (act a) (evolveAct a) x n

/- Any associative interpretation identifies both signs, hence all dual pairs. -/
theorem collapse {R : Type _} (m : R → R → R)
    (assoc : ∀ a b c, Eq (m (m a b) c) (m a (m b c)))
    (f : Tree → R) (pres : ∀ a b, Eq (f (act a b)) (m (f a) (f b))) :
    And (Eq (f yes) (f no)) (∀ x, Eq (f (dual x)) (f x)) :=
  let t := seq yes yes
  let e : Eq (f yes) (f no) :=
    (pres (act no t) yes).trans ((congrArg (fun a => m a (f yes)) (pres no t)).trans
      ((assoc (f no) (f t) (f yes)).trans ((congrArg (m (f no)) (pres t yes).symm).trans
        (pres no (act t yes)).symm)))
  And.intro e (fun x => (pres no x).trans
    ((congrArg (fun a => m a (f x)) e.symm).trans (pres yes x).symm))

theorem noFaithful {R : Type _} (m : R → R → R)
    (assoc : ∀ a b c, Eq (m (m a b) c) (m a (m b c)))
    (f : Tree → R) (pres : ∀ a b, Eq (f (act a b)) (m (f a) (f b))) :
    Not (∀ a b, Eq (f a) (f b) → Eq a b) :=
  fun inj => @Eq.ndrec Tree yes
    (Tree.rec (motive := fun _ => Prop) True False (fun _ _ => True) (fun _ _ => True)
      (fun _ _ _ _ => True) (fun _ _ _ _ => True))
    True.intro no (inj yes no (collapse m assoc f pres).left)

inductive Sample where
  | fixed (n : Nat)
  | live (initial : Nat)

def Sample.age (t : Nat) : Sample → Nat := Sample.rec id (Nat.add t)
def Sample.later : Sample → Sample :=
  Sample.rec (fun n => Sample.fixed (Nat.succ n)) (fun n => Sample.live (Nat.succ n))

theorem Sample.succ (t : Nat) : ∀ p, Eq (age t (later p)) (Nat.succ (age t p)) :=
  Sample.rec (fun _ => Eq.refl _) (fun _ => Eq.refl _)

inductive Expr (I : Type) where
  | var (i : I)
  | neg
  | up (a : Expr I)
  | both (a b : Expr I)
  | chain (a b : Expr I)
  | step (a : Expr I)
  | apply (a b : Expr I)

inductive Body (I : Type) where
  | input (i : I) (p : Sample)
  | reference (p : Sample)
  | neg
  | up (a : Body I)
  | both (a b : Body I)
  | chain (a b : Body I)
  | apply (a b : Body I)

variable {I : Type}

def eval (x : I → Tree) : Expr I → Tree :=
  Expr.rec x no (fun _ => lift) (fun _ _ => par) (fun _ _ => seq) (fun _ => evolve) (fun _ _ => act)

def run (x : I → Tree) (t : Nat) : Body I → Tree :=
  Body.rec (fun i p => advance (p.age t) (x i)) (fun p => advance (p.age t) (act no no))
    no (fun _ => lift) (fun _ _ => par) (fun _ _ => seq) (fun _ _ => act)

def compile : Expr I → Sample → Body I :=
  Expr.rec Body.input (fun p => Body.apply Body.neg (Body.reference p))
    (fun _ a p => Body.up (a p)) (fun _ _ a b p => Body.both (a p) (b p))
    (fun _ _ a b p => Body.chain (a p) (b p)) (fun _ a p => a p.later)
    (fun _ _ a b p => Body.apply (a (Sample.fixed 0)) (b p))

/- The compiled body is independent of the assignment and of global time. -/
theorem correct (x : I → Tree) (t : Nat) :
    ∀ (e : Expr I) (p : Sample), Eq (run x t (compile e p)) (advance (p.age t) (eval x e)) :=
  Expr.rec (fun _ _ => Eq.refl _)
    (fun p => (throughAction (p.age t) no yes).symm)
    (fun a h p => (congrArg lift (h p)).trans
      (advanceMap lift (fun _ => Eq.refl _) (eval x a) (p.age t)).symm)
    (fun a b h g p => (congrArg2 par (h p) (g p)).trans
      (advancePair par (fun _ _ => Eq.refl _) (eval x a) (eval x b) (p.age t)).symm)
    (fun a b h g p => (congrArg2 seq (h p) (g p)).trans
      (advancePair seq (fun _ _ => Eq.refl _) (eval x a) (eval x b) (p.age t)).symm)
    (fun a h p => (h p.later).trans
      ((congrArg (fun n => advance n (eval x a)) (Sample.succ t p)).trans
        (advanceMap evolve (fun _ => Eq.refl _) (eval x a) (p.age t)).symm))
    (fun a b h g p => (congrArg2 act (h (Sample.fixed 0)) (g p)).trans
      (throughAction (p.age t) (eval x a) (eval x b)).symm)

theorem trajectory (e : Expr I) (x : I → Tree) (t : Nat) :
    Eq (run x t (compile e (Sample.live 0))) (advance t (eval x e)) :=
  correct x t e (Sample.live 0)

end
end FTN.Action

namespace FTN.Action
noncomputable section
open Tree

/- Recognize the unit clock using only the five operations, equality
   and quantification over stored constructions. Read yes as act no no. -/
structure Unary (x : Tree) : Prop where
  positive : Ne x (act no no)
  negative : Ne x no
  single : ∀ a b, Ne x (par a b)
  unordered : ∀ a b, Ne x (seq a b)

theorem unaryCases {P : Tree → Prop}
    (l : ∀ a, P (lift a)) (t : ∀ a, P (tick a)) :
    ∀ x, Unary x → P x :=
  fun x => Tree.casesOn (motive := fun v => Unary v → P v) x
    (fun h => False.elim (h.positive (Eq.refl _))) (fun h => False.elim (h.negative (Eq.refl _)))
    (fun a _ => l a) (fun a _ => t a)
    (fun a b h => False.elim (h.single a b (Eq.refl _)))
    (fun a b h => False.elim (h.unordered a b (Eq.refl _)))

def isUnary : Tree → Prop :=
  Tree.rec False False (fun _ _ => True) (fun _ _ => True)
    (fun _ _ _ _ => False) (fun _ _ _ _ => False)

theorem unary {x} (h : isUnary x) : Unary x :=
  ⟨fun e => Eq.subst (motive := isUnary) e h, fun e => Eq.subst (motive := isUnary) e h,
   fun _ _ e => Eq.subst (motive := isUnary) e h, fun _ _ e => Eq.subst (motive := isUnary) e h⟩

def child (x : Tree) : Tree := Tree.casesOn x yes no id id par seq

def Plain : Tree → Prop :=
  Tree.rec True True (fun _ => id) (fun _ => id) (fun _ _ => And) (fun _ _ _ _ => False)

theorem plainDual : ∀ x, Plain x → Plain (dual x) :=
  Tree.rec id id (fun _ => id) (fun _ => id)
    (fun _ _ l r h => ⟨l h.left,r h.right⟩) (fun _ _ _ _ => id)

theorem plainAct : ∀ a b, Plain b → Plain (act a b) :=
  Tree.rec (fun _ => id) plainDual (fun _ => id) (fun _ => id)
    (fun _ _ l r b h => ⟨l b h,r b h⟩) (fun _ _ f g b h => f _ (g b h))

/- Acting on the blank must preserve the prefix. The second test rules
   out a concealed polarity reversal. -/
def Clean (a : Tree) := And (Eq (act a yes) a)
  (Eq (act (act a (seq yes yes)) yes) (act a yes))

def Atom (x : Tree) := And (Unary x)
  (∀ a, Unary a → ∀ b, Clean a → Eq (act a b) x → Eq b yes)

def leaf : Tree → Prop :=
  Tree.rec True False (fun _ _ => False) (fun _ _ => False)
    (fun _ _ _ _ => False) (fun _ _ _ _ => False)

theorem leafOnly {x} (e : Eq x yes) : leaf x :=
  Eq.subst (motive := leaf) e.symm True.intro

theorem bottom (b : Tree) : ∀ a, Clean a → Eq (act a b) yes → Eq b yes :=
  fun a => Tree.casesOn (motive := fun v => Clean v → Eq (act v b) yes → Eq b yes) a
    (fun _ e => e) (fun h _ => False.elim (leafOnly h.right.symm))
    (fun _ _ e => False.elim (leafOnly e)) (fun _ _ e => False.elim (leafOnly e))
    (fun _ _ _ e => False.elim (leafOnly e))
    (fun l r h _ => False.elim (Eq.subst (motive := Plain) h.left (plainAct (seq l r) yes True.intro)))

theorem atomic {x} (u : Unary x) (e : Eq (child x) yes) : Atom x :=
  And.intro u (unaryCases (P := fun a => ∀ b, Clean a → Eq (act a b) x → Eq b yes)
    (fun a b h k => bottom b a ⟨congrArg child h.left,congrArg child h.right⟩
      ((congrArg child k).trans e))
    (fun a b h k => bottom b a ⟨congrArg child h.left,congrArg child h.right⟩
      ((congrArg child k).trans e)))

theorem atoms : ∀ x, Atom x → Or (Eq x (lift yes)) (Eq x (tick yes)) :=
  fun x h => unaryCases (P := fun z => Atom z → Or (Eq z (lift yes)) (Eq z (tick yes)))
    (fun a k => Or.inl (congrArg lift (k.right (lift yes)
      (unary True.intro) a ⟨Eq.refl _, Eq.refl _⟩ (Eq.refl _))))
    (fun a k => Or.inr (congrArg tick (k.right (tick yes)
      (unary True.intro) a ⟨Eq.refl _, Eq.refl _⟩ (Eq.refl _)))) x h.left h

structure Update (f : Tree → Tree) : Prop where
  first : Atom (f (act no no))
  other : Ne (f (act no no)) (lift (act no no))
  par : ∀ x y, Eq (f (Tree.par x y)) (Tree.par (f x) (f y))
  seq : ∀ x y, Eq (f (Tree.seq x y)) (Tree.seq (f x) (f y))
  action : ∀ a x, Eq (f (act a x)) (act a (f x))

theorem intrinsic : Update evolve :=
  ⟨atomic (unary True.intro) (Eq.refl _),
   fun e => Eq.subst (motive := Tree.rec (motive := fun _ => Prop) False False (fun _ _ => False) (fun _ _ => True)
     (fun _ _ _ _ => False) (fun _ _ _ _ => False)) e True.intro,
   fun _ _ => Eq.refl _,fun _ _ => Eq.refl _,evolveAct⟩

theorem clock {f} (h : Update f) : ∀ x, Eq (f x) (evolve x) :=
  let e : Eq (f yes) (tick yes) :=
    Or.rec (fun p => False.elim (h.other p)) id (atoms _ h.first)
  unique f e ((h.action no yes).trans (congrArg (act no) e))
    (h.action (lift yes)) (h.action (tick yes)) h.par h.seq

end
end FTN.Action

namespace FTN.Action
noncomputable section
open Tree

/- Every tree can be built from a closed expression. In particular a
   stored mark on a whole subtree differs from evolving that subtree. -/
def build : Tree → Expr N1.Empty :=
  let e := Expr.apply Expr.neg Expr.neg
  Tree.rec e Expr.neg (fun _ => Expr.up) (fun _ => Expr.apply (Expr.step e))
    (fun _ _ => Expr.both) (fun _ _ => Expr.chain)

def closed : N1.Empty → Tree := N1.Empty.rec

theorem generates : ∀ x, Eq (eval closed (build x)) x :=
  Tree.rec (Eq.refl _) (Eq.refl _) (fun _ => congrArg lift) (fun _ => congrArg tick)
    (fun _ _ => congrArg2 par) (fun _ _ => congrArg2 seq)

/- A change of representation is only asked to respect the four
   structures and interaction. No clause mentions evolution. -/
structure Preserves (f : Tree → Tree) : Prop where
  seed : Eq (f no) no
  up : ∀ x, Eq (f (lift x)) (lift (f x))
  pair : ∀ x y, Eq (f (par x y)) (par (f x) (f y))
  order : ∀ x y, Eq (f (seq x y)) (seq (f x) (f y))
  apply : ∀ x y, Eq (f (act x y)) (act (f x) (f y))

namespace Preserves
variable {f g : Tree → Tree}

theorem blank (h : Preserves f) : Eq (f yes) yes :=
  (h.apply no no).trans (congrArg2 act h.seed h.seed)

theorem determined (h : Preserves f) (k : Preserves g)
    (c : Eq (f (tick yes)) (g (tick yes))) : ∀ x, Eq (f x) (g x) :=
  Tree.rec (h.blank.trans k.blank.symm) (h.seed.trans k.seed.symm)
    (fun x a => (h.up x).trans ((congrArg lift a).trans (k.up x).symm))
    (fun x a => (h.apply (tick yes) x).trans
      ((congrArg2 act c a).trans (k.apply (tick yes) x).symm))
    (fun x y a b => (h.pair x y).trans ((congrArg2 par a b).trans (k.pair x y).symm))
    (fun x y a b => (h.order x y).trans ((congrArg2 seq a b).trans (k.order x y).symm))

theorem clean (h : Preserves f) {a} (u : Clean a) : Clean (f a) :=
  let y := h.blank
  let z := (h.order yes yes).trans (congrArg2 seq y y)
  let run := fun {x y v w} (a : Eq (f x) v) (b : Eq (f y) w) =>
    (h.apply x y).trans (congrArg2 act a b)
  let e := run (Eq.refl (f a)) y
  ⟨e.symm.trans (congrArg f u.left),
    (run (run (Eq.refl (f a)) z) y).symm.trans ((congrArg f u.right).trans e)⟩

theorem unaryImage (k : Preserves g) (l : ∀ x, Eq (g (f x)) x)
    {a} (u : Unary a) : Unary (f a) :=
  let back := fun {x} (e : Eq (f a) x) => (l a).symm.trans (congrArg g e)
  ⟨fun e => u.positive ((back e).trans k.blank),
   fun e => u.negative ((back e).trans k.seed),
   fun x y e => u.single _ _ ((back e).trans (k.pair x y)),
   fun x y e => u.unordered _ _ ((back e).trans (k.order x y))⟩

theorem atomImage (h : Preserves f) (k : Preserves g)
    (l : ∀ x, Eq (g (f x)) x) (r : ∀ x, Eq (f (g x)) x)
    {x} (u : Atom x) : Atom (f x) :=
  ⟨unaryImage k l u.left, fun a w b c e =>
    let d := u.right (g a) (unaryImage h r w) (g b) (k.clean c)
      ((k.apply a b).symm.trans ((congrArg g e).trans (l x)))
    (r b).symm.trans ((congrArg f d).trans h.blank)⟩

theorem rigid (h : Preserves f) (k : Preserves g)
    (l : ∀ x, Eq (g (f x)) x) (r : ∀ x, Eq (f (g x)) x) : ∀ x, Eq (f x) x :=
  let a : Atom (tick yes) := atomic (unary True.intro) (Eq.refl _)
  let c : Eq (f (tick yes)) (tick yes) :=
    Or.rec (fun e => False.elim (intrinsic.other
      ((l (tick yes)).symm.trans ((congrArg g e).trans
        ((k.up yes).trans (congrArg lift k.blank)))))) id (atoms _ (atomImage h k l r a))
  let i : Preserves id := ⟨Eq.refl _,fun _ => Eq.refl _,fun _ _ => Eq.refl _,
    fun _ _ => Eq.refl _,fun _ _ => Eq.refl _⟩
  determined h i c

end Preserves
end
end FTN.Action

/-! ## What changes when samples of time are supplied? -/
namespace FTN.Action
noncomputable section
open Tree

def probe : Expr Unit :=
  .apply (.step (.var Unit.unit)) (.up (.both .neg (.chain (.var Unit.unit) .neg)))

namespace Basis
variable (N L P S A : Prop)

/- The five permissions constrain only gates. Wire samples are unrestricted. -/
def allowed {I : Type} : Body I → Prop :=
  Body.rec (fun _ _ => True) (fun _ => True) N (fun _ => And L)
    (fun _ _ h g => And P (And h g)) (fun _ _ h g => And S (And h g))
    (fun _ _ h g => And A (And h g))

def lifted : Tree → Prop :=
  Tree.rec False False (fun _ _ => True) (fun _ _ => False)
    (fun _ _ _ _ => False) (fun _ _ _ _ => False)

/- A sampled positive wire can never put a tick directly above a lift. -/
def valid (T : Prop) : Tree → Prop :=
  Tree.rec True N (fun _ => And L) (fun x => And (And T (lifted x → A)))
    (fun _ _ h g => And P (And h g)) (fun _ _ h g => And S (And h g))

theorem wire : ∀ n, And (valid N L P S A True (advance n yes)) (lifted (advance n yes) → A) :=
  Nat.rec (And.intro True.intro False.elim) (fun n h =>
    @Eq.ndrec Tree (tick (advance n yes)) (fun x => And (valid N L P S A True x) (lifted x → A))
      (And.intro (And.intro (And.intro True.intro h.right) h.left) False.elim) (advance (Nat.succ n) yes)
      ((advanceMap tick (fun _ => Eq.refl _) yes n).symm.trans (advanceMap evolve (fun _ => Eq.refl _) yes n)))

theorem flip (T : Prop) (a : A) (n : N) : ∀ x, valid N L P S A T x → valid N L P S A T (dual x) :=
  Tree.rec (fun _ => n) (fun _ => True.intro)
    (fun _ f h => And.intro h.left (f h.right))
    (fun _ f h => And.intro (And.intro h.left.left (fun _ => a)) (f h.right))
    (fun _ _ f g h => And.intro h.left (And.intro (f h.right.left) (g h.right.right)))
    (fun _ _ f g h => And.intro h.left (And.intro (g h.right.right) (f h.right.left)))

theorem interact (T : Prop) (a : A) : ∀ x, valid N L P S A T x → ∀ y, valid N L P S A T y → valid N L P S A T (act x y) :=
  Tree.rec (fun _ _ h => h) (flip N L P S A T a)
    (fun _ f h y k => And.intro h.left (f h.right y k))
    (fun _ f h y k => And.intro (And.intro h.left.left (fun _ => a)) (f h.right y k))
    (fun _ _ f g h y k => And.intro h.left (And.intro (f h.right.left y k) (g h.right.right y k)))
    (fun _ _ f g h y k => f h.right.left _ (g h.right.right y k))

theorem sound {I : Type} (t : Nat) :
    ∀ b : Body I, allowed N L P S A b → valid N L P S A True (run (fun _ => yes) t b) :=
  Body.rec (fun _ p _ => (wire N L P S A (p.age t)).left)
    (fun p _ => (wire N L P S A (p.age t)).left) id
    (fun _ f h => And.intro h.left (f h.right))
    (fun _ _ f g h => And.intro h.left (And.intro (f h.right.left) (g h.right.right)))
    (fun _ _ f g h => And.intro h.left (And.intro (f h.right.left) (g h.right.right)))
    (fun _ _ f g h => interact N L P S A True h.left _ (f h.right.left) _ (g h.right.right))

theorem necessary (b : Body Unit) (h : allowed N L P S A b)
    (e : Eq (run (fun _ => yes) 0 b) (eval (fun _ => yes) probe)) :
    And N (And L (And P (And S A))) :=
  let k := Eq.subst (motive := valid N L P S A True) e (sound N L P S A 0 b h)
  let p := k.right.right
  And.intro p.right.left (And.intro k.right.left (And.intro p.left
    (And.intro p.right.right.left (k.left.right True.intro))))

inductive Realizable (N L P S A : Prop) {I : Type} (e : Expr I) : Prop where
  | via (b : Body I) (h : allowed N L P S A b)
      (ok : ∀ x t, Eq (run x t b) (advance t (eval x e)))

def Universal : Prop := ∀ {I : Type} (e : Expr I), Realizable N L P S A e

theorem exactBasis :
    And (Universal N L P S A → And N (And L (And P (And S A))))
        (And N (And L (And P (And S A))) → Universal N L P S A) :=
  And.intro
    (fun all => Realizable.rec (e := probe) (motive := fun _ => And N (And L (And P (And S A))))
      (fun b h ok => necessary N L P S A b h (ok (fun _ => yes) 0)) (all probe))
    (fun full {I} e =>
      let all : ∀ b : Body I, allowed N L P S A b :=
        Body.rec (fun _ _ => True.intro) (fun _ => True.intro) full.left
          (fun _ => And.intro full.right.left)
          (fun _ _ h g => And.intro full.right.right.left (And.intro h g))
          (fun _ _ h g => And.intro full.right.right.right.left (And.intro h g))
          (fun _ _ h g => And.intro full.right.right.right.right (And.intro h g))
      Realizable.via (compile e (.live 0)) (all _) (trajectory e))

/- With plain inputs the same open expression forces the sixth operation.
   A leaf update can never create a new tick immediately above a lift. -/
def permitted (T : Prop) {I : Type} : Expr I → Prop :=
  Expr.rec (fun _ => True) N (fun _ => And L)
    (fun _ _ h g => And P (And h g)) (fun _ _ h g => And S (And h g))
    (fun _ => And T) (fun _ _ h g => And A (And h g))

theorem liftBack : ∀ x, lifted (evolve x) → lifted x :=
  Tree.rec id id (fun _ _ => id) (fun _ _ => id) (fun _ _ _ _ => id) (fun _ _ _ _ => id)

theorem advanceValid (T : Prop) (t : T) :
    ∀ x, valid N L P S A T x → valid N L P S A T (evolve x) :=
  Tree.rec (fun h => ⟨⟨t,False.elim⟩,h⟩) (fun h => ⟨⟨t,False.elim⟩,h⟩)
    (fun _ f h => ⟨h.left,f h.right⟩)
    (fun x f h => ⟨⟨t,fun l => h.left.right (liftBack x l)⟩,f h.right⟩)
    (fun _ _ f g h => ⟨h.left, f h.right.left, g h.right.right⟩)
    (fun _ _ f g h => ⟨h.left, f h.right.left, g h.right.right⟩)

theorem raw (T : Prop) {I : Type} :
    ∀ e : Expr I, permitted N L P S A T e → valid N L P S A T (eval (fun _ => yes) e) :=
  Expr.rec (fun _ _ => True.intro) id
    (fun _ f h => ⟨h.left,f h.right⟩)
    (fun _ _ f g h => ⟨h.left, f h.right.left, g h.right.right⟩)
    (fun _ _ f g h => ⟨h.left, f h.right.left, g h.right.right⟩)
    (fun _ f h => advanceValid N L P S A T h.left _ (f h.right))
    (fun _ _ f g h => interact N L P S A T h.left _ (f h.right.left) _ (g h.right.right))

theorem sixNecessary (T : Prop) (e : Expr Unit) (h : permitted N L P S A T e)
    (eq : Eq (eval (fun _ => yes) e) (eval (fun _ => yes) probe)) :
    And N (And L (And P (And S (And A T)))) :=
  let k := Eq.subst (motive := valid N L P S A T) eq (raw N L P S A T e h)
  let p := k.right.right
  ⟨p.right.left, k.right.left, p.left, p.right.right.left, k.left.right True.intro, k.left.left⟩

end Basis
end
end FTN.Action

/-! ## Unique decomposition into origin and age -/
namespace FTN.Action
noncomputable section
set_option genCtorIdx false
set_option bootstrap.genMatcherCode false
open Tree

/- A predecessor must remove one terminal tick from every branch. -/
inductive Step where
  | stop
  | go (x : Tree)

namespace Step
def map (f : Tree → Tree) : Step → Step := Step.rec stop (fun x => go (f x))
def pair (f : Tree → Tree → Tree) (a b : Step) : Step :=
  Step.rec stop (fun x => map (f x) b) a

def mark (x : Tree) (s : Step) : Step :=
  Tree.casesOn x (go yes) (go no) (fun _ => map tick s) (fun _ => map tick s)
    (fun _ _ => map tick s) (fun _ _ => map tick s)

def scan : Tree → Step :=
  Tree.rec stop stop (fun _ => map lift) mark (fun _ _ => pair par) (fun _ _ => pair seq)

theorem markEvolve : ∀ x, Eq (mark (evolve x) (go x)) (go (tick x)) :=
  Tree.rec (Eq.refl _) (Eq.refl _) (fun _ _ => Eq.refl _) (fun _ _ => Eq.refl _)
    (fun _ _ _ _ => Eq.refl _) (fun _ _ _ _ => Eq.refl _)

theorem scanEvolve : ∀ x, Eq (scan (evolve x)) (go x) :=
  Tree.rec (Eq.refl _) (Eq.refl _) (fun _ => congrArg (map lift))
    (fun x h => (congrArg (mark (evolve x)) h).trans (markEvolve x))
    (fun _ _ => congrArg2 (pair par)) (fun _ _ => congrArg2 (pair seq))

def valid (x : Tree) : Step → Prop := Step.rec True (fun y => Eq x (evolve y))

theorem mapValid (f : Tree → Tree) (h : ∀ x, Eq (f (evolve x)) (evolve (f x))) (x : Tree) :
    ∀ s, valid x s → valid (f x) (map f s) :=
  Step.rec (fun _ => True.intro) (fun y e => (congrArg f e).trans (h y))

theorem markValid : ∀ x s, valid x s → valid (tick x) (mark x s) :=
  let k := mapValid tick (fun _ => Eq.refl _)
  Tree.rec (fun _ _ => Eq.refl _) (fun _ _ => Eq.refl _)
    (fun x _ => k (lift x)) (fun x _ => k (tick x))
    (fun x y _ _ => k (par x y)) (fun x y _ _ => k (seq x y))

theorem pairValid (f : Tree → Tree → Tree)
    (h : ∀ x y, Eq (f (evolve x) (evolve y)) (evolve (f x y))) (x y : Tree) :
    ∀ a b, valid x a → valid y b → valid (f x y) (pair f a b) :=
  Step.rec (fun _ _ _ => True.intro)
    (fun u => Step.rec (fun _ _ => True.intro)
      (fun v e d => (congrArg2 f e d).trans (h u v)))

theorem sound : ∀ x, valid x (scan x) :=
  Tree.rec True.intro True.intro (fun x => mapValid lift (fun _ => Eq.refl _) x (scan x))
    (fun x => markValid x (scan x))
    (fun x y => pairValid par (fun _ _ => Eq.refl _) x y (scan x) (scan y))
    (fun x y => pairValid seq (fun _ _ => Eq.refl _) x y (scan x) (scan y))

end Step
open Step

def First (x : Tree) := ∀ y, Ne x (evolve y)

theorem stopped (x : Tree) (h : Eq (scan x) stop) : First x :=
  fun y e => @Eq.ndrec Step stop (Step.rec (motive := fun _ => Prop) True (fun _ => False)) True.intro (go y)
    (h.symm.trans ((congrArg scan e).trans (scanEvolve y)))

theorem cancel {x y : Tree} (h : Eq (evolve x) (evolve y)) : Eq x y :=
  congrArg (Step.rec (motive := fun _ => Tree) yes id)
    ((scanEvolve x).symm.trans ((congrArg scan h).trans (scanEvolve y)))

/- The leftmost path alone bounds the number of successful scans. -/
def bound : Tree → Nat :=
  Tree.rec 0 0 (fun _ => id) (fun _ => Nat.succ) (fun _ _ a _ => a) (fun _ _ a _ => a)

theorem boundStep : ∀ x, Eq (bound (evolve x)) (Nat.succ (bound x)) :=
  Tree.rec (Eq.refl _) (Eq.refl _) (fun _ => id) (fun _ => congrArg Nat.succ)
    (fun _ _ h _ => h) (fun _ _ h _ => h)

structure State where
  origin : Tree
  first : First origin
  age : Nat

def State.read (s : State) := advance s.age s.origin
def State.next (s : State) := State.mk s.origin s.first (Nat.succ s.age)

structure Factor (x : Tree) where
  state : State
  exact : Eq state.read x

def split (x : Tree) (k : ∀ y, Eq x (evolve y) → Factor y) : Factor x :=
  Step.rec (motive := fun s => Eq (scan x) s → valid x s → Factor x)
    (fun h _ => Factor.mk (State.mk x (stopped x h) 0) (Eq.refl _))
    (fun y _ e => Factor.mk (k y e).state.next (Eq.trans (congrArg evolve (k y e).exact) e.symm))
    (scan x) (Eq.refl _) (sound x)

def factorAux : ∀ (n : Nat) (x : Tree), Eq (bound x) n → Factor x :=
  Nat.rec
    (fun x h => split x (fun y e => False.elim
      (@Eq.ndrec Nat 0 (Nat.rec (motive := fun _ => Prop) True (fun _ _ => False)) True.intro
        (Nat.succ (bound y)) (h.symm.trans ((congrArg bound e).trans (boundStep y))))))
    (fun _ ih x h => split x (fun y e => ih y
      (congrArg (Nat.rec (motive := fun _ => Nat) 0 (fun m _ => m))
        ((boundStep y).symm.trans ((congrArg bound e.symm).trans h)))))

def factor (x : Tree) := factorAux (bound x) x (Eq.refl _)
def coordinates (x : Tree) := (factor x).state
def origin (x : Tree) := (coordinates x).origin
def age (x : Tree) := (coordinates x).age

theorem originFirst (x : Tree) : First (origin x) := (coordinates x).first
theorem reconstruct (x : Tree) : Eq (advance (age x) (origin x)) x := (factor x).exact

theorem uniqueOrigin {x y : Tree} (hx : First x) (hy : First y) :
    ∀ n m, Eq (advance n x) (advance m y) → And (Eq x y) (Eq n m) :=
  Nat.rec
    (Nat.rec (fun e => And.intro e (Eq.refl _)) (fun m _ e => False.elim (hx (advance m y) e)))
    (fun n ih => Nat.rec (fun e => False.elim (hy (advance n x) e.symm))
      (fun m _ e => And.intro (ih m (cancel e)).left (congrArg Nat.succ (ih m (cancel e)).right)))

theorem recover (x : Tree) (h : First x) (n : Nat) :
    And (Eq (origin (advance n x)) x) (Eq (age (advance n x)) n) :=
  uniqueOrigin (originFirst (advance n x)) h (age (advance n x)) n (reconstruct (advance n x))

theorem State.ext {s r : State} (a : Eq s.origin r.origin) (b : Eq s.age r.age) : Eq s r :=
  Eq.ndrec (motive := fun x => ∀ h : First x, Eq s (State.mk x h r.age))
    (fun h => Eq.ndrec (motive := fun n => Eq s (State.mk s.origin h n)) (Eq.refl _) b) a r.first

theorem readCoordinates (x : Tree) : Eq (coordinates x).read x := reconstruct x

theorem coordinatesRead (s : State) : Eq (coordinates s.read) s :=
  State.ext (recover s.origin s.first s.age).left (recover s.origin s.first s.age).right

theorem coordinatesEvolve (x : Tree) : Eq (coordinates (evolve x)) (coordinates x).next :=
  (congrArg (fun y => coordinates (evolve y)) (readCoordinates x).symm).trans
    (coordinatesRead (coordinates x).next)

theorem originEvolve (x : Tree) : Eq (origin (evolve x)) (origin x) :=
  congrArg (a2 := (coordinates x).next) State.origin (coordinatesEvolve x)

theorem ageEvolve (x : Tree) : Eq (age (evolve x)) (Nat.succ (age x)) :=
  congrArg State.age (coordinatesEvolve x)

end
end FTN.Action

namespace FTN.Action
noncomputable section

/- One entry for every orbit. An entry consists of another origin and
   a delay. Every map that commutes with passage of time has this form. -/
structure Seed where
  tree : Tree
  first : First tree

def base (x : Tree) : Seed := ⟨origin x, originFirst x⟩
def Table := Seed → State
def record (f : Tree → Tree) : Table := fun a => coordinates (f a.tree)
def play (r : Table) (x : Tree) := advance (age x) (r (base x)).read
def Commutes (f : Tree → Tree) := ∀ x, Eq (evolve (f x)) (f (evolve x))

theorem Seed.ext {a b : Seed} (e : Eq a.tree b.tree) : Eq a b :=
  Eq.ndrec (motive := fun x => ∀ h : First x, Eq a (Seed.mk x h)) (fun _ => Eq.refl _) e b.first

theorem baseSeed (a : Seed) : Eq (base a.tree) a :=
  Seed.ext (recover a.tree a.first 0).left

theorem playSeed (r : Table) (a : Seed) : Eq (play r a.tree) (r a).read :=
  congrArg2 (a2 := 0) (b2 := (r a).read) advance (recover a.tree a.first 0).right (congrArg (fun z => (r z).read) (baseSeed a))

theorem playCommutes (r : Table) : Commutes (play r) :=
  fun x => (congrArg2 advance (ageEvolve x)
    (congrArg (fun z => (r z).read) (Seed.ext (a := base (evolve x)) (b := base x) (originEvolve x)))).symm

theorem playRecord {f : Tree → Tree} (h : Commutes f) (x : Tree) : Eq (play (record f) x) (f x) :=
  (congrArg (advance (age x)) (readCoordinates (f (origin x)))).trans
    ((advanceMap f h (origin x) (age x)).trans (congrArg f (reconstruct x)))

theorem recordPlay (r : Table) (a : Seed) : Eq (record (play r) a) (r a) :=
  (congrArg coordinates (playSeed r a)).trans (coordinatesRead (r a))

theorem atAge (s : State) (n : Nat) :
    Eq (advance n s.read) (advance (Nat.add s.age n) s.origin) :=
  Nat.rec (Eq.refl _) (fun _ h => congrArg evolve h) n

theorem shift {f : Tree → Tree} (h : Commutes f) (x : Tree) :
    let entry := record f (base x)
    Eq (coordinates (f x)) (State.mk entry.origin entry.first (Nat.add entry.age (age x))) :=
  let e := record f (base x)
  (congrArg coordinates ((playRecord h x).symm.trans (atAge e (age x)))).trans
    (coordinatesRead ⟨e.origin,e.first,Nat.add e.age (age x)⟩)

theorem actionLaw (a x : Tree) :
    let entry := record (act a) (base x)
    Eq (coordinates (act a x)) (State.mk entry.origin entry.first (Nat.add entry.age (age x))) :=
  shift (f := act a) (evolveAct a) x

/- The delay of a stored sequence is the sum along the actual intermediate orbit. -/
theorem sequenceLaw (a b : Tree) (x : Seed) :
    let middle := record (act b) x
    let last := record (act a) ⟨middle.origin,middle.first⟩
    Eq (record (act (.seq a b)) x) (State.mk last.origin last.first (Nat.add last.age middle.age)) :=
  actionLaw a (act b x.tree)

end
end FTN.Action

namespace FTN.Action
noncomputable section
open Tree NCLean

/- Use the core's rational equivalence, so a difference in representation
   of equal fractions cannot supply a spurious distinction. -/
theorem hurwitzCollapse (v : Tree → HQ)
    (h : ∀ a b, HQ.Eqv (v (act a b)) (HQ.mul (v a) (v b))) :
    And (HQ.Eqv (v yes) (v no)) (∀ x, HQ.Eqv (v (dual x)) (v x)) :=
  let s := seq yes yes
  let e : HQ.Eqv (v yes) (v no) :=
    HQ.eqv_trans (h (act no s) yes)
      (HQ.eqv_trans (HQ.mul_congr (h no s) (HQ.eqv_refl _))
        (HQ.eqv_trans (hq_mul_assoc (v no) (v s) (v yes))
          (HQ.eqv_trans (HQ.mul_congr (HQ.eqv_refl _) (HQ.eqv_symm (h s yes)))
            (HQ.eqv_symm (h no (act s yes))))))
  ⟨e, fun x => HQ.eqv_trans (h no x)
    (HQ.eqv_trans (HQ.mul_congr (HQ.eqv_symm e) (HQ.eqv_refl _)) (HQ.eqv_symm (h yes x)))⟩

end
end FTN.Action

/-! ## An exact periodic reading of a nonperiodic construction -/
namespace FTN.Action
noncomputable section
open Tree NCLean

/- Restrict the Hurwitz reading to the closed fragment of signed chains. -/
def Single : Tree → Prop :=
  Tree.rec True True (fun _ => id) (fun _ => id)
    (fun _ _ _ _ => False) (fun _ _ _ _ => False)

def read (a b : HQ) : Tree → HQ :=
  Tree.rec HQ.one (HQ.neg HQ.one) (fun _ => HQ.mul a) (fun _ => HQ.mul b)
    (fun _ _ => HQ.add) (fun _ _ => HQ.mul)

theorem singleNext : ∀ x, Single x → Single (evolve x) :=
  Tree.rec id id (fun _ => id) (fun _ => id) (fun _ _ _ _ => id) (fun _ _ _ _ => id)

theorem readNext (a b : HQ) :
    ∀ x, Single x → HQ.Eqv (read a b (evolve x)) (HQ.mul (read a b x) b) :=
  let step := fun c x (h : HQ.Eqv (read a b (evolve x)) (HQ.mul (read a b x) b)) =>
    HQ.eqv_trans (HQ.mul_congr (HQ.eqv_refl c) h) (HQ.eqv_symm (hq_mul_assoc c (read a b x) b))
  Tree.rec (fun _ => HQ.eqv_trans (hq_mul_one b) (HQ.eqv_symm (hq_one_mul b)))
    (fun _ => HQ.eqv_symm (hq_sc_comm (QRat.ofZInt ZInt.negOne) b))
    (fun x h s => step a x (h s)) (fun x h s => step b x (h s))
    (fun _ _ _ _ => False.elim) (fun _ _ _ _ => False.elim)

def spin (n : Nat) := read HQ.basisI HQ.basisJ (advance n (lift yes))

theorem orbit :
    And (HQ.Eqv (spin 0) HQ.basisI)
    (And (HQ.Eqv (spin 1) HQ.basisK)
    (And (HQ.Eqv (spin 2) (HQ.neg HQ.basisI))
         (HQ.Eqv (spin 3) (HQ.neg HQ.basisK)))) :=
  ⟨HQ.eqv_refl _,HQ.eqv_refl _,HQ.eqv_refl _,HQ.eqv_refl _⟩

theorem cycle : ∀ n, HQ.Eqv (spin (Nat.add n 4)) (spin n) :=
  let h : ∀ n, Single (advance n (lift yes)) :=
    Nat.rec True.intro (fun _ ih => singleNext _ ih)
  let step : ∀ n, HQ.Eqv (spin (Nat.succ n)) (HQ.mul (spin n) HQ.basisJ) :=
    fun n => readNext _ _ _ (h n)
  Nat.rec (HQ.eqv_refl _) (fun n ih =>
    HQ.eqv_trans (step (Nat.add n 4)) (HQ.eqv_trans
      (HQ.mul_congr ih (HQ.eqv_refl _)) (HQ.eqv_symm (step n))))

end
end FTN.Action

namespace FTN.Action
noncomputable section
open NCLean

/- The scalar coordinate and the norm can both stay fixed while the
   reading changes at every advance. Age belongs to the construction. -/
def Moves (n : Nat) :=
  And (QRat.Eqv (spin n).w QRat.zero)
    (And (QRat.Eqv (HQ.normSqScalar (spin n)) QRat.one)
      (Not (HQ.Eqv (spin n) (spin (Nat.succ n)))))

theorem movesAgain (n : Nat) (h : Moves n) : Moves (Nat.add n 4) :=
  ⟨QRat.eqv_trans (cycle n).left h.left,
   QRat.eqv_trans (HQ.normSqScalar_congr (cycle n)) h.right.left,
   fun e => h.right.right (HQ.eqv_trans (HQ.eqv_symm (cycle n))
     (HQ.eqv_trans e (cycle (Nat.succ n))))⟩

theorem constantScalarAndNorm : ∀ n, Moves n :=
  let window := fun n => And (Moves n) (And (Moves (Nat.add n 1))
    (And (Moves (Nat.add n 2)) (Moves (Nat.add n 3))))
  let start : window 0 :=
    ⟨⟨Eq.refl _, Eq.refl _, fun h => ZInt.zero_ne_pos (p := Pos.xH) (Eq.symm h.right.left)⟩,
     ⟨Eq.refl _, Eq.refl _, fun h => ZInt.zero_ne_neg (p := Pos.xH) h.right.left⟩,
     ⟨Eq.refl _, Eq.refl _, fun h => ZInt.zero_ne_neg (p := Pos.xH) (Eq.symm h.right.left)⟩,
     ⟨Eq.refl _, Eq.refl _, fun h => ZInt.zero_ne_pos (p := Pos.xH) h.right.left⟩⟩
  fun n => (Nat.rec (motive := window) start
    (fun m h => ⟨h.right.left,h.right.right.left,h.right.right.right,movesAgain m h.left⟩) n).left

end
end FTN.Action


/-! ## Polarized trajectories

A probe is an actual map in the FTN core. A change of probe and elapsed
time act at opposite ends of that map. Equality always tests both directions. -/
namespace FTN.Motion
noncomputable section
open FTN_NTheory_Ceiling
open FTN_V2_NTheory_Core (StageLT StageAdd)
universe i j

abbrev Obj := NAlg
abbrev Hom := NHom
variable {A B C D : Obj.{i}}

def fwd (f : Hom A B) := N1.fst f
def bwd (f : Hom A B) := N1.fst (N1.snd f)
def chain (f : Hom A B) (g : Hom B C) := NComp A B C f g

structure Same (f g : Hom A B) : Prop where
  pos : ∀ x, Eq (fwd f x) (fwd g x)
  neg : ∀ y, Eq (bwd f y) (bwd g y)

theorem same (f : Hom A B) : Same f f := ⟨fun _ => Eq.refl _, fun _ => Eq.refl _⟩

theorem Same.sym {f g : Hom A B} (e : Same f g) : Same g f :=
  ⟨fun x => (e.pos x).symm, fun y => (e.neg y).symm⟩

theorem Same.trans {f g h : Hom A B} (e : Same f g) (d : Same g h) : Same f h :=
  ⟨fun x => (e.pos x).trans (d.pos x), fun y => (e.neg y).trans (d.neg y)⟩

theorem Same.before (f : Hom A B) {g h : Hom B C} (e : Same g h) :
    Same (chain f g) (chain f h) :=
  ⟨fun p => e.pos (fwd f p), fun r => congrArg (bwd f) (e.neg r)⟩

theorem Same.after {f g : Hom A B} (e : Same f g) (h : Hom B C) :
    Same (chain f h) (chain g h) :=
  ⟨fun p => congrArg (fwd h) (e.pos p), fun r => e.neg (bwd h r)⟩

structure System where
  carrier : Obj.{i}
  step : Hom carrier carrier

def still (A : Obj) : System := ⟨A, NId A⟩

variable {X Y Z : System.{i}}

def waitFor (X : System) : Nat → Hom X.carrier X.carrier :=
  Nat.rec (NId X.carrier) (fun _ p => chain p X.step)

def Runs (X Y : System.{i}) (f : Hom X.carrier Y.carrier) : Prop :=
  Same (chain X.step f) (chain f Y.step)

theorem Runs.all {f : Hom X.carrier Y.carrier} (h : Runs X Y f) :
    ∀ n, Same (chain (waitFor X n) f) (chain f (waitFor Y n)) :=
  Nat.rec (same (chain (waitFor X 0) f)) (fun n ih =>
    (Same.before (waitFor X n) h).trans (Same.after ih Y.step))

theorem Runs.compose {f : Hom X.carrier Y.carrier} {g : Hom Y.carrier Z.carrier}
    (h : Runs X Y f) (k : Runs Y Z g) : Runs X Z (chain f g) :=
  (Same.after h g).trans (Same.before f k)

/- A response transforms the behavior seen by each possible input.
   The same law includes changing the input, waiting and replacing a
   map by one with pointwise equal behavior. -/
def Response (X Y : System.{i}) :=
  (A : Obj.{i}) → Hom A X.carrier → Hom A Y.carrier

def Coherent (X Y : System.{i}) (T : Response X Y) : Prop :=
  ∀ (A B : Obj.{i}) (r : Hom A B) (p : Hom B X.carrier) (n : Nat) (q : Hom A X.carrier),
    Same q (chain (chain r p) (waitFor X n)) →
    Same (T A q) (chain (chain r (T B p)) (waitFor Y n))

def observe (X Y : System.{i}) (f : Hom X.carrier Y.carrier) : Response X Y :=
  fun _ p => chain p f

def recover (X Y : System.{i}) (T : Response X Y) := T X.carrier (NId X.carrier)

def Represents (X Y : System.{i}) (T : Response X Y) (f : Hom X.carrier Y.carrier) : Prop :=
  ∀ (A : Obj.{i}) (p : Hom A X.carrier), Same (T A p) (observe X Y f A p)

theorem realize {T : Response X Y} (h : Coherent X Y T) :
    Represents X Y T (recover X Y T) :=
  fun A p => h A X.carrier p (NId X.carrier) 0 p ⟨fun _ => Eq.refl _, fun _ => Eq.refl _⟩

theorem reconstruction {T : Response X Y} (h : Coherent X Y T) :
    And (Runs X Y (recover X Y T))
      (And (Represents X Y T (recover X Y T))
        (∀ f, Represents X Y T f → Same (recover X Y T) f)) :=
  ⟨(realize h X.carrier X.step).sym.trans
    (h X.carrier X.carrier (NId X.carrier) (NId X.carrier) 1 X.step ⟨fun _ => Eq.refl _, fun _ => Eq.refl _⟩),
    ⟨realize h, fun _ hf => ⟨(hf X.carrier (NId X.carrier)).pos, (hf X.carrier (NId X.carrier)).neg⟩⟩⟩

theorem sound {f : Hom X.carrier Y.carrier} (e : Runs X Y f) :
    Coherent X Y (observe X Y f) :=
  fun _ _ r p n _ h => (Same.after h f).trans (Same.before (chain r p) (Runs.all e n))

/- At rest the construction preserves every original map, with no
   restriction on either carrier or on the universe of the test. -/
theorem stationary (f : Hom A B) : Coherent (still A) (still B) (observe (still A) (still B) f) :=
  sound (X := still A) (Y := still B) (f := f) (same (chain (NId A) f))

end
end FTN.Motion

namespace FTN.Motion
noncomputable section
open FTN_NTheory_Ceiling
open FTN_V2_NTheory_Core (StageLT StageAdd)
universe i j
variable {A B C D : Obj.{i}} {X Y Z : System.{i}}

/- All six core constructions are available on systems. These operations
   forget to the original ones, including the comparison on both polarities. -/
def unit : System := still NTop
def opposite (X : System) : System :=
  ⟨NDual X.carrier, NDualHom X.carrier X.carrier X.step⟩
def raise (X : System) : System :=
  ⟨NLift X.carrier, NLiftHom X.carrier X.carrier X.step⟩

def arrow (a : NPos A → NPos B) (b : NNeg B → NNeg A) : Hom A B :=
  ⟨a, ⟨b, fun p r => N1.empty_elim _ (NClash B (a p) r)⟩⟩

def pair (p : Hom A B) (q : Hom A C) : Hom A (NTensor B C) :=
  arrow (fun x => ⟨fwd p x, fwd q x⟩)
    (fun r => N1.sum_ind (fun _ => NNeg A) r (bwd p) (bwd q))

def left (A B : Obj.{i}) : Hom (NTensor A B) A :=
  arrow (fun p => N1.fst p) (fun r => N1.Sum.inl r)
def right (A B : Obj.{i}) : Hom (NTensor A B) B :=
  arrow (fun p => N1.snd p) (fun r => N1.Sum.inr r)

def together (X Y : System.{i}) : System.{i} :=
  ⟨NTensor X.carrier Y.carrier, pair (chain (left _ _) X.step) (chain (right _ _) Y.step)⟩

theorem pairPos {P : Type i} {Q : Type j} {x y : N1.Pair P Q}
    (a : Eq (N1.fst x) (N1.fst y)) (b : Eq (N1.snd x) (N1.snd y)) : Eq x y :=
  let eta : ∀ z : N1.Pair P Q, Eq (@N1.Sig.mk P (fun _ => Q) (N1.fst z) (N1.snd z)) z :=
    N1.Sig.rec (fun _ _ => Eq.refl _)
  (eta x).symm.trans ((congrArg2 (@N1.Sig.mk P (fun _ => Q)) a b).trans (eta y))

/- One test into a tensor is exactly two tests from the same source. -/
theorem parallel {p q : Hom A (NTensor B C)} :
    Same p q → And (Same (chain p (left B C)) (chain q (left B C)))
                     (Same (chain p (right B C)) (chain q (right B C))) :=
  fun e => ⟨e.after _,e.after _⟩

theorem joint {p q : Hom A (NTensor B C)}
    (l : Same (chain p (left B C)) (chain q (left B C)))
    (r : Same (chain p (right B C)) (chain q (right B C))) : Same p q :=
  ⟨fun x => pairPos (l.pos x) (r.pos x), N1.Sum.rec (fun x => l.neg x) (fun x => r.neg x)⟩

theorem product (p : Hom Z.carrier X.carrier) (q : Hom Z.carrier Y.carrier)
    (a : Runs Z X p) (b : Runs Z Y q) :
    And (Runs Z (together X Y) (pair p q))
      (∀ r : Hom Z.carrier (together X Y).carrier,
        Same (chain r (left _ _)) p → Same (chain r (right _ _)) q → Same r (pair p q)) :=
  ⟨joint ⟨a.pos, a.neg⟩ ⟨b.pos, b.neg⟩, fun _ l r => joint ⟨l.pos,l.neg⟩ ⟨r.pos,r.neg⟩⟩

theorem oppositeRuns {p : Hom X.carrier Y.carrier} (h : Runs X Y p) :
    Runs (opposite Y) (opposite X) (NDualHom _ _ p) :=
  ⟨fun r => (h.neg r).symm, fun x => (h.pos x).symm⟩

theorem raiseRuns {p : Hom X.carrier Y.carrier} (h : Runs X Y p) :
    Runs (raise X) (raise Y) (NLiftHom _ _ p) :=
  ⟨fun x => pairPos (Eq.refl _) (h.pos (N1.snd x)),
   fun r => pairPos (Eq.refl _) (h.neg (N1.snd r))⟩

theorem raiseFaithful (p q : Hom A B) (h : Same (NLiftHom _ _ p) (NLiftHom _ _ q)) : Same p q :=
  ⟨fun x => congrArg (fun z : N1.Pair (Type i) (NPos B) => N1.snd z) (h.pos ⟨NPos A,x⟩), fun r => congrArg (fun z : N1.Pair (Type i) (NNeg A) => N1.snd z) (h.neg ⟨NNeg B,r⟩)⟩

end
end FTN.Motion

namespace FTN.Motion
noncomputable section
open FTN_NTheory_Ceiling
open FTN_V2_NTheory_Core (StageLT StageAdd)
universe i j

/- Heterogeneous tensor lets a small time test act without raising X.
   At equal levels this is judgmentally the original tensor. -/
def cross (A : Obj.{i}) (B : Obj.{j}) : Obj.{max i j} :=
  ⟨N1.Pair (NPos A) (NPos B), ⟨N1.Sum (NNeg A) (NNeg B),
    fun p r => N1.sum_ind (fun _ => N1.Empty) r
      (NClash A (N1.fst p)) (NClash B (N1.snd p))⟩⟩

def sync (X : System.{i}) (Y : System.{j}) : System.{max i j} :=
  ⟨cross X.carrier Y.carrier,
    arrow (fun p => ⟨fwd X.step (N1.fst p), fwd Y.step (N1.snd p)⟩)
      (fun r => N1.sum_ind (fun _ => NNeg (cross X.carrier Y.carrier)) r
        (fun a => N1.Sum.inl (bwd X.step a)) (fun b => N1.Sum.inr (bwd Y.step b)))⟩

theorem syncTensor (X Y : System.{i}) :
    And (Eq (sync X Y).carrier (NTensor X.carrier Y.carrier))
        (Same (sync X Y).step (together X Y).step) :=
  ⟨Eq.refl _, ⟨fun _ => Eq.refl _, N1.Sum.rec (fun _ => Eq.refl _) (fun _ => Eq.refl _)⟩⟩

def test (P : Type i) : Obj.{i} := ⟨P, ⟨P → N1.Empty, fun p r => r p⟩⟩
def guard (s t : Nat) (X : System) := sync (still (test (StageLT s t))) X

theorem strict (s t : Nat) (X : System) :
    Eq (guard s t X).carrier
      (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184 s t X.carrier) :=
  Eq.refl _

theorem blocked (s : Nat) (X : System) (p : NPos (guard s s X).carrier) : False :=
  N1.Empty.rec (motive := fun _ => False)
    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184_irreflexive s (N1.fst p))

/- The very same positive gap supplies the order evidence used by the
   original staged verifier. A zero-length passage cannot be supplied. -/
def travel (s : Nat) : (n : Nat) → N1.NatLt s (Nat.succ (StageAdd n s)) :=
  Nat.rec (N1.NatLe.refl (Nat.succ s))
    (fun n h => N1.NatLe.step _ (Nat.succ (StageAdd n s)) h)

def asLater {s t : Nat} (d : StageLT s t) : N1.NatLt s t :=
  N1.eq_ind Nat (Nat.succ (StageAdd (N1.fst d) s)) (fun n _ => N1.NatLt s n)
    (travel s (N1.fst d)) t (N1.snd d)

def asGap {s t : Nat} (d : N1.NatLt s t) : StageLT s t :=
  N1.NatLe.rec (motive := fun b _ => StageLT s b)
    ⟨0,N1.Eq.refl⟩
    (fun b _ e => ⟨Nat.succ (N1.fst e),
      N1.eq_ind Nat (Nat.succ (StageAdd (N1.fst e) s))
        (fun n _ => N1.Eq Nat (Nat.succ (Nat.succ (StageAdd (N1.fst e) s))) (Nat.succ n))
        N1.Eq.refl b (N1.snd e)⟩) d

def testify {s t : Nat} {P : Type i} (gap : StageLT s t) (p : N1.Staged s P) :
    NPos (guard s t (still (test (N1.Staged t P)))).carrier :=
  ⟨gap,N1.Staged.reflect (asLater gap) p⟩

end
end FTN.Motion

/-! ## Reconstruction on an evolving source

The source carries entire stored constructions as positive data.
An interaction on this source has the same compatibility test as
any other map in the polarized core. -/
namespace FTN.Motion
noncomputable section
open FTN_NTheory_Ceiling
open FTN.Action
universe i

def embed {A B : Type i} (f : A → B) : Hom (test A) (test B) :=
  ⟨f, ⟨fun r x => r (f x), fun _ _ => N1.Eq.refl⟩⟩

def source : System := ⟨test Tree, embed evolve⟩

def interact (a : Tree) : Hom source.carrier source.carrier := embed (act a)

theorem commutes {f : Tree → Tree} (h : Commutes f) : Runs source source (embed f) :=
  ⟨fun x => (h x).symm, fun r => N1.Empty.rec (motive := fun _ => Eq _ _) (r Tree.yes)⟩

theorem stored (a b : Tree) :
    Same (interact (Tree.seq a b)) (chain (interact b) (interact a)) :=
  ⟨fun _ => Eq.refl _,fun _ => Eq.refl _⟩

theorem executes (a : Tree) : Coherent source source (observe source source (interact a)) :=
  sound (X := source) (Y := source) (f := interact a) (commutes (f := act a) (evolveAct a))

/- One image per origin is necessary and sufficient for an arbitrary
   coherent response on this source. Equality tests all probes, including
   the backward direction. This does not assert definability by a tree. -/
def encode (r : Table) : Response source source := observe source source (embed (play r))
def decode (T : Response source source) := record (fwd (recover source source T))

theorem encoded (r : Table) : Coherent source source (encode r) :=
  sound (X := source) (Y := source) (f := embed (play r)) (commutes (f := play r) (playCommutes r))

theorem fromTable (r : Table) (a : Seed) : Eq (decode (encode r) a) (r a) := recordPlay r a

theorem fromResponse {T : Response source source} (h : Coherent source source T)
    (A : Obj.{0}) (p : Hom A source.carrier) :
    Same (encode (decode T) A p) (T A p) :=
  let f := recover source source T
  let k : Commutes (fwd f) := fun x => ((reconstruction h).left.pos x).symm
  let e : Same (embed (play (decode T))) f :=
    ⟨playRecord k,fun r => N1.Empty.rec (motive := fun _ => Eq _ _) (r Tree.yes)⟩
  (Same.before p e).trans (realize h A p).sym

theorem operatorLaw (a x : Tree) :
    Eq (fwd (encode (record (act a)) source.carrier (NId source.carrier)) x) (act a x) :=
  playRecord (f := act a) (evolveAct a) x

end
end FTN.Motion

namespace FTN.Action
noncomputable section
open FTN_V2_NTheory_Core (StageLT StageAdd)

/- A future on an orbit is exactly a strict FTN gap and the same origin. -/
structure Passage (x y : Tree) where
  extra : Nat
  arrives : Eq (advance (Nat.succ extra) x) y

theorem ageAt (x : Tree) : ∀ n, Eq (age (advance n x)) (StageAdd n (age x)) :=
  Nat.rec (Eq.refl _) (fun n h => (ageEvolve (advance n x)).trans (congrArg Nat.succ h))

theorem startAt (x : Tree) : ∀ n, Eq (origin (advance n x)) (origin x) :=
  Nat.rec (Eq.refl _) (fun n h => (originEvolve (advance n x)).trans h)

variable {x y : Tree}

theorem Passage.start (d : Passage x y) : Eq (origin x) (origin y) :=
  (startAt x _).symm.trans (congrArg origin d.arrives)

def Passage.gap (d : Passage x y) : StageLT (age x) (age y) :=
  let h := (ageAt x _).symm.trans (congrArg age d.arrives)
  ⟨d.extra, Eq.ndrec (motive := fun z => N1.Eq Nat (Nat.succ (StageAdd d.extra (age x))) z)
    N1.Eq.refl h⟩

def follow (start : Eq (origin x) (origin y)) (gap : StageLT (age x) (age y)) : Passage x y :=
  let n := Nat.succ (N1.fst gap)
  let h := N1.eq_ind Nat (StageAdd n (age x))
    (fun z _ => N1.PropLift.{0} (Eq (StageAdd n (age x)) z))
    (N1.PropLift.mk (Eq.refl _)) (age y) (N1.snd gap)
  let e : Eq (StageAdd n (age x)) (age y) := N1.PropLift.rec (fun a => a) h
  ⟨N1.fst gap, (reconstruct (advance n x)).symm.trans
    ((congrArg2 advance ((ageAt x n).trans e) ((startAt x n).trans start)).trans (reconstruct y))⟩

theorem noReturn (d : Passage x x) : False :=
  N1.Empty.rec (motive := fun _ => False)
    (FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184_irreflexive (age x) d.gap)

def Passage.reflect {P : Type _} (d : Passage x y) (p : N1.Staged (age x) P) :=
  FTN.Motion.testify d.gap p

theorem Passage.preserves {P : Type _} (d : Passage x y) (p : N1.Staged (age x) P) :
    Eq (N1.Staged.proof (N1.snd (d.reflect p))) (N1.Staged.proof p) :=
  N1.Staged.rec (fun _ => Eq.refl _) p

end
end FTN.Action

namespace FTN.Motion
noncomputable section
open FTN_NTheory_Ceiling FTN.Action

/- An exact test for equality on every probe: compare at the origins
   alone. Neither map has to be generated by a fixed operator. -/
def Agrees (T U : Response source source) :=
  ∀ (A : Obj.{0}) (p : Hom A source.carrier), Same (T A p) (U A p)

theorem originsSuffice {T U : Response source source}
    (h : Coherent source source T) (k : Coherent source source U)
    (e : ∀ a, Eq (decode T a) (decode U a)) : Agrees T U :=
  fun A p =>
    let l : Same (embed (play (decode T))) (embed (play (decode U))) :=
      ⟨fun x => congrArg (fun s : State => advance (age x) s.read) (e (base x)),
       fun r => N1.Empty.rec (motive := fun _ => Eq _ _) (r Tree.yes)⟩
    (fromResponse h A p).sym.trans ((Same.before p l).trans (fromResponse k A p))

theorem originsNecessary {T U : Response source source} (h : Agrees T U) (a : Seed) :
    Eq (decode T a) (decode U a) :=
  congrArg coordinates ((h source.carrier (NId source.carrier)).pos a.tree)

end
end FTN.Motion

namespace FTN.Motion
noncomputable section
open FTN_NTheory_Ceiling FTN_V2_NTheory_Core
universe i

/- Direct comparison to the six fields of the original polarized core.
   Composition is compared on both maps. The two original cores choose
   different terms for the impossible clash case. -/
theorem six (X Y Z : System.{i}) (p : Hom X.carrier Y.carrier)
    (q : Hom Y.carrier Z.carrier) (s t : Nat) :
    And (Eq unit.carrier _u240_u157_u146_u169_u226_u138_u164)
    (And (Eq (opposite X).carrier (_u240_u157_u146_u169_u226_u138_u165 X.carrier))
    (And (Eq (together X Y).carrier (_u240_u157_u146_u169_u226_u138_u151 X.carrier Y.carrier))
    (And (Same (chain p q) (_u240_u157_u146_u169_u226_u136_u152 X.carrier Y.carrier Z.carrier p q))
    (And (Eq (raise X).carrier (_u240_u157_u146_u169_u226_u134_u145 X.carrier))
         (Eq (guard s t X).carrier (_u240_u157_u146_u169_u226_u150_u184 s t X.carrier)))))) :=
  ⟨Eq.refl _, Eq.refl _, Eq.refl _, ⟨fun _ => Eq.refl _,fun _ => Eq.refl _⟩, Eq.refl _,strict s t X⟩

end
end FTN.Motion

namespace FTN.Action
noncomputable section
open Tree

/- A full turn is still a strict passage, so the same spin can carry
   a later certificate even when the initial reading has returned. -/
theorem returnWithPassage (n : Nat) :
    And (NCLean.HQ.Eqv (spin (Nat.add n 4)) (spin n))
      (Ne (advance (Nat.add n 4) (lift yes)) (advance n (lift yes))) :=
  ⟨cycle n, fun e => noReturn (x := advance n (lift yes)) ⟨3,e⟩⟩

end
end FTN.Action

/-! ## Axiom Audit (`#print axioms` -- Literal Zero Axioms) -/
#print axioms FTN_NTheory_Ceiling.NDual_involution
#print axioms FTN_NTheory_Ceiling.NPlus_carriers
#print axioms FTN_NTheory_Ceiling.NId
#print axioms FTN_NTheory_Ceiling.NComp
#print axioms FTN_NTheory_Ceiling.NComp_unit_left
#print axioms FTN_NTheory_Ceiling.NComp_unit_right
#print axioms FTN_NTheory_Ceiling.NComp_assoc
#print axioms FTN_NTheory_Ceiling.NDualHom
#print axioms FTN_NTheory_Ceiling.NLiftHom
#print axioms FTN_NTheory_Ceiling.NLift_commutes_dual
#print axioms FTN_NTheory_Ceiling.NBuild
#print axioms FTN_NTheory_Ceiling.NKill
#print axioms FTN_NTheory_Ceiling.bool_cases_ceiling
#print axioms FTN_NTheory_Ceiling.unrefutable_u0_proves_pi01
#print axioms FTN_NTheory_Ceiling.NDual_NTop_eq_NBot
#print axioms FTN_NTheory_Ceiling.NTop_terminal
#print axioms FTN_NTheory_Ceiling.NBot_initial
#print axioms FTN_NTheory_Ceiling.inl_ne_inr_ceiling
#print axioms FTN_NTheory_Ceiling.N_generators_irreducible
#print axioms FTN_V2_NTheory_Core._u240_u157_u146_u169Id
#print axioms FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u136_u152
#print axioms FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u138_u165_u226_u134_u146
#print axioms FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u150_u184_irreflexive
#print axioms FTN_V2_NTheory_Core._u240_u157_u146_u169_u226_u134_u145_commutes_dual
#print axioms FTN_V2_NTheory_Core._u240_u157_u146_u169Build
#print axioms FTN_V2_NTheory_Core._u240_u157_u146_u169Kill
#print axioms FTN_V2_NTheory_Core.unrefutable_u0_proves_pi01
#print axioms FTN_V2_NTheory_Core._u240_u157_u146_u169_generators_irreducible

/-! ## Axiom audit for the trajectory results -/
#print axioms FTN.Motion.same
#print axioms FTN.Motion.Same.sym
#print axioms FTN.Motion.Same.trans
#print axioms FTN.Motion.Same.before
#print axioms FTN.Motion.Same.after
#print axioms FTN.Motion.Runs.all
#print axioms FTN.Motion.Runs.compose
#print axioms FTN.Motion.realize
#print axioms FTN.Motion.reconstruction
#print axioms FTN.Motion.sound
#print axioms FTN.Motion.stationary
#print axioms FTN.Motion.pairPos
#print axioms FTN.Motion.parallel
#print axioms FTN.Motion.joint
#print axioms FTN.Motion.product
#print axioms FTN.Motion.oppositeRuns
#print axioms FTN.Motion.raiseRuns
#print axioms FTN.Motion.raiseFaithful
#print axioms FTN.Motion.syncTensor
#print axioms FTN.Motion.strict
#print axioms FTN.Motion.blocked
#print axioms FTN.Action.unique
#print axioms FTN.Action.evolveDual
#print axioms FTN.Action.evolveAct
#print axioms FTN.Action.advanceMap
#print axioms FTN.Action.advancePair
#print axioms FTN.Action.throughAction
#print axioms FTN.Action.collapse
#print axioms FTN.Action.noFaithful
#print axioms FTN.Action.Sample.succ
#print axioms FTN.Action.correct
#print axioms FTN.Action.trajectory
#print axioms FTN.Action.unaryCases
#print axioms FTN.Action.unary
#print axioms FTN.Action.plainDual
#print axioms FTN.Action.plainAct
#print axioms FTN.Action.leafOnly
#print axioms FTN.Action.bottom
#print axioms FTN.Action.atomic
#print axioms FTN.Action.atoms
#print axioms FTN.Action.intrinsic
#print axioms FTN.Action.clock
#print axioms FTN.Action.generates
#print axioms FTN.Action.Preserves.blank
#print axioms FTN.Action.Preserves.determined
#print axioms FTN.Action.Preserves.clean
#print axioms FTN.Action.Preserves.unaryImage
#print axioms FTN.Action.Preserves.atomImage
#print axioms FTN.Action.Preserves.rigid
#print axioms FTN.Action.Basis.wire
#print axioms FTN.Action.Basis.flip
#print axioms FTN.Action.Basis.interact
#print axioms FTN.Action.Basis.sound
#print axioms FTN.Action.Basis.necessary
#print axioms FTN.Action.Basis.exactBasis
#print axioms FTN.Action.Basis.liftBack
#print axioms FTN.Action.Basis.advanceValid
#print axioms FTN.Action.Basis.raw
#print axioms FTN.Action.Basis.sixNecessary
#print axioms FTN.Action.Step.markEvolve
#print axioms FTN.Action.Step.scanEvolve
#print axioms FTN.Action.Step.mapValid
#print axioms FTN.Action.Step.markValid
#print axioms FTN.Action.Step.pairValid
#print axioms FTN.Action.Step.sound
#print axioms FTN.Action.stopped
#print axioms FTN.Action.cancel
#print axioms FTN.Action.boundStep
#print axioms FTN.Action.originFirst
#print axioms FTN.Action.reconstruct
#print axioms FTN.Action.uniqueOrigin
#print axioms FTN.Action.recover
#print axioms FTN.Action.State.ext
#print axioms FTN.Action.readCoordinates
#print axioms FTN.Action.coordinatesRead
#print axioms FTN.Action.coordinatesEvolve
#print axioms FTN.Action.originEvolve
#print axioms FTN.Action.ageEvolve
#print axioms FTN.Action.Seed.ext
#print axioms FTN.Action.baseSeed
#print axioms FTN.Action.playSeed
#print axioms FTN.Action.playCommutes
#print axioms FTN.Action.playRecord
#print axioms FTN.Action.recordPlay
#print axioms FTN.Action.atAge
#print axioms FTN.Action.shift
#print axioms FTN.Action.actionLaw
#print axioms FTN.Action.sequenceLaw
#print axioms FTN.Motion.commutes
#print axioms FTN.Motion.stored
#print axioms FTN.Motion.executes
#print axioms FTN.Motion.encoded
#print axioms FTN.Motion.fromTable
#print axioms FTN.Motion.fromResponse
#print axioms FTN.Motion.operatorLaw
#print axioms FTN.Action.ageAt
#print axioms FTN.Action.startAt
#print axioms FTN.Action.Passage.start
#print axioms FTN.Action.noReturn
#print axioms FTN.Action.Passage.preserves
#print axioms FTN.Motion.originsSuffice
#print axioms FTN.Motion.originsNecessary
#print axioms FTN.Motion.six
#print axioms FTN.Action.hurwitzCollapse
#print axioms FTN.Action.singleNext
#print axioms FTN.Action.readNext
#print axioms FTN.Action.orbit
#print axioms FTN.Action.cycle
#print axioms FTN.Action.returnWithPassage
#print axioms FTN.Action.movesAgain
#print axioms FTN.Action.constantScalarAndNorm
