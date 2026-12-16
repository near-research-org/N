prelude
import N

mathspace N

def _root_.Unit : Type := PUnit
@[match_pattern] def _root_.Unit.unit : Unit := PUnit.unit

@[inline, implicit_reducible] def _root_.id.{u} {alpha : Sort u} (a : alpha) : alpha := a

inductive _root_.Eq : alpha -> alpha -> Prop where
  | refl (a : alpha) : Eq a a

def _root_.Eq.ndrec.{u1, u2} {alpha : Sort u2} {a : alpha} {motive : alpha -> Sort u1} (m : motive a) {b : alpha} (h : Eq a b) : motive b :=
  h.rec m

def _root_.Eq.subst.{u} {alpha : Sort u} {motive : alpha -> Prop} {a b : alpha} (h1 : Eq a b) (h2 : motive a) : motive b :=
  Eq.ndrec h2 h1

def _root_.cast.{u} {alpha beta : Sort u} (h : Eq alpha beta) (a : alpha) : beta :=
  @Eq.ndrec (Sort u) alpha (fun x => x) a beta h

def _root_.Eq.symm.{u} {alpha : Sort u} {a b : alpha} (h : Eq a b) : Eq b a :=
  h.rec (Eq.refl a)

def _root_.Eq.trans.{u} {alpha : Sort u} {a b c : alpha} (h1 : Eq a b) (h2 : Eq b c) : Eq a c :=
  h2.rec h1

def _root_.congrArg.{u, v} {alpha : Sort u} {beta : Sort v} {a1 a2 : alpha} (f : alpha -> beta) (h : Eq a1 a2) : Eq (f a1) (f a2) :=
  h.rec (Eq.refl (f a1))

def _root_.congr.{u, v} {alpha : Sort u} {beta : Sort v} {f1 f2 : alpha -> beta} {a1 a2 : alpha} (h1 : Eq f1 f2) (h2 : Eq a1 a2) : Eq (f1 a1) (f2 a2) :=
  h1.rec (h2.rec (Eq.refl (f1 a1)))

def _root_.congrArg2.{u, v, w} {alpha : Sort u} {beta : Sort v} {gamma : Sort w} {a1 a2 : alpha} {b1 b2 : beta}
    (f : alpha -> beta -> gamma) (ha : Eq a1 a2) (hb : Eq b1 b2) : Eq (f a1 b1) (f a2 b2) :=
  congr (congrArg f ha) hb

inductive _root_.HEq.{u} : {alpha : Sort u} -> alpha -> {beta : Sort u} -> beta -> Prop where
  | refl (a : alpha) : HEq a a

def _root_.eq_of_heq.{u} {alpha : Sort u} {a a' : alpha} (h : HEq a a') : Eq a a' :=
  have : (alpha beta : Sort u) -> (a : alpha) -> (b : beta) -> HEq a b -> (h : Eq alpha beta) -> Eq (cast h a) b :=
    fun _ _ _ _ h1 => h1.rec (fun _ => Eq.refl _)
  this alpha alpha a a' h (Eq.refl _)

def _root_.heq_of_eq.{u} {alpha : Sort u} {a a' : alpha} (h : Eq a a') : HEq a a' :=
  Eq.subst h (HEq.refl a)

inductive _root_.Ordering : Type where
  | lt : Ordering
  | eq : Ordering
  | gt : Ordering

inductive _root_.True : Prop where
  | intro : True

inductive _root_.False : Prop where

def _root_.False.elim.{u} {C : Sort u} (h : False) : C :=
  h.rec

structure _root_.And (a b : Prop) : Prop where
  intro ::
  left : a
  right : b

inductive _root_.Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b

def _root_.Not (a : Prop) : Prop := a -> False

def _root_.Ne.{u} {alpha : Sort u} (a b : alpha) : Prop := Not (Eq a b)

structure _root_.Prod.{u, v} (alpha : Type u) (beta : Type v) where
  fst : alpha
  snd : beta

set_option bootstrap.inductiveCheckResultingUniverse false in
structure _root_.PProd.{u, v} (alpha : Sort u) (beta : Sort v) where
  fst : alpha
  snd : beta

def _root_.cond.{u} {alpha : Type u} (b : Bool) (a c : alpha) : alpha :=
  Bool.casesOn b c a

inductive PNat : Type where
  | zero : PNat
  | succ (n : PNat) : PNat

inductive List.{u} (alpha : Type u) : Type u where
  | nil : List alpha
  | cons (head : alpha) (tail : List alpha) : List alpha

/-! ## 1. `Bool` & `PNat` Helpers -/

def boolAnd : Bool -> Bool -> Bool
  | Bool.true, b => b
  | Bool.false, _ => Bool.false

def bool_false_ne_true (h : Eq Bool.false Bool.true) : False :=
  @Eq.ndrec Bool Bool.false (fun b => match b with | Bool.false => True | Bool.true => False) True.intro Bool.true h

def bool_and_left {a b : Bool} (h : Eq (boolAnd a b) Bool.true) : Eq a Bool.true :=
  match a, h with
  | Bool.true, _ => Eq.refl Bool.true
  | Bool.false, h => False.elim (bool_false_ne_true h)

def bool_and_right {a b : Bool} (h : Eq (boolAnd a b) Bool.true) : Eq b Bool.true :=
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

def List.length.{u} {alpha : Type u} : List alpha -> PNat
  | List.nil => PNat.zero
  | List.cons _ xs => PNat.succ (List.length xs)

def nat_zero_ne_succ {n : PNat} (h : Eq PNat.zero (PNat.succ n)) : False :=
  @Eq.ndrec PNat PNat.zero (fun k => match k with | PNat.zero => True | PNat.succ _ => False) True.intro (PNat.succ n) h

def natPred : PNat -> PNat
  | PNat.zero => PNat.zero
  | PNat.succ n => n

def nat_succ_inj {a b : PNat} (h : Eq (PNat.succ a) (PNat.succ b)) : Eq a b :=
  congrArg natPred h

def ord_lt_ne_eq (h : Eq Ordering.lt Ordering.eq) : False :=
  @Eq.ndrec Ordering Ordering.lt (fun o => match o with | Ordering.lt => True | Ordering.eq => False | Ordering.gt => False) True.intro Ordering.eq h

def ord_gt_ne_eq (h : Eq Ordering.gt Ordering.eq) : False :=
  @Eq.ndrec Ordering Ordering.gt (fun o => match o with | Ordering.gt => True | Ordering.eq => False | Ordering.lt => False) True.intro Ordering.eq h

def nat_cmp_eq : forall (a b : PNat), Eq (PNat.cmp a b) Ordering.eq -> Eq a b
  | PNat.zero, PNat.zero, _ => Eq.refl PNat.zero
  | PNat.zero, PNat.succ _, h => False.elim (ord_lt_ne_eq h)
  | PNat.succ _, PNat.zero, h => False.elim (ord_gt_ne_eq h)
  | PNat.succ a, PNat.succ b, h => congrArg PNat.succ (nat_cmp_eq a b h)

def nat_beq_eq : forall (a b : PNat), Eq (PNat.beq a b) Bool.true -> Eq a b
  | PNat.zero, PNat.zero, _ => Eq.refl PNat.zero
  | PNat.zero, PNat.succ _, h => False.elim (bool_false_ne_true h)
  | PNat.succ _, PNat.zero, h => False.elim (bool_false_ne_true h)
  | PNat.succ a, PNat.succ b, h => congrArg PNat.succ (nat_beq_eq a b h)

def nat_zero_add : forall n : PNat, Eq (PNat.add PNat.zero n) n
  | PNat.zero => Eq.refl PNat.zero
  | PNat.succ n => congrArg PNat.succ (nat_zero_add n)

def nat_succ_add (m : PNat) : forall n : PNat, Eq (PNat.add (PNat.succ m) n) (PNat.succ (PNat.add m n))
  | PNat.zero => Eq.refl (PNat.succ m)
  | PNat.succ n => congrArg PNat.succ (nat_succ_add m n)

def nat_add_comm (m : PNat) : forall n : PNat, Eq (PNat.add m n) (PNat.add n m)
  | PNat.zero => Eq.symm (nat_zero_add m)
  | PNat.succ n => Eq.trans (congrArg PNat.succ (nat_add_comm m n)) (Eq.symm (nat_succ_add n m))

def nat_add_assoc (a b : PNat) : forall c : PNat, Eq (PNat.add (PNat.add a b) c) (PNat.add a (PNat.add b c))
  | PNat.zero => Eq.refl (PNat.add a b)
  | PNat.succ c => congrArg PNat.succ (nat_add_assoc a b c)

def nat_add_left_cancel : forall (k a b : PNat), Eq (PNat.add k a) (PNat.add k b) -> Eq a b
  | PNat.zero, a, b, h => Eq.trans (Eq.symm (nat_zero_add a)) (Eq.trans h (nat_zero_add b))
  | PNat.succ k, a, b, h =>
    nat_add_left_cancel k a b
      (nat_succ_inj (Eq.trans (Eq.symm (nat_succ_add k a)) (Eq.trans h (nat_succ_add k b))))

def nat_add_right_cancel {k a b : PNat} (h : Eq (PNat.add a k) (PNat.add b k)) : Eq a b :=
  nat_add_left_cancel k a b (Eq.trans (nat_add_comm k a) (Eq.trans h (nat_add_comm b k)))

def nat_add_rearr4 (w x y z : PNat) :
    Eq (PNat.add (PNat.add w x) (PNat.add y z)) (PNat.add (PNat.add w y) (PNat.add x z)) :=
  Eq.trans (nat_add_assoc w x (PNat.add y z))
    (Eq.trans
      (congrArg (PNat.add w)
        (Eq.trans (Eq.symm (nat_add_assoc x y z))
          (Eq.trans (congrArg (fun t => PNat.add t z) (nat_add_comm x y))
            (nat_add_assoc y x z))))
      (Eq.symm (nat_add_assoc w y (PNat.add x z))))

def nat_zero_mul : forall n : PNat, Eq (PNat.mul PNat.zero n) PNat.zero
  | PNat.zero => Eq.refl PNat.zero
  | PNat.succ n => nat_zero_mul n

def nat_mul_one (n : PNat) : Eq (PNat.mul n (PNat.succ PNat.zero)) n := nat_zero_add n

def nat_succ_mul (m : PNat) : forall n : PNat, Eq (PNat.mul (PNat.succ m) n) (PNat.add (PNat.mul m n) n)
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

def nat_one_mul (n : PNat) : Eq (PNat.mul (PNat.succ PNat.zero) n) n :=
  Eq.trans (nat_succ_mul PNat.zero n)
    (Eq.trans (congrArg (fun x => PNat.add x n) (nat_zero_mul n)) (nat_zero_add n))

def nat_mul_comm (m : PNat) : forall n : PNat, Eq (PNat.mul m n) (PNat.mul n m)
  | PNat.zero => Eq.symm (nat_zero_mul m)
  | PNat.succ n => Eq.trans (congrArg (fun x => PNat.add x m) (nat_mul_comm m n)) (Eq.symm (nat_succ_mul n m))

def nat_left_distrib (a b : PNat) : forall c : PNat, Eq (PNat.mul a (PNat.add b c)) (PNat.add (PNat.mul a b) (PNat.mul a c))
  | PNat.zero => Eq.refl (PNat.mul a b)
  | PNat.succ c =>
    Eq.trans (congrArg (fun x => PNat.add x a) (nat_left_distrib a b c))
      (nat_add_assoc (PNat.mul a b) (PNat.mul a c) a)

def nat_right_distrib (a b c : PNat) : Eq (PNat.mul (PNat.add a b) c) (PNat.add (PNat.mul a c) (PNat.mul b c)) :=
  Eq.trans (nat_mul_comm (PNat.add a b) c)
    (Eq.trans (nat_left_distrib c a b)
      (congrArg2 PNat.add (nat_mul_comm c a) (nat_mul_comm c b)))

def nat_mul_assoc (a b : PNat) : forall c : PNat, Eq (PNat.mul (PNat.mul a b) c) (PNat.mul a (PNat.mul b c))
  | PNat.zero => Eq.refl PNat.zero
  | PNat.succ c =>
    Eq.trans (congrArg (fun x => PNat.add x (PNat.mul a b)) (nat_mul_assoc a b c))
      (Eq.symm (nat_left_distrib a (PNat.mul b c) b))

def nat_one_add (n : PNat) : Eq (PNat.add (PNat.succ PNat.zero) n) (PNat.succ n) :=
  Eq.trans (nat_succ_add PNat.zero n) (congrArg PNat.succ (nat_zero_add n))

def nat_double_inj : forall (a b : PNat), Eq (PNat.add a a) (PNat.add b b) -> Eq a b
  | PNat.zero, PNat.zero, _ => Eq.refl PNat.zero
  | PNat.zero, PNat.succ _b, h => False.elim (nat_zero_ne_succ h)
  | PNat.succ _a, PNat.zero, h => False.elim (nat_zero_ne_succ (Eq.symm h))
  | PNat.succ a, PNat.succ b, h =>
    have ha : Eq (PNat.add (PNat.succ a) (PNat.succ a)) (PNat.succ (PNat.succ (PNat.add a a))) :=
      congrArg PNat.succ (nat_succ_add a a)
    have hb : Eq (PNat.add (PNat.succ b) (PNat.succ b)) (PNat.succ (PNat.succ (PNat.add b b))) :=
      congrArg PNat.succ (nat_succ_add b b)
    have h1 : Eq (PNat.succ (PNat.succ (PNat.add a a))) (PNat.succ (PNat.succ (PNat.add b b))) :=
      Eq.trans (Eq.symm ha) (Eq.trans h hb)
    congrArg PNat.succ (nat_double_inj a b (nat_succ_inj (nat_succ_inj h1)))

def nat_double_ne_double_succ : forall (a b : PNat), Eq (PNat.add a a) (PNat.succ (PNat.add b b)) -> False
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

def Pos.succ : Pos -> Pos
  | Pos.xH => Pos.xO Pos.xH
  | Pos.xO p => Pos.xI p
  | Pos.xI p => Pos.xO (Pos.succ p)

mutual
def Pos.add : Pos -> Pos -> Pos
  | Pos.xH, y => Pos.succ y
  | Pos.xO x, Pos.xH => Pos.xI x
  | Pos.xI x, Pos.xH => Pos.xO (Pos.succ x)
  | Pos.xO x, Pos.xO y => Pos.xO (Pos.add x y)
  | Pos.xO x, Pos.xI y => Pos.xI (Pos.add x y)
  | Pos.xI x, Pos.xO y => Pos.xI (Pos.add x y)
  | Pos.xI x, Pos.xI y => Pos.xO (Pos.addCarry x y)

def Pos.addCarry : Pos -> Pos -> Pos
  | Pos.xH, y => Pos.succ (Pos.succ y)
  | Pos.xO x, Pos.xH => Pos.succ (Pos.xI x)
  | Pos.xI x, Pos.xH => Pos.succ (Pos.xO (Pos.succ x))
  | Pos.xO x, Pos.xO y => Pos.xI (Pos.add x y)
  | Pos.xO x, Pos.xI y => Pos.xO (Pos.addCarry x y)
  | Pos.xI x, Pos.xO y => Pos.xO (Pos.addCarry x y)
  | Pos.xI x, Pos.xI y => Pos.xI (Pos.addCarry x y)
end

def Pos.mul : Pos -> Pos -> Pos
  | Pos.xH, y => y
  | Pos.xO x, y => Pos.xO (Pos.mul x y)
  | Pos.xI x, y => Pos.add y (Pos.xO (Pos.mul x y))

def Pos.predDouble : Pos -> Pos
  | Pos.xH => Pos.xH
  | Pos.xO p => Pos.xI (Pos.predDouble p)
  | Pos.xI p => Pos.xI (Pos.xO p)

def Pos.beq : Pos -> Pos -> Bool
  | Pos.xH, Pos.xH => Bool.true
  | Pos.xO x, Pos.xO y => Pos.beq x y
  | Pos.xI x, Pos.xI y => Pos.beq x y
  | _, _ => Bool.false

def Pos.beq_eq : forall (x y : Pos), Eq (Pos.beq x y) Bool.true -> Eq x y
  | Pos.xH, Pos.xH, _ => Eq.refl Pos.xH
  | Pos.xO x, Pos.xO y, h => congrArg Pos.xO (Pos.beq_eq x y h)
  | Pos.xI x, Pos.xI y, h => congrArg Pos.xI (Pos.beq_eq x y h)
  | Pos.xH, Pos.xO _, h => False.elim (bool_false_ne_true h)
  | Pos.xH, Pos.xI _, h => False.elim (bool_false_ne_true h)
  | Pos.xO _, Pos.xH, h => False.elim (bool_false_ne_true h)
  | Pos.xO _, Pos.xI _, h => False.elim (bool_false_ne_true h)
  | Pos.xI _, Pos.xH, h => False.elim (bool_false_ne_true h)
  | Pos.xI _, Pos.xO _, h => False.elim (bool_false_ne_true h)

/- Proof-only unary bridge `Pos.toNat` (NEVER called during computation) -/

def Pos.toNat : Pos -> PNat
  | Pos.xH => PNat.succ PNat.zero
  | Pos.xO p => PNat.add (Pos.toNat p) (Pos.toNat p)
  | Pos.xI p => PNat.succ (PNat.add (Pos.toNat p) (Pos.toNat p))

def Pos.toNat_ne_zero : forall p : Pos, Eq (Pos.toNat p) PNat.zero -> False
  | Pos.xH, h => nat_zero_ne_succ (Eq.symm h)
  | Pos.xI _, h => nat_zero_ne_succ (Eq.symm h)
  | Pos.xO p, h =>
    have hp : forall a : PNat, Eq (PNat.add a a) PNat.zero -> Eq a PNat.zero := fun a ha =>
      match a, ha with
      | PNat.zero, _ => Eq.refl PNat.zero
      | PNat.succ _, ha => False.elim (nat_zero_ne_succ (Eq.symm ha))
    Pos.toNat_ne_zero p (hp (Pos.toNat p) h)

def Pos.toNat_inj : forall (p q : Pos), Eq (Pos.toNat p) (Pos.toNat q) -> Eq p q
  | Pos.xH, Pos.xH, _ => Eq.refl Pos.xH
  | Pos.xH, Pos.xO q, h => False.elim (nat_double_ne_double_succ (Pos.toNat q) PNat.zero (Eq.symm h))
  | Pos.xO p, Pos.xH, h => False.elim (nat_double_ne_double_succ (Pos.toNat p) PNat.zero h)
  | Pos.xH, Pos.xI q, h =>
    have hq0 : Eq (PNat.add (Pos.toNat q) (Pos.toNat q)) PNat.zero := Eq.symm (nat_succ_inj h)
    False.elim (Pos.toNat_ne_zero (Pos.xO q) hq0)
  | Pos.xI p, Pos.xH, h =>
    have hp0 : Eq (PNat.add (Pos.toNat p) (Pos.toNat p)) PNat.zero := nat_succ_inj h
    False.elim (Pos.toNat_ne_zero (Pos.xO p) hp0)
  | Pos.xO p, Pos.xO q, h => congrArg Pos.xO (Pos.toNat_inj p q (nat_double_inj (Pos.toNat p) (Pos.toNat q) h))
  | Pos.xI p, Pos.xI q, h => congrArg Pos.xI (Pos.toNat_inj p q (nat_double_inj (Pos.toNat p) (Pos.toNat q) (nat_succ_inj h)))
  | Pos.xO p, Pos.xI q, h => False.elim (nat_double_ne_double_succ (Pos.toNat p) (Pos.toNat q) h)
  | Pos.xI p, Pos.xO q, h => False.elim (nat_double_ne_double_succ (Pos.toNat q) (Pos.toNat p) (Eq.symm h))

def Pos.toNat_succ : forall p : Pos, Eq (Pos.toNat (Pos.succ p)) (PNat.succ (Pos.toNat p))
  | Pos.xH => Eq.refl (PNat.succ (PNat.succ PNat.zero))
  | Pos.xO _ => Eq.refl _
  | Pos.xI p =>
    Eq.trans (congrArg2 PNat.add (Pos.toNat_succ p) (Pos.toNat_succ p))
      (congrArg PNat.succ (nat_succ_add (Pos.toNat p) (Pos.toNat p)))

def Pos.toNat_predDouble : forall p : Pos,
    Eq (PNat.succ (Pos.toNat (Pos.predDouble p))) (PNat.add (Pos.toNat p) (Pos.toNat p))
  | Pos.xH => Eq.refl _
  | Pos.xO p =>
    Eq.trans
      (Eq.symm (congrArg PNat.succ (nat_succ_add (Pos.toNat (Pos.predDouble p)) (Pos.toNat (Pos.predDouble p)))))
      (congrArg2 PNat.add (Pos.toNat_predDouble p) (Pos.toNat_predDouble p))
  | Pos.xI p =>
    Eq.symm (congrArg PNat.succ (nat_succ_add (PNat.add (Pos.toNat p) (Pos.toNat p)) (PNat.add (Pos.toNat p) (Pos.toNat p))))

mutual
def Pos.toNat_add : forall (x y : Pos), Eq (Pos.toNat (Pos.add x y)) (PNat.add (Pos.toNat x) (Pos.toNat y))
  | Pos.xH, y => Eq.trans (Pos.toNat_succ y) (Eq.symm (nat_one_add (Pos.toNat y)))
  | Pos.xO _x, Pos.xH => Eq.refl _
  | Pos.xI x, Pos.xH =>
    Eq.trans (congrArg2 PNat.add (Pos.toNat_succ x) (Pos.toNat_succ x))
      (congrArg PNat.succ (nat_succ_add (Pos.toNat x) (Pos.toNat x)))
  | Pos.xO x, Pos.xO y =>
    Eq.trans (congrArg2 PNat.add (Pos.toNat_add x y) (Pos.toNat_add x y))
      (nat_add_rearr4 (Pos.toNat x) (Pos.toNat y) (Pos.toNat x) (Pos.toNat y))
  | Pos.xO x, Pos.xI y =>
    congrArg PNat.succ
      (Eq.trans (congrArg2 PNat.add (Pos.toNat_add x y) (Pos.toNat_add x y))
        (nat_add_rearr4 (Pos.toNat x) (Pos.toNat y) (Pos.toNat x) (Pos.toNat y)))
  | Pos.xI x, Pos.xO y =>
    Eq.trans
      (congrArg PNat.succ
        (Eq.trans (congrArg2 PNat.add (Pos.toNat_add x y) (Pos.toNat_add x y))
          (nat_add_rearr4 (Pos.toNat x) (Pos.toNat y) (Pos.toNat x) (Pos.toNat y))))
      (Eq.symm (nat_succ_add (PNat.add (Pos.toNat x) (Pos.toNat x)) (PNat.add (Pos.toNat y) (Pos.toNat y))))
  | Pos.xI x, Pos.xI y =>
    Eq.trans (congrArg2 PNat.add (Pos.toNat_addCarry x y) (Pos.toNat_addCarry x y))
      (Eq.trans (congrArg PNat.succ (nat_succ_add (PNat.add (Pos.toNat x) (Pos.toNat y)) (PNat.add (Pos.toNat x) (Pos.toNat y))))
        (Eq.trans (congrArg PNat.succ (congrArg PNat.succ (nat_add_rearr4 (Pos.toNat x) (Pos.toNat y) (Pos.toNat x) (Pos.toNat y))))
          (congrArg PNat.succ (Eq.symm (nat_succ_add (PNat.add (Pos.toNat x) (Pos.toNat x)) (PNat.add (Pos.toNat y) (Pos.toNat y)))))))

def Pos.toNat_addCarry : forall (x y : Pos), Eq (Pos.toNat (Pos.addCarry x y)) (PNat.succ (PNat.add (Pos.toNat x) (Pos.toNat y)))
  | Pos.xH, y =>
    Eq.trans (Pos.toNat_succ (Pos.succ y))
      (congrArg PNat.succ (Eq.trans (Pos.toNat_succ y) (Eq.symm (nat_one_add (Pos.toNat y)))))
  | Pos.xO x, Pos.xH => Pos.toNat_succ (Pos.xI x)
  | Pos.xI x, Pos.xH =>
    Eq.trans (Pos.toNat_succ (Pos.xO (Pos.succ x)))
      (congrArg PNat.succ
        (Eq.trans (congrArg2 PNat.add (Pos.toNat_succ x) (Pos.toNat_succ x))
          (congrArg PNat.succ (nat_succ_add (Pos.toNat x) (Pos.toNat x)))))
  | Pos.xO x, Pos.xO y =>
    congrArg PNat.succ
      (Eq.trans (congrArg2 PNat.add (Pos.toNat_add x y) (Pos.toNat_add x y))
        (nat_add_rearr4 (Pos.toNat x) (Pos.toNat y) (Pos.toNat x) (Pos.toNat y)))
  | Pos.xO x, Pos.xI y =>
    Eq.trans (congrArg2 PNat.add (Pos.toNat_addCarry x y) (Pos.toNat_addCarry x y))
      (Eq.trans (congrArg PNat.succ (nat_succ_add (PNat.add (Pos.toNat x) (Pos.toNat y)) (PNat.add (Pos.toNat x) (Pos.toNat y))))
        (congrArg PNat.succ (congrArg PNat.succ (nat_add_rearr4 (Pos.toNat x) (Pos.toNat y) (Pos.toNat x) (Pos.toNat y)))))
  | Pos.xI x, Pos.xO y =>
    Eq.trans (congrArg2 PNat.add (Pos.toNat_addCarry x y) (Pos.toNat_addCarry x y))
      (Eq.trans (congrArg PNat.succ (nat_succ_add (PNat.add (Pos.toNat x) (Pos.toNat y)) (PNat.add (Pos.toNat x) (Pos.toNat y))))
        (Eq.trans (congrArg PNat.succ (congrArg PNat.succ (nat_add_rearr4 (Pos.toNat x) (Pos.toNat y) (Pos.toNat x) (Pos.toNat y))))
          (congrArg PNat.succ (Eq.symm (nat_succ_add (PNat.add (Pos.toNat x) (Pos.toNat x)) (PNat.add (Pos.toNat y) (Pos.toNat y)))))))
  | Pos.xI x, Pos.xI y =>
    Eq.trans (congrArg PNat.succ (congrArg2 PNat.add (Pos.toNat_addCarry x y) (Pos.toNat_addCarry x y)))
      (Eq.trans (congrArg PNat.succ (congrArg PNat.succ (nat_succ_add (PNat.add (Pos.toNat x) (Pos.toNat y)) (PNat.add (Pos.toNat x) (Pos.toNat y)))))
        (Eq.trans (congrArg PNat.succ (congrArg PNat.succ (congrArg PNat.succ (nat_add_rearr4 (Pos.toNat x) (Pos.toNat y) (Pos.toNat x) (Pos.toNat y)))))
          (congrArg PNat.succ (congrArg PNat.succ (Eq.symm (nat_succ_add (PNat.add (Pos.toNat x) (Pos.toNat x)) (PNat.add (Pos.toNat y) (Pos.toNat y))))))))
end

def Pos.toNat_mul : forall (x y : Pos), Eq (Pos.toNat (Pos.mul x y)) (PNat.mul (Pos.toNat x) (Pos.toNat y))
  | Pos.xH, y => Eq.symm (nat_one_mul (Pos.toNat y))
  | Pos.xO x, y =>
    Eq.trans (congrArg2 PNat.add (Pos.toNat_mul x y) (Pos.toNat_mul x y))
      (Eq.symm (nat_right_distrib (Pos.toNat x) (Pos.toNat x) (Pos.toNat y)))
  | Pos.xI x, y =>
    Eq.trans (Pos.toNat_add y (Pos.xO (Pos.mul x y)))
      (Eq.trans (congrArg (PNat.add (Pos.toNat y)) (congrArg2 PNat.add (Pos.toNat_mul x y) (Pos.toNat_mul x y)))
        (Eq.trans (nat_add_comm (Pos.toNat y) (PNat.add (PNat.mul (Pos.toNat x) (Pos.toNat y)) (PNat.mul (Pos.toNat x) (Pos.toNat y))))
          (Eq.trans (congrArg (fun t => PNat.add t (Pos.toNat y)) (Eq.symm (nat_right_distrib (Pos.toNat x) (Pos.toNat x) (Pos.toNat y))))
            (Eq.symm (nat_succ_mul (PNat.add (Pos.toNat x) (Pos.toNat x)) (Pos.toNat y))))))

inductive ZInt : Type where
  | zero : ZInt
  | pos (p : Pos) : ZInt
  | neg (p : Pos) : ZInt

def ZInt.negOp : ZInt -> ZInt
  | ZInt.zero => ZInt.zero
  | ZInt.pos p => ZInt.neg p
  | ZInt.neg p => ZInt.pos p

def ZInt.double : ZInt -> ZInt
  | ZInt.zero => ZInt.zero
  | ZInt.pos p => ZInt.pos (Pos.xO p)
  | ZInt.neg p => ZInt.neg (Pos.xO p)

def ZInt.doublePred : ZInt -> ZInt
  | ZInt.zero => ZInt.neg Pos.xH
  | ZInt.pos p => ZInt.pos (Pos.predDouble p)
  | ZInt.neg p => ZInt.neg (Pos.xI p)

def ZInt.doubleSucc : ZInt -> ZInt
  | ZInt.zero => ZInt.pos Pos.xH
  | ZInt.pos p => ZInt.pos (Pos.xI p)
  | ZInt.neg p => ZInt.neg (Pos.predDouble p)

def ZInt.subPos : Pos -> Pos -> ZInt
  | Pos.xH, Pos.xH => ZInt.zero
  | Pos.xH, Pos.xO q => ZInt.neg (Pos.predDouble q)
  | Pos.xH, Pos.xI q => ZInt.neg (Pos.xO q)
  | Pos.xO p, Pos.xH => ZInt.pos (Pos.predDouble p)
  | Pos.xI p, Pos.xH => ZInt.pos (Pos.xO p)
  | Pos.xO p, Pos.xO q => ZInt.double (ZInt.subPos p q)
  | Pos.xO p, Pos.xI q => ZInt.doublePred (ZInt.subPos p q)
  | Pos.xI p, Pos.xO q => ZInt.doubleSucc (ZInt.subPos p q)
  | Pos.xI p, Pos.xI q => ZInt.double (ZInt.subPos p q)

def ZInt.add : ZInt -> ZInt -> ZInt
  | ZInt.zero, y => y
  | x, ZInt.zero => x
  | ZInt.pos p, ZInt.pos q => ZInt.pos (Pos.add p q)
  | ZInt.pos p, ZInt.neg q => ZInt.subPos p q
  | ZInt.neg p, ZInt.pos q => ZInt.subPos q p
  | ZInt.neg p, ZInt.neg q => ZInt.neg (Pos.add p q)

def ZInt.sub (a b : ZInt) : ZInt := ZInt.add a (ZInt.negOp b)

def ZInt.mul : ZInt -> ZInt -> ZInt
  | ZInt.zero, _ => ZInt.zero
  | _, ZInt.zero => ZInt.zero
  | ZInt.pos p, ZInt.pos q => ZInt.pos (Pos.mul p q)
  | ZInt.pos p, ZInt.neg q => ZInt.neg (Pos.mul p q)
  | ZInt.neg p, ZInt.pos q => ZInt.neg (Pos.mul p q)
  | ZInt.neg p, ZInt.neg q => ZInt.pos (Pos.mul p q)

def ZInt.beq : ZInt -> ZInt -> Bool
  | ZInt.zero, ZInt.zero => Bool.true
  | ZInt.pos p, ZInt.pos q => Pos.beq p q
  | ZInt.neg p, ZInt.neg q => Pos.beq p q
  | _, _ => Bool.false

def ZInt.isPosBool : ZInt -> Bool
  | ZInt.pos _ => Bool.true
  | _ => Bool.false

def ZInt.isNonNegBool : ZInt -> Bool
  | ZInt.zero => Bool.true
  | ZInt.pos _ => Bool.true
  | ZInt.neg _ => Bool.false

inductive ZInt.NonNeg : ZInt -> Prop where
  | zero : ZInt.NonNeg ZInt.zero
  | pos (p : Pos) : ZInt.NonNeg (ZInt.pos p)

inductive ZInt.IsPos : ZInt -> Prop where
  | pos (p : Pos) : ZInt.IsPos (ZInt.pos p)

def ZInt.le (a b : ZInt) : Prop := ZInt.NonNeg (ZInt.sub b a)
def ZInt.lt (a b : ZInt) : Prop := ZInt.IsPos (ZInt.sub b a)

def ZInt.beq_eq : forall (x y : ZInt), Eq (ZInt.beq x y) Bool.true -> Eq x y
  | ZInt.zero, ZInt.zero, _ => Eq.refl ZInt.zero
  | ZInt.pos p, ZInt.pos q, h => congrArg ZInt.pos (Pos.beq_eq p q h)
  | ZInt.neg p, ZInt.neg q, h => congrArg ZInt.neg (Pos.beq_eq p q h)
  | ZInt.zero, ZInt.pos _, h => False.elim (bool_false_ne_true h)
  | ZInt.zero, ZInt.neg _, h => False.elim (bool_false_ne_true h)
  | ZInt.pos _, ZInt.zero, h => False.elim (bool_false_ne_true h)
  | ZInt.pos _, ZInt.neg _, h => False.elim (bool_false_ne_true h)
  | ZInt.neg _, ZInt.zero, h => False.elim (bool_false_ne_true h)
  | ZInt.neg _, ZInt.pos _, h => False.elim (bool_false_ne_true h)

def ZInt.isPos_of_bool : forall z : ZInt, Eq (ZInt.isPosBool z) Bool.true -> ZInt.IsPos z
  | ZInt.pos p, _ => ZInt.IsPos.pos p
  | ZInt.zero, h => False.elim (bool_false_ne_true h)
  | ZInt.neg _, h => False.elim (bool_false_ne_true h)

def ZInt.isNonNeg_of_bool : forall z : ZInt, Eq (ZInt.isNonNegBool z) Bool.true -> ZInt.NonNeg z
  | ZInt.zero, _ => ZInt.NonNeg.zero
  | ZInt.pos p, _ => ZInt.NonNeg.pos p
  | ZInt.neg _, h => False.elim (bool_false_ne_true h)

/- Proof-only pair interpretation `ZInt.toPair : ZInt -> Prod PNat PNat` -/

def ZInt.toPair : ZInt -> Prod PNat PNat
  | ZInt.zero => Prod.mk PNat.zero PNat.zero
  | ZInt.pos p => Prod.mk (Pos.toNat p) PNat.zero
  | ZInt.neg p => Prod.mk PNat.zero (Pos.toNat p)

def ZInt.pairEq (a b : Prod PNat PNat) : Prop :=
  Eq (PNat.add a.fst b.snd) (PNat.add b.fst a.snd)

def ZInt.eq_of_pairEq : forall (a b : ZInt), ZInt.pairEq (ZInt.toPair a) (ZInt.toPair b) -> Eq a b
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

def ZInt.double_pair : forall (z : ZInt) (p q : PNat),
    ZInt.pairEq (ZInt.toPair z) (Prod.mk p q) -> ZInt.pairEq (ZInt.toPair (ZInt.double z)) (Prod.mk (PNat.add p p) (PNat.add q q))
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

def ZInt.doublePred_pair : forall (z : ZInt) (p q : PNat),
    ZInt.pairEq (ZInt.toPair z) (Prod.mk p q) -> ZInt.pairEq (ZInt.toPair (ZInt.doublePred z)) (Prod.mk (PNat.add p p) (PNat.succ (PNat.add q q)))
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

def ZInt.doubleSucc_pair : forall (z : ZInt) (p q : PNat),
    ZInt.pairEq (ZInt.toPair z) (Prod.mk p q) -> ZInt.pairEq (ZInt.toPair (ZInt.doubleSucc z)) (Prod.mk (PNat.succ (PNat.add p p)) (PNat.add q q))
  | ZInt.zero, p, q, h =>
    have hpq : Eq q p := Eq.trans (Eq.symm (nat_zero_add q)) h
    Eq.trans (nat_one_add (PNat.add q q))
      (congrArg PNat.succ (congrArg2 PNat.add hpq hpq))
  | ZInt.pos r, _p, q, h =>
    Eq.trans (nat_succ_add (PNat.add (Pos.toNat r) (Pos.toNat r)) (PNat.add q q))
      (congrArg PNat.succ (Eq.trans (nat_add_rearr4 (Pos.toNat r) (Pos.toNat r) q q) (congrArg2 PNat.add h h)))
  | ZInt.neg r, p, q, h =>
    have h1 : Eq q (PNat.add p (Pos.toNat r)) := Eq.trans (Eq.symm (nat_zero_add q)) h
    Eq.trans (nat_zero_add (PNat.add q q))
      (Eq.trans (congrArg2 PNat.add h1 h1)
        (Eq.trans (nat_add_rearr4 p (Pos.toNat r) p (Pos.toNat r))
          (Eq.trans (congrArg (PNat.add (PNat.add p p)) (Eq.symm (Pos.toNat_predDouble r)))
            (Eq.symm (nat_succ_add (PNat.add p p) (Pos.toNat (Pos.predDouble r)))))))

def ZInt.subPos_pair : forall (p q : Pos),
    ZInt.pairEq (ZInt.toPair (ZInt.subPos p q)) (Prod.mk (Pos.toNat p) (Pos.toNat q))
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
  | Pos.xO p, Pos.xO q => ZInt.double_pair (ZInt.subPos p q) (Pos.toNat p) (Pos.toNat q) (ZInt.subPos_pair p q)
  | Pos.xO p, Pos.xI q => ZInt.doublePred_pair (ZInt.subPos p q) (Pos.toNat p) (Pos.toNat q) (ZInt.subPos_pair p q)
  | Pos.xI p, Pos.xO q => ZInt.doubleSucc_pair (ZInt.subPos p q) (Pos.toNat p) (Pos.toNat q) (ZInt.subPos_pair p q)
  | Pos.xI p, Pos.xI q =>
    have hd := ZInt.double_pair (ZInt.subPos p q) (Pos.toNat p) (Pos.toNat q) (ZInt.subPos_pair p q)
    Eq.trans (congrArg PNat.succ hd) (Eq.symm (nat_succ_add (PNat.add (Pos.toNat p) (Pos.toNat p)) (ZInt.toPair (ZInt.double (ZInt.subPos p q))).snd))

def ZInt.add_pair : forall (a b : ZInt),
    ZInt.pairEq (ZInt.toPair (ZInt.add a b))
      (Prod.mk (PNat.add (ZInt.toPair a).fst (ZInt.toPair b).fst) (PNat.add (ZInt.toPair a).snd (ZInt.toPair b).snd))
  | ZInt.zero, b =>
    Eq.trans (congrArg (PNat.add (ZInt.toPair b).fst) (nat_zero_add (ZInt.toPair b).snd))
      (congrArg (fun t => PNat.add t (ZInt.toPair b).snd) (Eq.symm (nat_zero_add (ZInt.toPair b).fst)))
  | ZInt.pos p, ZInt.zero => Eq.refl (Pos.toNat p)
  | ZInt.neg p, ZInt.zero =>
    Eq.trans (nat_zero_add (Pos.toNat p)) (Eq.symm (nat_zero_add (Pos.toNat p)))
  | ZInt.pos p, ZInt.pos q => Pos.toNat_add p q
  | ZInt.neg p, ZInt.neg q =>
    Eq.trans (nat_zero_add (PNat.add (Pos.toNat p) (Pos.toNat q)))
      (Eq.trans (Eq.symm (Pos.toNat_add p q)) (Eq.symm (nat_zero_add (Pos.toNat (Pos.add p q)))))
  | ZInt.pos p, ZInt.neg q =>
    Eq.trans (congrArg (PNat.add (ZInt.toPair (ZInt.subPos p q)).fst) (nat_zero_add (Pos.toNat q)))
      (ZInt.subPos_pair p q)
  | ZInt.neg p, ZInt.pos q =>
    Eq.trans (ZInt.subPos_pair q p)
      (congrArg (fun t => PNat.add t (ZInt.toPair (ZInt.subPos q p)).snd) (Eq.symm (nat_zero_add (Pos.toNat q))))

def ZInt.neg_pair : forall (a : ZInt),
    ZInt.pairEq (ZInt.toPair (ZInt.negOp a)) (Prod.mk (ZInt.toPair a).snd (ZInt.toPair a).fst)
  | ZInt.zero => Eq.refl PNat.zero
  | ZInt.pos p => Eq.trans (nat_zero_add (Pos.toNat p)) (Eq.symm (nat_zero_add (Pos.toNat p)))
  | ZInt.neg p => Eq.refl (Pos.toNat p)

def ZInt.mul_pair : forall (a b : ZInt),
    ZInt.pairEq (ZInt.toPair (ZInt.mul a b))
      (Prod.mk (PNat.add (PNat.mul (ZInt.toPair a).fst (ZInt.toPair b).fst) (PNat.mul (ZInt.toPair a).snd (ZInt.toPair b).snd))
               (PNat.add (PNat.mul (ZInt.toPair a).fst (ZInt.toPair b).snd) (PNat.mul (ZInt.toPair a).snd (ZInt.toPair b).fst)))
  | ZInt.zero, b =>
    have h1 : Eq (PNat.add (PNat.mul PNat.zero (ZInt.toPair b).snd) (PNat.mul PNat.zero (ZInt.toPair b).fst)) PNat.zero :=
      congrArg2 PNat.add (nat_zero_mul (ZInt.toPair b).snd) (nat_zero_mul (ZInt.toPair b).fst)
    have h2 : Eq (PNat.add (PNat.mul PNat.zero (ZInt.toPair b).fst) (PNat.mul PNat.zero (ZInt.toPair b).snd)) PNat.zero :=
      congrArg2 PNat.add (nat_zero_mul (ZInt.toPair b).fst) (nat_zero_mul (ZInt.toPair b).snd)
    Eq.trans (nat_zero_add _) (Eq.trans h1 (Eq.symm h2))
  | ZInt.pos _p, ZInt.zero => Eq.refl PNat.zero
  | ZInt.neg _p, ZInt.zero => Eq.refl PNat.zero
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

def ZInt.pairEq_symm {a b : Prod PNat PNat} (h : ZInt.pairEq a b) : ZInt.pairEq b a := Eq.symm h

def ZInt.pairEq_trans {a b c : Prod PNat PNat} (h1 : ZInt.pairEq a b) (h2 : ZInt.pairEq b c) : ZInt.pairEq a c :=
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

def ZInt.pairEq_add {a1 a2 b1 b2 : Prod PNat PNat} (ha : ZInt.pairEq a1 a2) (hb : ZInt.pairEq b1 b2) :
    ZInt.pairEq (Prod.mk (PNat.add a1.fst b1.fst) (PNat.add a1.snd b1.snd))
           (Prod.mk (PNat.add a2.fst b2.fst) (PNat.add a2.snd b2.snd)) :=
  Eq.trans (nat_add_rearr4 a1.fst b1.fst a2.snd b2.snd)
    (Eq.trans (congrArg2 PNat.add ha hb)
      (Eq.symm (nat_add_rearr4 a2.fst b2.fst a1.snd b1.snd)))

/-! ### `ZInt` Ring Laws (via `toPair` + `pairEq`) -/

def ZInt.one : ZInt := ZInt.pos Pos.xH
def ZInt.negOne : ZInt := ZInt.neg Pos.xH

def ZInt.pairEq_mk {x1 y1 x2 y2 : PNat} (hx : Eq x1 x2) (hy : Eq y1 y2) :
    pairEq (Prod.mk x1 y1) (Prod.mk x2 y2) :=
  congrArg2 PNat.add hx (Eq.symm hy)

def ZInt.pairEq_swap {a b : Prod PNat PNat} (h : pairEq a b) :
    pairEq (Prod.mk a.snd a.fst) (Prod.mk b.snd b.fst) :=
  Eq.trans (nat_add_comm a.snd b.fst) (Eq.trans (Eq.symm h) (nat_add_comm a.fst b.snd))

def ZInt.pairEq_mul {a1 a2 b1 b2 : Prod PNat PNat} (ha : pairEq a1 a2) (hb : pairEq b1 b2) :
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

def ZInt.pairEq_refl (p : Prod PNat PNat) : pairEq p p := Eq.refl _

def ZInt.zero_add (a : ZInt) : Eq (add ZInt.zero a) a := Eq.refl a

def ZInt.add_zero : forall a : ZInt, Eq (add a ZInt.zero) a
  | ZInt.zero => Eq.refl ZInt.zero
  | ZInt.pos p => Eq.refl (ZInt.pos p)
  | ZInt.neg p => Eq.refl (ZInt.neg p)

def ZInt.add_comm (a b : ZInt) : Eq (add a b) (add b a) :=
  eq_of_pairEq (add a b) (add b a)
    (pairEq_trans (add_pair a b)
      (pairEq_trans
        (ZInt.pairEq_mk (nat_add_comm (toPair a).fst (toPair b).fst)
                   (nat_add_comm (toPair a).snd (toPair b).snd))
        (pairEq_symm (add_pair b a))))

def ZInt.add_assoc (a b c : ZInt) : Eq (add (add a b) c) (add a (add b c)) :=
  eq_of_pairEq (add (add a b) c) (add a (add b c))
    (pairEq_trans (add_pair (add a b) c)
      (pairEq_trans (pairEq_add (add_pair a b) (ZInt.pairEq_refl (toPair c)))
        (pairEq_trans
          (ZInt.pairEq_mk (nat_add_assoc (toPair a).fst (toPair b).fst (toPair c).fst)
                     (nat_add_assoc (toPair a).snd (toPair b).snd (toPair c).snd))
          (pairEq_trans (pairEq_add (ZInt.pairEq_refl (toPair a)) (pairEq_symm (add_pair b c)))
            (pairEq_symm (add_pair a (add b c)))))))

def ZInt.neg_neg : forall a : ZInt, Eq (negOp (negOp a)) a
  | ZInt.zero => Eq.refl ZInt.zero
  | ZInt.pos p => Eq.refl (ZInt.pos p)
  | ZInt.neg p => Eq.refl (ZInt.neg p)

def ZInt.neg_add (a b : ZInt) : Eq (negOp (add a b)) (add (negOp a) (negOp b)) :=
  eq_of_pairEq (negOp (add a b)) (add (negOp a) (negOp b))
    (pairEq_trans (neg_pair (add a b))
      (pairEq_trans
        (ZInt.pairEq_swap (add_pair a b))
        (pairEq_trans
          (pairEq_add (pairEq_symm (neg_pair a)) (pairEq_symm (neg_pair b)))
          (pairEq_symm (add_pair (negOp a) (negOp b))))))

def ZInt.sub_self (a : ZInt) : Eq (sub a a) ZInt.zero :=
  eq_of_pairEq (sub a a) ZInt.zero
    (pairEq_trans (add_pair a (negOp a))
      (pairEq_trans (pairEq_add (ZInt.pairEq_refl (toPair a)) (neg_pair a))
        (Eq.trans (nat_add_comm (toPair a).fst (toPair a).snd)
          (Eq.symm (nat_zero_add (PNat.add (toPair a).snd (toPair a).fst))))))

def ZInt.zero_mul (a : ZInt) : Eq (mul ZInt.zero a) ZInt.zero := Eq.refl ZInt.zero

def ZInt.mul_zero : forall a : ZInt, Eq (mul a ZInt.zero) ZInt.zero
  | ZInt.zero => Eq.refl ZInt.zero
  | ZInt.pos _ => Eq.refl ZInt.zero
  | ZInt.neg _ => Eq.refl ZInt.zero

def ZInt.one_mul : forall a : ZInt, Eq (mul ZInt.one a) a
  | ZInt.zero => Eq.refl ZInt.zero
  | ZInt.pos p => Eq.refl (ZInt.pos p)
  | ZInt.neg p => Eq.refl (ZInt.neg p)

def ZInt.mul_comm (a b : ZInt) : Eq (mul a b) (mul b a) :=
  eq_of_pairEq (mul a b) (mul b a)
    (pairEq_trans (mul_pair a b)
      (pairEq_trans
        (ZInt.pairEq_mk
          (congrArg2 PNat.add (nat_mul_comm (toPair a).fst (toPair b).fst)
                              (nat_mul_comm (toPair a).snd (toPair b).snd))
          (Eq.trans
            (congrArg2 PNat.add (nat_mul_comm (toPair a).fst (toPair b).snd)
                                (nat_mul_comm (toPair a).snd (toPair b).fst))
            (nat_add_comm (PNat.mul (toPair b).snd (toPair a).fst)
                          (PNat.mul (toPair b).fst (toPair a).snd))))
        (pairEq_symm (mul_pair b a))))

def ZInt.mul_one (a : ZInt) : Eq (mul a ZInt.one) a :=
  Eq.trans (ZInt.mul_comm a ZInt.one) (ZInt.one_mul a)

def ZInt.neg_mul (a b : ZInt) : Eq (mul (negOp a) b) (negOp (mul a b)) :=
  eq_of_pairEq (mul (negOp a) b) (negOp (mul a b))
    (pairEq_trans (mul_pair (negOp a) b)
      (pairEq_trans (ZInt.pairEq_mul (neg_pair a) (ZInt.pairEq_refl (toPair b)))
        (pairEq_trans
          (ZInt.pairEq_mk
            (nat_add_comm (PNat.mul (toPair a).snd (toPair b).fst) (PNat.mul (toPair a).fst (toPair b).snd))
            (nat_add_comm (PNat.mul (toPair a).snd (toPair b).snd) (PNat.mul (toPair a).fst (toPair b).fst)))
          (pairEq_trans (ZInt.pairEq_swap (pairEq_symm (mul_pair a b))) (pairEq_symm (neg_pair (mul a b)))))))

def ZInt.mul_neg (a b : ZInt) : Eq (mul a (negOp b)) (negOp (mul a b)) :=
  Eq.trans (ZInt.mul_comm a (negOp b))
    (Eq.trans (ZInt.neg_mul b a) (congrArg negOp (ZInt.mul_comm b a)))

def ZInt.neg_one_mul (a : ZInt) : Eq (mul ZInt.negOne a) (negOp a) :=
  Eq.trans (ZInt.neg_mul ZInt.one a) (congrArg negOp (ZInt.one_mul a))

def ZInt.mul_add (a b c : ZInt) : Eq (mul a (add b c)) (add (mul a b) (mul a c)) :=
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
      (pairEq_trans (ZInt.pairEq_mul (ZInt.pairEq_refl (toPair a)) (add_pair b c))
        (pairEq_trans (ZInt.pairEq_mk pn1 pn2)
          (pairEq_trans (pairEq_add (pairEq_symm (mul_pair a b)) (pairEq_symm (mul_pair a c)))
            (pairEq_symm (add_pair (mul a b) (mul a c)))))))

def ZInt.add_mul (a b c : ZInt) : Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  Eq.trans (ZInt.mul_comm (add a b) c)
    (Eq.trans (ZInt.mul_add c a b) (congrArg2 add (ZInt.mul_comm c a) (ZInt.mul_comm c b)))

def ZInt.mul_sub (a b c : ZInt) : Eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  Eq.trans (ZInt.mul_add a b (negOp c)) (congrArg (add (mul a b)) (ZInt.mul_neg a c))

def ZInt.sub_mul (a b c : ZInt) : Eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  Eq.trans (ZInt.add_mul a (negOp b) c) (congrArg (add (mul a c)) (ZInt.neg_mul b c))

def ZInt.mul_assoc (a b c : ZInt) : Eq (mul (mul a b) c) (mul a (mul b c)) :=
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
      (pairEq_trans (ZInt.pairEq_mul (mul_pair a b) (ZInt.pairEq_refl (toPair c)))
        (pairEq_trans (ZInt.pairEq_mk h1 h2)
          (pairEq_trans (ZInt.pairEq_mul (ZInt.pairEq_refl (toPair a)) (pairEq_symm (mul_pair b c)))
            (pairEq_symm (mul_pair a (mul b c)))))))

def ZInt.mul_right_comm (a b c : ZInt) : Eq (mul (mul a b) c) (mul (mul a c) b) :=
  Eq.trans (ZInt.mul_assoc a b c) (Eq.trans (congrArg (mul a) (ZInt.mul_comm b c)) (Eq.symm (ZInt.mul_assoc a c b)))

def ZInt.mul_left_comm (a b c : ZInt) : Eq (mul a (mul b c)) (mul b (mul a c)) :=
  Eq.trans (Eq.symm (ZInt.mul_assoc a b c)) (Eq.trans (congrArg (fun t => mul t c) (ZInt.mul_comm a b)) (ZInt.mul_assoc b a c))

def ZInt.mul_mul_mul_comm (a b c d : ZInt) : Eq (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) :=
  Eq.trans (ZInt.mul_assoc a b (mul c d))
    (Eq.trans (congrArg (mul a) (ZInt.mul_left_comm b c d)) (Eq.symm (ZInt.mul_assoc a c (mul b d))))

/-! ### `ZInt` Order & Cancellation Laws (Direct Structural Matches) -/

def ZInt.zero_ne_pos {p : Pos} (h : Eq ZInt.zero (ZInt.pos p)) : False :=
  @Eq.ndrec ZInt ZInt.zero (fun z => match z with | ZInt.zero => True | _ => False) True.intro (ZInt.pos p) h

def ZInt.zero_ne_neg {p : Pos} (h : Eq ZInt.zero (ZInt.neg p)) : False :=
  @Eq.ndrec ZInt ZInt.zero (fun z => match z with | ZInt.zero => True | _ => False) True.intro (ZInt.neg p) h

def ZInt.nonneg_neg_false {p : Pos} (h : NonNeg (ZInt.neg p)) : False :=
  @NonNeg.rec (fun z _ => match z with | ZInt.neg _ => False | _ => True) True.intro (fun _ => True.intro) (ZInt.neg p) h

def ZInt.sub_eq_zero_of_eq {a b : ZInt} (h : Eq a b) : Eq (sub a b) ZInt.zero :=
  Eq.trans (congrArg (fun t => sub t b) h) (ZInt.sub_self b)

def ZInt.eq_of_sub_eq_zero {a b : ZInt} (h : Eq (sub a b) ZInt.zero) : Eq a b :=
  have h1 : Eq (add (sub a b) b) b := Eq.trans (congrArg (fun t => add t b) h) (ZInt.zero_add b)
  have h2 : Eq (add (sub a b) b) a :=
    Eq.trans (ZInt.add_assoc a (negOp b) b)
      (Eq.trans (congrArg (add a) (Eq.trans (ZInt.add_comm (negOp b) b) (ZInt.sub_self b))) (ZInt.add_zero a))
  Eq.trans (Eq.symm h2) h1

def ZInt.mul_eq_zero : forall {a b : ZInt}, Eq (mul a b) ZInt.zero -> Or (Eq a ZInt.zero) (Eq b ZInt.zero)
  | ZInt.zero, _, _ => Or.inl (Eq.refl ZInt.zero)
  | _, ZInt.zero, _ => Or.inr (Eq.refl ZInt.zero)
  | ZInt.pos _, ZInt.pos _, h => False.elim (ZInt.zero_ne_pos (Eq.symm h))
  | ZInt.pos _, ZInt.neg _, h => False.elim (ZInt.zero_ne_neg (Eq.symm h))
  | ZInt.neg _, ZInt.pos _, h => False.elim (ZInt.zero_ne_neg (Eq.symm h))
  | ZInt.neg _, ZInt.neg _, h => False.elim (ZInt.zero_ne_pos (Eq.symm h))

def ZInt.eq_of_mul_eq_mul_right {a b c : ZInt} (hc : Ne c ZInt.zero) (h : Eq (mul a c) (mul b c)) : Eq a b :=
  have hsub : Eq (mul (sub a b) c) ZInt.zero :=
    Eq.trans (ZInt.sub_mul a b c) (Eq.trans (congrArg (fun t => sub t (mul b c)) h) (ZInt.sub_self (mul b c)))
  match ZInt.mul_eq_zero hsub with
  | Or.inl hab => ZInt.eq_of_sub_eq_zero hab
  | Or.inr hcz => False.elim (hc hcz)

def ZInt.le_refl (a : ZInt) : le a a :=
  Eq.subst (motive := NonNeg) (Eq.symm (ZInt.sub_self a)) NonNeg.zero

def ZInt.nonneg_of_zero_le {a : ZInt} (h : le ZInt.zero a) : NonNeg a :=
  Eq.subst (motive := NonNeg) (ZInt.add_zero a) h

def ZInt.zero_le_of_nonneg {a : ZInt} (h : NonNeg a) : le ZInt.zero a :=
  Eq.subst (motive := NonNeg) (Eq.symm (ZInt.add_zero a)) h

def ZInt.add_nonneg {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b) : NonNeg (add a b) :=
  match ha, hb with
  | NonNeg.zero, NonNeg.zero => NonNeg.zero
  | NonNeg.zero, NonNeg.pos q => NonNeg.pos q
  | NonNeg.pos p, NonNeg.zero => NonNeg.pos p
  | NonNeg.pos p, NonNeg.pos q => NonNeg.pos (Pos.add p q)

def ZInt.mul_nonneg {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b) : NonNeg (mul a b) :=
  match ha, hb with
  | NonNeg.zero, _ => NonNeg.zero
  | NonNeg.pos _, NonNeg.zero => NonNeg.zero
  | NonNeg.pos p, NonNeg.pos q => NonNeg.pos (Pos.mul p q)

def ZInt.mul_pos {a b : ZInt} (ha : IsPos a) (hb : IsPos b) : IsPos (mul a b) :=
  match ha, hb with
  | IsPos.pos p, IsPos.pos q => IsPos.pos (Pos.mul p q)

def ZInt.nonneg_of_isPos {a : ZInt} (h : IsPos a) : NonNeg a :=
  match h with
  | IsPos.pos p => NonNeg.pos p

def ZInt.ne_zero_of_isPos {a : ZInt} (h : IsPos a) : Ne a ZInt.zero :=
  match h with
  | IsPos.pos _ => fun hz => ZInt.zero_ne_pos (Eq.symm hz)

def ZInt.mul_le_mul_of_nonneg_right {a b c : ZInt} (h : le a b) (hc : NonNeg c) : le (mul a c) (mul b c) :=
  Eq.subst (motive := NonNeg) (ZInt.sub_mul b a c) (ZInt.mul_nonneg h hc)

def ZInt.nonneg_of_mul_nonneg_right {a b : ZInt} (hab : NonNeg (mul a b)) (ha : IsPos a) : NonNeg b :=
  match ha, b, hab with
  | IsPos.pos _, ZInt.zero, _ => NonNeg.zero
  | IsPos.pos _, ZInt.pos q, _ => NonNeg.pos q
  | IsPos.pos _, ZInt.neg _, hab => False.elim (ZInt.nonneg_neg_false hab)

def ZInt.sq_nonneg : forall a : ZInt, NonNeg (mul a a)
  | ZInt.zero => NonNeg.zero
  | ZInt.pos p => NonNeg.pos (Pos.mul p p)
  | ZInt.neg p => NonNeg.pos (Pos.mul p p)

def ZInt.eq_zero_of_nonneg_add_eq_zero {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b)
    (hab : Eq (add a b) ZInt.zero) : And (Eq a ZInt.zero) (Eq b ZInt.zero) :=
  match ha, hb, hab with
  | NonNeg.zero, NonNeg.zero, _ => And.intro (Eq.refl ZInt.zero) (Eq.refl ZInt.zero)
  | NonNeg.zero, NonNeg.pos _, hab => False.elim (ZInt.zero_ne_pos (Eq.symm hab))
  | NonNeg.pos _, NonNeg.zero, hab => False.elim (ZInt.zero_ne_pos (Eq.symm hab))
  | NonNeg.pos _, NonNeg.pos _, hab => False.elim (ZInt.zero_ne_pos (Eq.symm hab))

def ZInt.sq_eq_zero_of_mul {a : ZInt} (h : Eq (mul a a) ZInt.zero) : Eq a ZInt.zero :=
  match ZInt.mul_eq_zero h with
  | Or.inl ha => ha
  | Or.inr ha => ha

/-! ## 3. Exact Constructive Rationals (`QRat`) over `ZInt` & `Pos` -/

structure QRat where
  num : ZInt
  den : Pos

def QRat.denZ (a : QRat) : ZInt := ZInt.pos a.den

def QRat.den_pos (a : QRat) : ZInt.IsPos (QRat.denZ a) := ZInt.IsPos.pos a.den
def QRat.den_nonneg (a : QRat) : ZInt.NonNeg (QRat.denZ a) := ZInt.NonNeg.pos a.den
def QRat.den_ne_zero (a : QRat) : Ne (QRat.denZ a) ZInt.zero := ZInt.ne_zero_of_isPos (QRat.den_pos a)

def QRat.ofZInt (n : ZInt) : QRat := QRat.mk n Pos.xH
def QRat.zero : QRat := QRat.ofZInt ZInt.zero
def QRat.one : QRat := QRat.ofZInt ZInt.one
def QRat.rat (n : ZInt) (d : Pos) : QRat := QRat.mk n d
def QRat.neg (a : QRat) : QRat := QRat.mk (ZInt.negOp a.num) a.den

def QRat.add (a b : QRat) : QRat :=
  QRat.mk (ZInt.add (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul b.num (QRat.denZ a))) (Pos.mul a.den b.den)

def QRat.sub (a b : QRat) : QRat := QRat.add a (QRat.neg b)

def QRat.mul (a b : QRat) : QRat :=
  QRat.mk (ZInt.mul a.num b.num) (Pos.mul a.den b.den)

def QRat.divPos (a : QRat) (d : Pos) : QRat :=
  QRat.mk a.num (Pos.mul a.den d)

def QRat.scaleRat (n : ZInt) (d : Pos) (a : QRat) : QRat :=
  QRat.mul (QRat.rat n d) a

def QRat.pow (a : QRat) : PNat -> QRat
  | PNat.zero => QRat.one
  | PNat.succ k => QRat.mul a (QRat.pow a k)

def QRat.Eqv (a b : QRat) : Prop := Eq (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul b.num (QRat.denZ a))
def QRat.Le (a b : QRat) : Prop := ZInt.le (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul b.num (QRat.denZ a))

def QRat.eqv_refl (a : QRat) : QRat.Eqv a a := Eq.refl _
def QRat.eqv_symm {a b : QRat} (h : QRat.Eqv a b) : QRat.Eqv b a := Eq.symm h

def QRat.eqv_trans {a b c : QRat} (hab : QRat.Eqv a b) (hbc : QRat.Eqv b c) : QRat.Eqv a c :=
  ZInt.eq_of_mul_eq_mul_right (QRat.den_ne_zero b) (
    have h1 : Eq (ZInt.mul (ZInt.mul a.num (QRat.denZ c)) (QRat.denZ b))
                 (ZInt.mul (ZInt.mul a.num (QRat.denZ b)) (QRat.denZ c)) :=
      ZInt.mul_right_comm a.num (QRat.denZ c) (QRat.denZ b)
    have h2 : Eq (ZInt.mul (ZInt.mul a.num (QRat.denZ b)) (QRat.denZ c))
                 (ZInt.mul (ZInt.mul b.num (QRat.denZ a)) (QRat.denZ c)) :=
      congrArg (fun t => ZInt.mul t (QRat.denZ c)) hab
    have h3 : Eq (ZInt.mul (ZInt.mul b.num (QRat.denZ a)) (QRat.denZ c))
                 (ZInt.mul (ZInt.mul b.num (QRat.denZ c)) (QRat.denZ a)) :=
      ZInt.mul_right_comm b.num (QRat.denZ a) (QRat.denZ c)
    have h4 : Eq (ZInt.mul (ZInt.mul b.num (QRat.denZ c)) (QRat.denZ a))
                 (ZInt.mul (ZInt.mul c.num (QRat.denZ b)) (QRat.denZ a)) :=
      congrArg (fun t => ZInt.mul t (QRat.denZ a)) hbc
    have h5 : Eq (ZInt.mul (ZInt.mul c.num (QRat.denZ b)) (QRat.denZ a))
                 (ZInt.mul (ZInt.mul c.num (QRat.denZ a)) (QRat.denZ b)) :=
      ZInt.mul_right_comm c.num (QRat.denZ b) (QRat.denZ a)
    Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h4 h5))))

def QRat.num_zero_of_eqv_zero {a : QRat} (h : QRat.Eqv a QRat.zero) : Eq a.num ZInt.zero :=
  Eq.trans (Eq.symm (ZInt.mul_one a.num)) h

def QRat.eqv_zero_of_num_zero {a : QRat} (h : Eq a.num ZInt.zero) : QRat.Eqv a QRat.zero :=
  Eq.trans (ZInt.mul_one a.num) h

def QRat.neg_congr {a b : QRat} (h : QRat.Eqv a b) : QRat.Eqv (QRat.neg a) (QRat.neg b) :=
  Eq.trans (ZInt.neg_mul a.num (QRat.denZ b))
    (Eq.trans (congrArg ZInt.negOp h) (Eq.symm (ZInt.neg_mul b.num (QRat.denZ a))))

def QRat.add_congr {a1 a2 b1 b2 : QRat} (ha : QRat.Eqv a1 a2) (hb : QRat.Eqv b1 b2) : QRat.Eqv (QRat.add a1 b1) (QRat.add a2 b2) :=
  have t1 : Eq (ZInt.mul (ZInt.mul a1.num (QRat.denZ b1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2)))
               (ZInt.mul (ZInt.mul a2.num (QRat.denZ b2)) (ZInt.mul (QRat.denZ a1) (QRat.denZ b1))) :=
    Eq.trans (ZInt.mul_mul_mul_comm a1.num (QRat.denZ b1) (QRat.denZ a2) (QRat.denZ b2))
      (Eq.trans (congrArg2 ZInt.mul ha (ZInt.mul_comm (QRat.denZ b1) (QRat.denZ b2)))
        (Eq.symm (ZInt.mul_mul_mul_comm a2.num (QRat.denZ b2) (QRat.denZ a1) (QRat.denZ b1))))
  have t2 : Eq (ZInt.mul (ZInt.mul b1.num (QRat.denZ a1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2)))
               (ZInt.mul (ZInt.mul b2.num (QRat.denZ a2)) (ZInt.mul (QRat.denZ a1) (QRat.denZ b1))) :=
    Eq.trans (congrArg (ZInt.mul (ZInt.mul b1.num (QRat.denZ a1))) (ZInt.mul_comm (QRat.denZ a2) (QRat.denZ b2)))
      (Eq.trans (ZInt.mul_mul_mul_comm b1.num (QRat.denZ a1) (QRat.denZ b2) (QRat.denZ a2))
        (Eq.trans (congrArg2 ZInt.mul hb (ZInt.mul_comm (QRat.denZ a1) (QRat.denZ a2)))
          (Eq.trans (Eq.symm (ZInt.mul_mul_mul_comm b2.num (QRat.denZ a2) (QRat.denZ b1) (QRat.denZ a1)))
            (congrArg (ZInt.mul (ZInt.mul b2.num (QRat.denZ a2))) (ZInt.mul_comm (QRat.denZ b1) (QRat.denZ a1))))))
  Eq.trans (ZInt.add_mul (ZInt.mul a1.num (QRat.denZ b1)) (ZInt.mul b1.num (QRat.denZ a1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2)))
    (Eq.trans (congrArg2 ZInt.add t1 t2)
      (Eq.symm (ZInt.add_mul (ZInt.mul a2.num (QRat.denZ b2)) (ZInt.mul b2.num (QRat.denZ a2)) (ZInt.mul (QRat.denZ a1) (QRat.denZ b1)))))

def QRat.sub_congr {a1 a2 b1 b2 : QRat} (ha : QRat.Eqv a1 a2) (hb : QRat.Eqv b1 b2) : QRat.Eqv (QRat.sub a1 b1) (QRat.sub a2 b2) :=
  QRat.add_congr ha (QRat.neg_congr hb)

def QRat.mul_congr {a1 a2 b1 b2 : QRat} (ha : QRat.Eqv a1 a2) (hb : QRat.Eqv b1 b2) : QRat.Eqv (QRat.mul a1 b1) (QRat.mul a2 b2) :=
  Eq.trans (ZInt.mul_mul_mul_comm a1.num b1.num (QRat.denZ a2) (QRat.denZ b2))
    (Eq.trans (congrArg2 ZInt.mul ha hb)
      (Eq.symm (ZInt.mul_mul_mul_comm a2.num b2.num (QRat.denZ a1) (QRat.denZ b1))))

def QRat.divPos_congr {a b : QRat} (d : Pos) (h : QRat.Eqv a b) : QRat.Eqv (QRat.divPos a d) (QRat.divPos b d) :=
  Eq.trans (Eq.symm (ZInt.mul_assoc a.num (QRat.denZ b) (ZInt.pos d)))
    (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.pos d)) h)
      (ZInt.mul_assoc b.num (QRat.denZ a) (ZInt.pos d)))

def QRat.pow_congr {a b : QRat} (h : QRat.Eqv a b) : forall k : PNat, QRat.Eqv (QRat.pow a k) (QRat.pow b k)
  | PNat.zero => QRat.eqv_refl QRat.one
  | PNat.succ k => QRat.mul_congr h (QRat.pow_congr h k)

def QRat.le_congr {a1 a2 b1 b2 : QRat} (ha : QRat.Eqv a1 a2) (hb : QRat.Eqv b1 b2) (h : QRat.Le a1 b1) : QRat.Le a2 b2 :=
  have hpos : ZInt.IsPos (ZInt.mul (QRat.denZ a1) (QRat.denZ b1)) := ZInt.mul_pos (QRat.den_pos a1) (QRat.den_pos b1)
  have hmul : ZInt.le (ZInt.mul (ZInt.mul a1.num (QRat.denZ b1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2)))
                      (ZInt.mul (ZInt.mul b1.num (QRat.denZ a1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2))) :=
    ZInt.mul_le_mul_of_nonneg_right h (ZInt.mul_nonneg (QRat.den_nonneg a2) (QRat.den_nonneg b2))
  have hl : Eq (ZInt.mul (ZInt.mul a1.num (QRat.denZ b1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2)))
               (ZInt.mul (ZInt.mul (QRat.denZ a1) (QRat.denZ b1)) (ZInt.mul a2.num (QRat.denZ b2))) :=
    Eq.trans (ZInt.mul_mul_mul_comm a1.num (QRat.denZ b1) (QRat.denZ a2) (QRat.denZ b2))
      (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (QRat.denZ b1) (QRat.denZ b2))) ha)
        (Eq.trans (ZInt.mul_mul_mul_comm a2.num (QRat.denZ a1) (QRat.denZ b1) (QRat.denZ b2))
          (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (QRat.denZ a1) (QRat.denZ b2))) (ZInt.mul_comm a2.num (QRat.denZ b1)))
            (Eq.trans (ZInt.mul_mul_mul_comm (QRat.denZ b1) a2.num (QRat.denZ a1) (QRat.denZ b2))
              (congrArg (fun t => ZInt.mul t (ZInt.mul a2.num (QRat.denZ b2))) (ZInt.mul_comm (QRat.denZ b1) (QRat.denZ a1)))))))
  have hr : Eq (ZInt.mul (ZInt.mul b1.num (QRat.denZ a1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2)))
               (ZInt.mul (ZInt.mul (QRat.denZ a1) (QRat.denZ b1)) (ZInt.mul b2.num (QRat.denZ a2))) :=
    Eq.trans (congrArg (ZInt.mul (ZInt.mul b1.num (QRat.denZ a1))) (ZInt.mul_comm (QRat.denZ a2) (QRat.denZ b2)))
      (Eq.trans (ZInt.mul_mul_mul_comm b1.num (QRat.denZ a1) (QRat.denZ b2) (QRat.denZ a2))
        (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (QRat.denZ a1) (QRat.denZ a2))) hb)
          (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (QRat.denZ a1) (QRat.denZ a2))) (ZInt.mul_comm b2.num (QRat.denZ b1)))
            (Eq.trans (ZInt.mul_mul_mul_comm (QRat.denZ b1) b2.num (QRat.denZ a1) (QRat.denZ a2))
              (congrArg (fun t => ZInt.mul t (ZInt.mul b2.num (QRat.denZ a2))) (ZInt.mul_comm (QRat.denZ b1) (QRat.denZ a1)))))))
  have hsub_eq : Eq (ZInt.sub (ZInt.mul (ZInt.mul b1.num (QRat.denZ a1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2)))
                              (ZInt.mul (ZInt.mul a1.num (QRat.denZ b1)) (ZInt.mul (QRat.denZ a2) (QRat.denZ b2))))
                    (ZInt.mul (ZInt.mul (QRat.denZ a1) (QRat.denZ b1))
                              (ZInt.sub (ZInt.mul b2.num (QRat.denZ a2)) (ZInt.mul a2.num (QRat.denZ b2)))) :=
    Eq.trans (congrArg2 ZInt.sub hr hl)
      (Eq.symm (ZInt.mul_sub (ZInt.mul (QRat.denZ a1) (QRat.denZ b1)) (ZInt.mul b2.num (QRat.denZ a2)) (ZInt.mul a2.num (QRat.denZ b2))))
  ZInt.nonneg_of_mul_nonneg_right (Eq.subst (motive := ZInt.NonNeg) hsub_eq hmul) hpos

def QRat.add_comm (a b : QRat) : QRat.Eqv (QRat.add a b) (QRat.add b a) :=
  congrArg2 ZInt.mul
    (ZInt.add_comm (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul b.num (QRat.denZ a)))
    (ZInt.mul_comm (QRat.denZ b) (QRat.denZ a))

def QRat.add_assoc (a b c : QRat) : QRat.Eqv (QRat.add (QRat.add a b) c) (QRat.add a (QRat.add b c)) :=
  have hd : Eq (ZInt.mul (QRat.denZ a) (ZInt.mul (QRat.denZ b) (QRat.denZ c)))
               (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (QRat.denZ c)) :=
    Eq.symm (ZInt.mul_assoc (QRat.denZ a) (QRat.denZ b) (QRat.denZ c))
  have lhs_eq : Eq (ZInt.mul (ZInt.add (ZInt.mul (ZInt.add (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul b.num (QRat.denZ a))) (QRat.denZ c))
                                       (ZInt.mul c.num (ZInt.mul (QRat.denZ a) (QRat.denZ b))))
                             (ZInt.mul (QRat.denZ a) (ZInt.mul (QRat.denZ b) (QRat.denZ c))))
                   (ZInt.mul (ZInt.add (ZInt.mul a.num (ZInt.mul (QRat.denZ b) (QRat.denZ c)))
                                       (ZInt.add (ZInt.mul (ZInt.mul b.num (QRat.denZ c)) (QRat.denZ a))
                                                 (ZInt.mul (ZInt.mul c.num (QRat.denZ b)) (QRat.denZ a))))
                             (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (QRat.denZ c))) :=
    congrArg2 ZInt.mul
      (Eq.trans
        (congrArg (fun t => ZInt.add t (ZInt.mul c.num (ZInt.mul (QRat.denZ a) (QRat.denZ b))))
          (ZInt.add_mul (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul b.num (QRat.denZ a)) (QRat.denZ c)))
        (Eq.trans (ZInt.add_assoc (ZInt.mul (ZInt.mul a.num (QRat.denZ b)) (QRat.denZ c))
                                  (ZInt.mul (ZInt.mul b.num (QRat.denZ a)) (QRat.denZ c))
                                  (ZInt.mul c.num (ZInt.mul (QRat.denZ a) (QRat.denZ b))))
          (congrArg2 ZInt.add
            (ZInt.mul_assoc a.num (QRat.denZ b) (QRat.denZ c))
            (congrArg2 ZInt.add
              (ZInt.mul_right_comm b.num (QRat.denZ a) (QRat.denZ c))
              (Eq.trans (congrArg (ZInt.mul c.num) (ZInt.mul_comm (QRat.denZ a) (QRat.denZ b)))
                (Eq.symm (ZInt.mul_assoc c.num (QRat.denZ b) (QRat.denZ a))))))))
      hd
  Eq.trans lhs_eq
    (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (QRat.denZ c)))
      (congrArg (ZInt.add (ZInt.mul a.num (ZInt.mul (QRat.denZ b) (QRat.denZ c))))
        (Eq.symm (ZInt.add_mul (ZInt.mul b.num (QRat.denZ c)) (ZInt.mul c.num (QRat.denZ b)) (QRat.denZ a)))))

def QRat.zero_add (a : QRat) : QRat.Eqv (QRat.add QRat.zero a) a :=
  congrArg (fun t => ZInt.mul t (QRat.denZ a)) (ZInt.mul_one a.num)

def QRat.add_zero (a : QRat) : QRat.Eqv (QRat.add a QRat.zero) a :=
  QRat.eqv_trans (QRat.add_comm a QRat.zero) (QRat.zero_add a)

def QRat.mul_comm (a b : QRat) : QRat.Eqv (QRat.mul a b) (QRat.mul b a) :=
  congrArg2 ZInt.mul (ZInt.mul_comm a.num b.num) (ZInt.mul_comm (QRat.denZ b) (QRat.denZ a))

def QRat.mul_assoc (a b c : QRat) : QRat.Eqv (QRat.mul (QRat.mul a b) c) (QRat.mul a (QRat.mul b c)) :=
  congrArg2 ZInt.mul (ZInt.mul_assoc a.num b.num c.num) (Eq.symm (ZInt.mul_assoc (QRat.denZ a) (QRat.denZ b) (QRat.denZ c)))

def QRat.one_mul (a : QRat) : QRat.Eqv (QRat.mul QRat.one a) a :=
  congrArg (fun t => ZInt.mul t (QRat.denZ a)) (ZInt.one_mul a.num)

def QRat.mul_one (a : QRat) : QRat.Eqv (QRat.mul a QRat.one) a :=
  QRat.eqv_trans (QRat.mul_comm a QRat.one) (QRat.one_mul a)

def QRat.zero_mul (a : QRat) : QRat.Eqv (QRat.mul QRat.zero a) QRat.zero := Eq.refl ZInt.zero

def QRat.mul_zero (a : QRat) : QRat.Eqv (QRat.mul a QRat.zero) QRat.zero :=
  QRat.eqv_trans (QRat.mul_comm a QRat.zero) (QRat.zero_mul a)

def QRat.mul_add (a b c : QRat) : QRat.Eqv (QRat.mul a (QRat.add b c)) (QRat.add (QRat.mul a b) (QRat.mul a c)) :=
  have t1 : Eq (ZInt.mul (ZInt.mul a.num (ZInt.mul b.num (QRat.denZ c)))
                         (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
               (ZInt.mul (ZInt.mul (ZInt.mul a.num b.num) (ZInt.mul (QRat.denZ a) (QRat.denZ c)))
                         (ZInt.mul (QRat.denZ a) (ZInt.mul (QRat.denZ b) (QRat.denZ c)))) :=
    Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
               (Eq.symm (ZInt.mul_assoc a.num b.num (QRat.denZ c))))
      (Eq.trans (ZInt.mul_assoc (ZInt.mul a.num b.num) (QRat.denZ c)
                  (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
        (Eq.trans
          (congrArg (ZInt.mul (ZInt.mul a.num b.num))
            (Eq.trans (congrArg (ZInt.mul (QRat.denZ c)) (ZInt.mul_comm (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
              (Eq.trans (ZInt.mul_left_comm (QRat.denZ c) (ZInt.mul (QRat.denZ a) (QRat.denZ c)) (ZInt.mul (QRat.denZ a) (QRat.denZ b)))
                (congrArg (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ c)))
                  (Eq.trans (ZInt.mul_comm (QRat.denZ c) (ZInt.mul (QRat.denZ a) (QRat.denZ b)))
                    (ZInt.mul_assoc (QRat.denZ a) (QRat.denZ b) (QRat.denZ c)))))))
          (Eq.symm (ZInt.mul_assoc (ZInt.mul a.num b.num) (ZInt.mul (QRat.denZ a) (QRat.denZ c))
                     (ZInt.mul (QRat.denZ a) (ZInt.mul (QRat.denZ b) (QRat.denZ c)))))))
  have t2 : Eq (ZInt.mul (ZInt.mul a.num (ZInt.mul c.num (QRat.denZ b)))
                         (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
               (ZInt.mul (ZInt.mul (ZInt.mul a.num c.num) (ZInt.mul (QRat.denZ a) (QRat.denZ b)))
                         (ZInt.mul (QRat.denZ a) (ZInt.mul (QRat.denZ b) (QRat.denZ c)))) :=
    Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
               (Eq.symm (ZInt.mul_assoc a.num c.num (QRat.denZ b))))
      (Eq.trans (ZInt.mul_assoc (ZInt.mul a.num c.num) (QRat.denZ b)
                  (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
        (Eq.trans
          (congrArg (ZInt.mul (ZInt.mul a.num c.num))
            (Eq.trans (ZInt.mul_left_comm (QRat.denZ b) (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c)))
              (congrArg (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)))
                (ZInt.mul_left_comm (QRat.denZ b) (QRat.denZ a) (QRat.denZ c)))))
          (Eq.symm (ZInt.mul_assoc (ZInt.mul a.num c.num) (ZInt.mul (QRat.denZ a) (QRat.denZ b))
                     (ZInt.mul (QRat.denZ a) (ZInt.mul (QRat.denZ b) (QRat.denZ c)))))))
  Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
             (ZInt.mul_add a.num (ZInt.mul b.num (QRat.denZ c)) (ZInt.mul c.num (QRat.denZ b))))
    (Eq.trans (ZInt.add_mul (ZInt.mul a.num (ZInt.mul b.num (QRat.denZ c))) (ZInt.mul a.num (ZInt.mul c.num (QRat.denZ b)))
                (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul (QRat.denZ a) (QRat.denZ c))))
      (Eq.trans (congrArg2 ZInt.add t1 t2)
        (Eq.symm (ZInt.add_mul (ZInt.mul (ZInt.mul a.num b.num) (ZInt.mul (QRat.denZ a) (QRat.denZ c)))
                               (ZInt.mul (ZInt.mul a.num c.num) (ZInt.mul (QRat.denZ a) (QRat.denZ b)))
                               (ZInt.mul (QRat.denZ a) (ZInt.mul (QRat.denZ b) (QRat.denZ c)))))))

def QRat.add_mul (a b c : QRat) : QRat.Eqv (QRat.mul (QRat.add a b) c) (QRat.add (QRat.mul a c) (QRat.mul b c)) :=
  QRat.eqv_trans (QRat.mul_comm (QRat.add a b) c)
    (QRat.eqv_trans (QRat.mul_add c a b) (QRat.add_congr (QRat.mul_comm c a) (QRat.mul_comm c b)))

def QRat.neg_add_distrib (a b : QRat) : QRat.Eqv (QRat.neg (QRat.add a b)) (QRat.add (QRat.neg a) (QRat.neg b)) :=
  congrArg (fun t => ZInt.mul t (ZInt.mul (QRat.denZ a) (QRat.denZ b)))
    (Eq.trans (ZInt.neg_add (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul b.num (QRat.denZ a)))
      (congrArg2 ZInt.add (Eq.symm (ZInt.neg_mul a.num (QRat.denZ b))) (Eq.symm (ZInt.neg_mul b.num (QRat.denZ a)))))

def QRat.ofZInt_add (m n : ZInt) : QRat.Eqv (QRat.ofZInt (ZInt.add m n)) (QRat.add (QRat.ofZInt m) (QRat.ofZInt n)) :=
  Eq.trans (ZInt.mul_one (ZInt.add m n))
    (Eq.trans (congrArg2 ZInt.add (Eq.symm (ZInt.mul_one m)) (Eq.symm (ZInt.mul_one n)))
      (Eq.symm (ZInt.mul_one (ZInt.add (ZInt.mul m ZInt.one) (ZInt.mul n ZInt.one)))))

def QRat.ofZInt_mul (m n : ZInt) : QRat.Eqv (QRat.ofZInt (ZInt.mul m n)) (QRat.mul (QRat.ofZInt m) (QRat.ofZInt n)) :=
  Eq.refl _

def QRat.pow_add (x : QRat) : forall a b : PNat, QRat.Eqv (QRat.pow x (PNat.add a b)) (QRat.mul (QRat.pow x a) (QRat.pow x b))
  | PNat.zero, b =>
    Eq.subst (motive := fun k => QRat.Eqv (QRat.pow x k) (QRat.mul QRat.one (QRat.pow x b)))
      (Eq.symm (nat_zero_add b)) (QRat.eqv_symm (QRat.one_mul (QRat.pow x b)))
  | PNat.succ a, b =>
    Eq.subst (motive := fun k => QRat.Eqv (QRat.pow x k) (QRat.mul (QRat.mul x (QRat.pow x a)) (QRat.pow x b)))
      (Eq.symm (nat_succ_add a b))
      (QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl x) (QRat.pow_add x a b)) (QRat.eqv_symm (QRat.mul_assoc x (QRat.pow x a) (QRat.pow x b))))

def QRat.divPos_zero (d : Pos) : QRat.Eqv (QRat.divPos QRat.zero d) QRat.zero := Eq.refl ZInt.zero

def QRat.divPos_add_same (a b : QRat) (d : Pos) :
    QRat.Eqv (QRat.divPos (QRat.add a b) d) (QRat.add (QRat.divPos a d) (QRat.divPos b d)) :=
  let k := ZInt.pos d
  have t1 : Eq (ZInt.mul (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul (ZInt.mul (QRat.denZ a) k) (ZInt.mul (QRat.denZ b) k)))
               (ZInt.mul (ZInt.mul a.num (ZInt.mul (QRat.denZ b) k)) (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) k)) :=
    Eq.trans (ZInt.mul_assoc a.num (QRat.denZ b) (ZInt.mul (ZInt.mul (QRat.denZ a) k) (ZInt.mul (QRat.denZ b) k)))
      (Eq.trans
        (congrArg (ZInt.mul a.num)
          (Eq.trans (ZInt.mul_left_comm (QRat.denZ b) (ZInt.mul (QRat.denZ a) k) (ZInt.mul (QRat.denZ b) k))
            (Eq.trans (ZInt.mul_comm (ZInt.mul (QRat.denZ a) k) (ZInt.mul (QRat.denZ b) (ZInt.mul (QRat.denZ b) k)))
              (Eq.trans (congrArg (fun t => ZInt.mul t (ZInt.mul (QRat.denZ a) k)) (ZInt.mul_comm (QRat.denZ b) (ZInt.mul (QRat.denZ b) k)))
                (Eq.trans (ZInt.mul_assoc (ZInt.mul (QRat.denZ b) k) (QRat.denZ b) (ZInt.mul (QRat.denZ a) k))
                  (congrArg (ZInt.mul (ZInt.mul (QRat.denZ b) k))
                    (Eq.trans (ZInt.mul_left_comm (QRat.denZ b) (QRat.denZ a) k)
                      (Eq.symm (ZInt.mul_assoc (QRat.denZ a) (QRat.denZ b) k)))))))))
        (Eq.symm (ZInt.mul_assoc a.num (ZInt.mul (QRat.denZ b) k) (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) k))))
  have t2 : Eq (ZInt.mul (ZInt.mul b.num (QRat.denZ a)) (ZInt.mul (ZInt.mul (QRat.denZ a) k) (ZInt.mul (QRat.denZ b) k)))
               (ZInt.mul (ZInt.mul b.num (ZInt.mul (QRat.denZ a) k)) (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) k)) :=
    Eq.trans (ZInt.mul_assoc b.num (QRat.denZ a) (ZInt.mul (ZInt.mul (QRat.denZ a) k) (ZInt.mul (QRat.denZ b) k)))
      (Eq.trans
        (congrArg (ZInt.mul b.num)
          (Eq.trans (ZInt.mul_left_comm (QRat.denZ a) (ZInt.mul (QRat.denZ a) k) (ZInt.mul (QRat.denZ b) k))
            (congrArg (ZInt.mul (ZInt.mul (QRat.denZ a) k))
              (Eq.symm (ZInt.mul_assoc (QRat.denZ a) (QRat.denZ b) k)))))
        (Eq.symm (ZInt.mul_assoc b.num (ZInt.mul (QRat.denZ a) k) (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) k))))
  Eq.trans (ZInt.add_mul (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul b.num (QRat.denZ a))
             (ZInt.mul (ZInt.mul (QRat.denZ a) k) (ZInt.mul (QRat.denZ b) k)))
    (Eq.trans (congrArg2 ZInt.add t1 t2)
      (Eq.symm (ZInt.add_mul (ZInt.mul a.num (ZInt.mul (QRat.denZ b) k)) (ZInt.mul b.num (ZInt.mul (QRat.denZ a) k))
                 (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) k))))

def QRat.divPos_add_gen (a b : QRat) (dp dq : Pos) :
    QRat.Eqv (QRat.divPos (QRat.add (QRat.mul (QRat.ofZInt (ZInt.pos dq)) a) (QRat.mul (QRat.ofZInt (ZInt.pos dp)) b)) (Pos.mul dp dq))
        (QRat.add (QRat.divPos a dp) (QRat.divPos b dq)) :=
  let p := ZInt.pos dp
  let q := ZInt.pos dq
  have t1 : Eq (ZInt.mul (ZInt.mul (ZInt.mul q a.num) (QRat.denZ b)) (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
               (ZInt.mul (ZInt.mul a.num (ZInt.mul (QRat.denZ b) q)) (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul p q))) :=
    Eq.trans
      (congrArg (fun t => ZInt.mul (ZInt.mul t (QRat.denZ b)) (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
        (ZInt.mul_comm q a.num))
      (Eq.trans
        (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
          (ZInt.mul_assoc a.num q (QRat.denZ b)))
        (Eq.trans (ZInt.mul_assoc a.num (ZInt.mul q (QRat.denZ b)) (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
          (Eq.trans
            (congrArg (ZInt.mul a.num)
              (congrArg2 ZInt.mul (ZInt.mul_comm q (QRat.denZ b)) (ZInt.mul_mul_mul_comm (QRat.denZ a) p (QRat.denZ b) q)))
            (Eq.symm (ZInt.mul_assoc a.num (ZInt.mul (QRat.denZ b) q) (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul p q)))))))
  have t2 : Eq (ZInt.mul (ZInt.mul (ZInt.mul p b.num) (QRat.denZ a)) (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
               (ZInt.mul (ZInt.mul b.num (ZInt.mul (QRat.denZ a) p)) (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul p q))) :=
    Eq.trans
      (congrArg (fun t => ZInt.mul (ZInt.mul t (QRat.denZ a)) (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
        (ZInt.mul_comm p b.num))
      (Eq.trans
        (congrArg (fun t => ZInt.mul t (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
          (ZInt.mul_assoc b.num p (QRat.denZ a)))
        (Eq.trans (ZInt.mul_assoc b.num (ZInt.mul p (QRat.denZ a)) (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
          (Eq.trans
            (congrArg (ZInt.mul b.num)
              (congrArg2 ZInt.mul (ZInt.mul_comm p (QRat.denZ a)) (ZInt.mul_mul_mul_comm (QRat.denZ a) p (QRat.denZ b) q)))
            (Eq.symm (ZInt.mul_assoc b.num (ZInt.mul (QRat.denZ a) p) (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul p q)))))))
  Eq.trans (ZInt.add_mul (ZInt.mul (ZInt.mul q a.num) (QRat.denZ b)) (ZInt.mul (ZInt.mul p b.num) (QRat.denZ a))
             (ZInt.mul (ZInt.mul (QRat.denZ a) p) (ZInt.mul (QRat.denZ b) q)))
    (Eq.trans (congrArg2 ZInt.add t1 t2)
      (Eq.symm (ZInt.add_mul (ZInt.mul a.num (ZInt.mul (QRat.denZ b) q)) (ZInt.mul b.num (ZInt.mul (QRat.denZ a) p))
                 (ZInt.mul (ZInt.mul (QRat.denZ a) (QRat.denZ b)) (ZInt.mul p q)))))

def QRat.divPos_mul (a b : QRat) (dp dq : Pos) :
    QRat.Eqv (QRat.divPos (QRat.mul a b) (Pos.mul dp dq)) (QRat.mul (QRat.divPos a dp) (QRat.divPos b dq)) :=
  congrArg (ZInt.mul (ZInt.mul a.num b.num))
    (ZInt.mul_mul_mul_comm (QRat.denZ a) (ZInt.pos dp) (QRat.denZ b) (ZInt.pos dq))

def QRat.divPos_divPos (a : QRat) (dp dq : Pos) :
    QRat.Eqv (QRat.divPos a (Pos.mul dp dq)) (QRat.divPos (QRat.divPos a dp) dq) :=
  congrArg (ZInt.mul a.num) (ZInt.mul_assoc (QRat.denZ a) (ZInt.pos dp) (ZInt.pos dq))

def QRat.eqv_of_sub_eqv_zero {a b : QRat} (h : QRat.Eqv (QRat.sub a b) QRat.zero) : QRat.Eqv a b :=
  have hz : Eq (ZInt.add (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul (ZInt.negOp b.num) (QRat.denZ a))) ZInt.zero :=
    QRat.num_zero_of_eqv_zero h
  ZInt.eq_of_sub_eq_zero
    (Eq.trans (congrArg (ZInt.add (ZInt.mul a.num (QRat.denZ b))) (Eq.symm (ZInt.neg_mul b.num (QRat.denZ a)))) hz)

def QRat.sub_eqv_zero_of_eqv {a b : QRat} (h : QRat.Eqv a b) : QRat.Eqv (QRat.sub a b) QRat.zero :=
  QRat.eqv_zero_of_num_zero
    (Eq.trans (congrArg (ZInt.add (ZInt.mul a.num (QRat.denZ b))) (ZInt.neg_mul b.num (QRat.denZ a)))
      (ZInt.sub_eq_zero_of_eq h))

def QRat.num_nonneg_of_nonneg {a : QRat} (h : QRat.Le QRat.zero a) : ZInt.NonNeg a.num :=
  Eq.subst (motive := ZInt.NonNeg) (Eq.trans (ZInt.add_zero (ZInt.mul a.num ZInt.one)) (ZInt.mul_one a.num)) h

def QRat.nonneg_of_num_nonneg {a : QRat} (h : ZInt.NonNeg a.num) : QRat.Le QRat.zero a :=
  Eq.subst (motive := ZInt.NonNeg) (Eq.symm (Eq.trans (ZInt.add_zero (ZInt.mul a.num ZInt.one)) (ZInt.mul_one a.num))) h

def QRat.le_of_sub_nonneg {a b : QRat} (h : QRat.Le QRat.zero (QRat.sub a b)) : QRat.Le b a :=
  have h1 : ZInt.NonNeg (ZInt.add (ZInt.mul a.num (QRat.denZ b)) (ZInt.mul (ZInt.negOp b.num) (QRat.denZ a))) :=
    QRat.num_nonneg_of_nonneg h
  Eq.subst (motive := ZInt.NonNeg)
    (congrArg (ZInt.add (ZInt.mul a.num (QRat.denZ b))) (ZInt.neg_mul b.num (QRat.denZ a))) h1

def QRat.sub_nonneg_of_le {a b : QRat} (h : QRat.Le b a) : QRat.Le QRat.zero (QRat.sub a b) :=
  QRat.nonneg_of_num_nonneg
    (Eq.subst (motive := ZInt.NonNeg)
      (congrArg (ZInt.add (ZInt.mul a.num (QRat.denZ b))) (Eq.symm (ZInt.neg_mul b.num (QRat.denZ a)))) h)

def QRat.add_nonneg {a b : QRat} (ha : QRat.Le QRat.zero a) (hb : QRat.Le QRat.zero b) : QRat.Le QRat.zero (QRat.add a b) :=
  QRat.nonneg_of_num_nonneg
    (ZInt.add_nonneg (ZInt.mul_nonneg (QRat.num_nonneg_of_nonneg ha) (QRat.den_nonneg b))
                     (ZInt.mul_nonneg (QRat.num_nonneg_of_nonneg hb) (QRat.den_nonneg a)))

def QRat.mul_nonneg {a b : QRat} (ha : QRat.Le QRat.zero a) (hb : QRat.Le QRat.zero b) : QRat.Le QRat.zero (QRat.mul a b) :=
  QRat.nonneg_of_num_nonneg (ZInt.mul_nonneg (QRat.num_nonneg_of_nonneg ha) (QRat.num_nonneg_of_nonneg hb))

def QRat.sq_nonneg (a : QRat) : QRat.Le QRat.zero (QRat.mul a a) :=
  QRat.nonneg_of_num_nonneg (ZInt.sq_nonneg a.num)

def QRat.rat_nonneg {n : ZInt} (d : Pos) (hn : ZInt.NonNeg n) : QRat.Le QRat.zero (QRat.rat n d) :=
  QRat.nonneg_of_num_nonneg hn

def QRat.artin_cancel {d g : QRat} (hd : ZInt.IsPos d.num) (hdg : QRat.Le QRat.zero (QRat.mul d g)) : QRat.Le QRat.zero g :=
  QRat.nonneg_of_num_nonneg (ZInt.nonneg_of_mul_nonneg_right (QRat.num_nonneg_of_nonneg hdg) hd)

def QRat.add_nonneg_eq_zero {a b : QRat} (ha : QRat.Le QRat.zero a) (hb : QRat.Le QRat.zero b)
    (hab : QRat.Eqv (QRat.add a b) QRat.zero) : And (QRat.Eqv a QRat.zero) (QRat.Eqv b QRat.zero) :=
  have hz := QRat.num_zero_of_eqv_zero hab
  have hpair := ZInt.eq_zero_of_nonneg_add_eq_zero
    (ZInt.mul_nonneg (QRat.num_nonneg_of_nonneg ha) (QRat.den_nonneg b))
    (ZInt.mul_nonneg (QRat.num_nonneg_of_nonneg hb) (QRat.den_nonneg a)) hz
  And.intro
    (QRat.eqv_zero_of_num_zero
      (match ZInt.mul_eq_zero hpair.left with
       | Or.inl h => h
       | Or.inr h => False.elim (QRat.den_ne_zero b h)))
    (QRat.eqv_zero_of_num_zero
      (match ZInt.mul_eq_zero hpair.right with
       | Or.inl h => h
       | Or.inr h => False.elim (QRat.den_ne_zero a h)))

def QRat.pos_mul_sq_eq_zero {w s : QRat} (hw : ZInt.IsPos w.num)
    (h : QRat.Eqv (QRat.mul w (QRat.mul s s)) QRat.zero) : QRat.Eqv s QRat.zero :=
  QRat.eqv_zero_of_num_zero
    (match ZInt.mul_eq_zero (QRat.num_zero_of_eqv_zero h) with
     | Or.inl hw0 => False.elim (ZInt.ne_zero_of_isPos hw hw0)
     | Or.inr hs2 => ZInt.sq_eq_zero_of_mul hs2)

structure Staged (stage : PNat) (P : Prop) : Prop where
  proof : P

def Staged.prop {s : PNat} {P : Prop} (_ : Staged s P) : Prop := P

class _root_.Add.{u} (A : Type u) where
  add : A → A → A

class _root_.HAdd.{u, v, w} (A : Type u) (B : Type v) (C : Type w) where
  hAdd : A → B → C

instance _root_.instHAdd.{u} {A : Type u} [inst : Add A] : HAdd A A A where
  hAdd := inst.add

protected def _root_.Nat.add (n m : Nat) : Nat :=
  Nat.rec n (fun _ k => Nat.succ k) m

instance _root_.instAddNat : Add Nat where
  add := Nat.add

instance (n : Nat) : OfNat PNat n where
  ofNat := Nat.rec PNat.zero (fun _ k => PNat.succ k) n

inductive N1.PropLift.{mu} (P : Prop) : Type mu where
  | mk (proof : P) : N1.PropLift P

inductive N1.Empty : Type 0 where

inductive N1.Unit : Type 0 where
  | tt : N1.Unit

inductive N1.Bool : Type 0 where
  | btrue : N1.Bool
  | bfalse : N1.Bool

inductive N1.Sum.{mu, mv} (A : Type mu) (B : Type mv) : Type (max mu mv) where
  | inl (a : A) : N1.Sum A B
  | inr (b : B) : N1.Sum A B

inductive N1.Sig.{mu, mv} (A : Type mu) (B : A -> Type mv) : Type (max mu mv) where
  | mk (fst : A) (snd : B fst) : N1.Sig A B

def N1.Pair.{u, v} (A : Type u) (B : Type v) := N1.Sig A (fun _ => B)

inductive N1.Eq.{mu} (A : Type mu) (a : A) : A -> Type mu where
  | refl : N1.Eq A a a

inductive N1.ULift.{mu, mv} (A : Type mu) : Type (max mu mv) where
  | up (down : A) : N1.ULift A

inductive N1.NatLe : Nat -> Nat -> Type 0 where
  | refl (n : Nat) : N1.NatLe n n
  | step (n m : Nat) (h : N1.NatLe n m) : N1.NatLe n (Nat.succ m)

def N1.NatLt (s t : Nat) : Type 0 := N1.NatLe (Nat.succ s) t

inductive N1.Staged.{mu} (stage : Nat) (P : Type mu) : Type mu where
  | mk (proof : P) : N1.Staged stage P

def N1.Staged.proof.{mu} {stage : Nat} {P : Type mu} (s : N1.Staged stage P) : P :=
  N1.Staged.rec (motive := fun _ => P) (fun p => p) s

def N1.Staged.reflect.{mu} {s t : Nat} {P : Type mu} (_hlt : N1.NatLt s t) (h : N1.Staged s P) : N1.Staged t P :=
  N1.Staged.rec (motive := fun _ => N1.Staged t P) (fun p => N1.Staged.mk p) h

inductive N1.PropWitness.{mu, mv} {P : Sort mu} (w : P) : Type mv where
  | witness : N1.PropWitness w

def N1.atStage.{u} (s : Nat) {P : Type u} (p : P) : N1.Staged s P := N1.Staged.mk p

/-! ### Projections and structural induction -/

def N1.fst.{mu, mv} {A : Type mu} {B : A -> Type mv} (p : N1.Sig A B) : A :=
  N1.Sig.rec (motive := fun _ => A) (fun a _ => a) p

def N1.snd.{mu, mv} {A : Type mu} {B : A -> Type mv} (p : N1.Sig A B) : B (N1.fst p) :=
  N1.Sig.rec (motive := fun q => B (N1.fst q)) (fun _ b => b) p

def N1.empty_elim.{mu} (C : Type mu) (e : N1.Empty) : C :=
  N1.Empty.rec (motive := fun _ => C) e

def N1.unit_ind.{mu} (motive : N1.Unit -> Type mu) (s : N1.Unit) (bc : motive N1.Unit.tt) : motive s :=
  N1.Unit.rec (motive := motive) bc s

def N1.bool_ind.{mu} (motive : N1.Bool -> Type mu) (s : N1.Bool) (tc : motive N1.Bool.btrue) (fc : motive N1.Bool.bfalse) : motive s :=
  N1.Bool.rec (motive := motive) tc fc s

def N1.nat_ind.{mu} (motive : Nat -> Type mu) (s : Nat) (zc : motive Nat.zero) (sc : (k : Nat) -> motive k -> motive (Nat.succ k)) : motive s :=
  Nat.rec (motive := motive) zc sc s

def N1.sum_ind.{mu, mv, mw} {A : Type mu} {B : Type mv} (motive : N1.Sum A B -> Type mw) (s : N1.Sum A B)
    (lf : (a : A) -> motive (N1.Sum.inl a)) (rf : (b : B) -> motive (N1.Sum.inr b)) : motive s :=
  N1.Sum.rec (motive := motive) lf rf s

def N1.eq_ind.{mu, mv} (A : Type mu) (x : A) (motive : (y : A) -> N1.Eq A x y -> Type mv)
    (base : motive x (@N1.Eq.refl A x)) (y : A) (pf : N1.Eq A x y) : motive y pf :=
  N1.Eq.rec (motive := motive) base pf

/-! ## 4. Sparse Multivariate Binary-Integer Polynomials (`IntPoly`) & `QPoly` -/

def PowerProduct := List (Prod PNat PNat)

def monoLexCmp : PowerProduct -> PowerProduct -> Ordering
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

def monoLexCmp_eq : forall (m1 m2 : PowerProduct), Eq (monoLexCmp m1 m2) Ordering.eq -> Eq m1 m2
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

def monoBeq : PowerProduct -> PowerProduct -> Bool
  | List.nil, List.nil => Bool.true
  | List.cons (Prod.mk v1 e1) r1, List.cons (Prod.mk v2 e2) r2 =>
    boolAnd (boolAnd (PNat.beq v1 v2) (PNat.beq e1 e2)) (monoBeq r1 r2)
  | _, _ => Bool.false

def monoBeq_eq : forall (m1 m2 : PowerProduct), Eq (monoBeq m1 m2) Bool.true -> Eq m1 m2
  | List.nil, List.nil, _ => Eq.refl List.nil
  | List.nil, List.cons _ _, h => False.elim (bool_false_ne_true h)
  | List.cons _ _, List.nil, h => False.elim (bool_false_ne_true h)
  | List.cons (Prod.mk v1 e1) r1, List.cons (Prod.mk v2 e2) r2, h =>
    have hve := bool_and_left h
    congrArg2 List.cons
      (congrArg2 Prod.mk (nat_beq_eq v1 v2 (bool_and_left hve)) (nat_beq_eq e1 e2 (bool_and_right hve)))
      (monoBeq_eq r1 r2 (bool_and_right h))

def evalMono (vars : PNat -> QRat) : PowerProduct -> QRat
  | List.nil => QRat.one
  | List.cons (Prod.mk v e) rest => QRat.mul (QRat.pow (vars v) e) (evalMono vars rest)

def monoMulStep (v1 e1 : PNat) (r1 : PowerProduct) (recR1 : PowerProduct -> PowerProduct) : PowerProduct -> PowerProduct
  | List.nil => List.cons (Prod.mk v1 e1) r1
  | List.cons (Prod.mk v2 e2) r2 =>
    match PNat.cmp v1 v2 with
    | Ordering.lt => List.cons (Prod.mk v1 e1) (recR1 (List.cons (Prod.mk v2 e2) r2))
    | Ordering.gt => List.cons (Prod.mk v2 e2) (monoMulStep v1 e1 r1 recR1 r2)
    | Ordering.eq => List.cons (Prod.mk v1 (PNat.add e1 e2)) (recR1 r2)

def monoMul : PowerProduct -> PowerProduct -> PowerProduct
  | List.nil, m2 => m2
  | List.cons (Prod.mk v1 e1) r1, m2 => monoMulStep v1 e1 r1 (monoMul r1) m2

def monoMul_sound (vars : PNat -> QRat) :
    forall (m1 m2 : PowerProduct), QRat.Eqv (evalMono vars (monoMul m1 m2)) (QRat.mul (evalMono vars m1) (evalMono vars m2))
  | List.nil, m2 => QRat.eqv_symm (QRat.one_mul (evalMono vars m2))
  | List.cons (Prod.mk v1 e1) r1, m2 =>
    have inner : forall (m2 : PowerProduct),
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

def IntPoly := List (Prod PowerProduct ZInt)

def intPolyBeq : IntPoly -> IntPoly -> Bool
  | List.nil, List.nil => Bool.true
  | List.cons (Prod.mk m1 c1) r1, List.cons (Prod.mk m2 c2) r2 =>
    boolAnd (boolAnd (monoBeq m1 m2) (ZInt.beq c1 c2)) (intPolyBeq r1 r2)
  | _, _ => Bool.false

def intPolyBeq_eq : forall (pn1 pn2 : IntPoly), Eq (intPolyBeq pn1 pn2) Bool.true -> Eq pn1 pn2
  | List.nil, List.nil, _ => Eq.refl List.nil
  | List.nil, List.cons _ _, h => False.elim (bool_false_ne_true h)
  | List.cons _ _, List.nil, h => False.elim (bool_false_ne_true h)
  | List.cons (Prod.mk m1 c1) r1, List.cons (Prod.mk m2 c2) r2, h =>
    have hmc := bool_and_left h
    congrArg2 List.cons
      (congrArg2 Prod.mk (monoBeq_eq m1 m2 (bool_and_left hmc)) (ZInt.beq_eq c1 c2 (bool_and_right hmc)))
      (intPolyBeq_eq r1 r2 (bool_and_right h))

def evalTerm (vars : PNat -> QRat) (mc : Prod PowerProduct ZInt) : QRat :=
  QRat.mul (QRat.ofZInt mc.snd) (evalMono vars mc.fst)

def evalIntPoly (vars : PNat -> QRat) : IntPoly -> QRat
  | List.nil => QRat.zero
  | List.cons t rest => QRat.add (evalTerm vars t) (evalIntPoly vars rest)

def ipAddStep (m1 : PowerProduct) (c1 : ZInt) (r1 : IntPoly) (recR1 : IntPoly -> IntPoly) : IntPoly -> IntPoly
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

def ipAdd_sound (vars : PNat -> QRat) :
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
                    | ZInt.pos _p, hs =>
                      have hcomb' := Eq.subst
                        (motive := fun z => QRat.Eqv (QRat.mul (QRat.ofZInt z) (evalMono vars m1))
                                                     (QRat.add (evalTerm vars (Prod.mk m1 c1)) (evalTerm vars (Prod.mk m1 c2))))
                        hs hcomb
                      QRat.eqv_trans (QRat.add_congr hcomb' ih1) hrearr
                    | ZInt.neg _p, hs =>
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

def ipNeg_sound (vars : PNat -> QRat) :
    forall (p : IntPoly), QRat.Eqv (evalIntPoly vars (ipNeg p)) (QRat.neg (evalIntPoly vars p))
  | List.nil => QRat.eqv_refl QRat.zero
  | List.cons (Prod.mk m c) rest =>
    have ht : QRat.Eqv (evalTerm vars (Prod.mk m (ZInt.negOp c))) (QRat.neg (evalTerm vars (Prod.mk m c))) :=
      congrArg (fun t => ZInt.mul t (QRat.denZ (evalMono vars m))) (ZInt.neg_mul c (evalMono vars m).num)
    QRat.eqv_trans (QRat.add_congr ht (ipNeg_sound vars rest)) (QRat.eqv_symm (QRat.neg_add_distrib _ _))

def ipScaleAux (k : ZInt) : IntPoly -> IntPoly
  | List.nil => List.nil
  | List.cons (Prod.mk m c) rest => List.cons (Prod.mk m (ZInt.mul k c)) (ipScaleAux k rest)

def ipScaleAux_sound (vars : PNat -> QRat) (k : ZInt) :
    forall (p : IntPoly), QRat.Eqv (evalIntPoly vars (ipScaleAux k p)) (QRat.mul (QRat.ofZInt k) (evalIntPoly vars p))
  | List.nil => QRat.eqv_symm (QRat.mul_zero _)
  | List.cons (Prod.mk m c) rest =>
    have ht : QRat.Eqv (evalTerm vars (Prod.mk m (ZInt.mul k c))) (QRat.mul (QRat.ofZInt k) (evalTerm vars (Prod.mk m c))) :=
      QRat.eqv_trans (QRat.mul_congr (QRat.ofZInt_mul k c) (QRat.eqv_refl _)) (QRat.mul_assoc _ _ _)
    QRat.eqv_trans (QRat.add_congr ht (ipScaleAux_sound vars k rest)) (QRat.eqv_symm (QRat.mul_add _ _ _))

def ipScale : ZInt -> IntPoly -> IntPoly
  | ZInt.zero, _ => List.nil
  | k, p => ipScaleAux k p

def ipScale_sound (vars : PNat -> QRat) :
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

def ipMergePairs_sound (vars : PNat -> QRat) :
    forall (ps : List IntPoly), QRat.Eqv (evalPolyList vars (ipMergePairs ps)) (evalPolyList vars ps)
  | List.nil => QRat.eqv_refl QRat.zero
  | List.cons _ List.nil => QRat.eqv_refl _
  | List.cons pn1 (List.cons pn2 rest) =>
    QRat.eqv_trans (QRat.add_congr (ipAdd_sound vars pn1 pn2) (ipMergePairs_sound vars rest))
      (QRat.add_assoc _ _ _)

def ipSumList : List IntPoly -> IntPoly
  | List.nil => List.nil
  | List.cons p rest => ipAdd p (ipSumList rest)

def ipSumList_sound (vars : PNat -> QRat) :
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

def ipMergeAll_sound (vars : PNat -> QRat) :
    forall (fuel : PNat) (ps : List IntPoly), QRat.Eqv (evalIntPoly vars (ipMergeAll fuel ps)) (evalPolyList vars ps)
  | PNat.zero, ps => ipSumList_sound vars ps
  | PNat.succ _, List.nil => QRat.eqv_refl QRat.zero
  | PNat.succ _, List.cons _ List.nil => QRat.eqv_symm (QRat.add_zero _)
  | PNat.succ fuel, List.cons pn1 (List.cons pn2 rest) =>
    QRat.eqv_trans (ipMergeAll_sound vars fuel (List.cons (ipAdd pn1 pn2) (ipMergePairs rest)))
      (ipMergePairs_sound vars (List.cons pn1 (List.cons pn2 rest)))

def ipMulTermAux (m : PowerProduct) (c : ZInt) : IntPoly -> IntPoly
  | List.nil => List.nil
  | List.cons (Prod.mk m2 c2) rest => List.cons (Prod.mk (monoMul m m2) (ZInt.mul c c2)) (ipMulTermAux m c rest)

def ipMulTermAux_sound (vars : PNat -> QRat) (m : PowerProduct) (c : ZInt) :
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

def ipMulTerm (m : PowerProduct) : ZInt -> IntPoly -> IntPoly
  | ZInt.zero, _ => List.nil
  | c, b => ipMulTermAux m c b

def ipMulTerm_sound (vars : PNat -> QRat) (m : PowerProduct) :
    forall (c : ZInt) (b : IntPoly), QRat.Eqv (evalIntPoly vars (ipMulTerm m c b)) (QRat.mul (evalTerm vars (Prod.mk m c)) (evalIntPoly vars b))
  | ZInt.zero, _b =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.mul_congr (QRat.zero_mul _) (QRat.eqv_refl _)) (QRat.zero_mul _))
  | ZInt.pos cp, b => ipMulTermAux_sound vars m (ZInt.pos cp) b
  | ZInt.neg cp, b => ipMulTermAux_sound vars m (ZInt.neg cp) b

def ipMulRows : IntPoly -> IntPoly -> List IntPoly
  | List.nil, _ => List.nil
  | List.cons (Prod.mk m c) rest, b => List.cons (ipMulTerm m c b) (ipMulRows rest b)

def ipMulRows_sound (vars : PNat -> QRat) :
    forall (a b : IntPoly), QRat.Eqv (evalPolyList vars (ipMulRows a b)) (QRat.mul (evalIntPoly vars a) (evalIntPoly vars b))
  | List.nil, _ => QRat.eqv_symm (QRat.zero_mul _)
  | List.cons (Prod.mk m c) rest, b =>
    QRat.eqv_trans (QRat.add_congr (ipMulTerm_sound vars m c b) (ipMulRows_sound vars rest b))
      (QRat.eqv_symm (QRat.add_mul _ _ _))

def ipMul (a b : IntPoly) : IntPoly :=
  let rows := ipMulRows a b
  ipMergeAll (List.length rows) rows

def ipMul_sound (vars : PNat -> QRat) (a b : IntPoly) :
    QRat.Eqv (evalIntPoly vars (ipMul a b)) (QRat.mul (evalIntPoly vars a) (evalIntPoly vars b)) :=
  QRat.eqv_trans (ipMergeAll_sound vars (List.length (ipMulRows a b)) (ipMulRows a b)) (ipMulRows_sound vars a b)

/-! ## 5. Shared-Denominator Rational Polynomials (`QPoly`) -/

structure QPoly where
  den : Pos
  terms : IntPoly

def QPoly.eval (vars : PNat -> QRat) (p : QPoly) : QRat :=
  QRat.divPos (evalIntPoly vars p.terms) p.den

def QPoly.zero : QPoly := QPoly.mk Pos.xH List.nil

def QPoly.empty_eval_zero (vars : PNat -> QRat) (d : Pos) : QRat.Eqv (QPoly.eval vars (QPoly.mk d List.nil)) QRat.zero :=
  QRat.divPos_zero d

def QPoly.constRat : ZInt -> Pos -> QPoly
  | ZInt.zero, _ => QPoly.zero
  | n, d => QPoly.mk d (List.cons (Prod.mk List.nil n) List.nil)

def QPoly.constRat_sound (vars : PNat -> QRat) :
    forall (n : ZInt) (d : Pos), QRat.Eqv (QPoly.eval vars (QPoly.constRat n d)) (QRat.rat n d)
  | ZInt.zero, _ => Eq.refl ZInt.zero
  | ZInt.pos np, d =>
    have h1 : QRat.Eqv (QRat.add (QRat.mul (QRat.ofZInt (ZInt.pos np)) QRat.one) QRat.zero) (QRat.ofZInt (ZInt.pos np)) :=
      QRat.eqv_trans (QRat.add_zero _) (QRat.mul_one _)
    QRat.eqv_trans (QRat.divPos_congr d h1) (Eq.refl _)
  | ZInt.neg np, d =>
    have h1 : QRat.Eqv (QRat.add (QRat.mul (QRat.ofZInt (ZInt.neg np)) QRat.one) QRat.zero) (QRat.ofZInt (ZInt.neg np)) :=
      QRat.eqv_trans (QRat.add_zero _) (QRat.mul_one _)
    QRat.eqv_trans (QRat.divPos_congr d h1) (Eq.refl _)

def QPoly.var (v : PNat) : QPoly :=
  QPoly.mk Pos.xH (List.cons (Prod.mk (List.cons (Prod.mk v (PNat.succ PNat.zero)) List.nil) ZInt.one) List.nil)

def QPoly.var_sound (vars : PNat -> QRat) (v : PNat) : QRat.Eqv (QPoly.eval vars (QPoly.var v)) (vars v) :=
  have h1 : QRat.Eqv (QRat.add (QRat.mul QRat.one (QRat.mul (QRat.mul (vars v) QRat.one) QRat.one)) QRat.zero) (vars v) :=
    QRat.eqv_trans (QRat.add_zero _)
      (QRat.eqv_trans (QRat.one_mul _)
        (QRat.eqv_trans (QRat.mul_one _) (QRat.mul_one _)))
  QRat.eqv_trans (QRat.divPos_congr Pos.xH h1)
    (congrArg (ZInt.mul (vars v).num) (Eq.symm (ZInt.mul_one (QRat.denZ (vars v)))))

def QPoly.neg (p : QPoly) : QPoly :=
  match p.terms with
  | List.nil => QPoly.zero
  | _ => QPoly.mk p.den (ipNeg p.terms)

def QPoly.neg_sound (vars : PNat -> QRat) :
    forall (p : QPoly), QRat.Eqv (QPoly.eval vars (QPoly.neg p)) (QRat.neg (QPoly.eval vars p))
  | QPoly.mk dp List.nil => QRat.eqv_symm (QRat.neg_congr (QPoly.empty_eval_zero vars dp))
  | QPoly.mk dp (List.cons t ts) => QRat.divPos_congr dp (ipNeg_sound vars (List.cons t ts))

def QPoly.mkClean (d : Pos) : IntPoly -> QPoly
  | List.nil => QPoly.zero
  | ts => QPoly.mk d ts

def QPoly.mkClean_sound (vars : PNat -> QRat) (d : Pos) :
    forall (ts : IntPoly), QRat.Eqv (QPoly.eval vars (QPoly.mkClean d ts)) (QPoly.eval vars (QPoly.mk d ts))
  | List.nil => QRat.eqv_symm (QPoly.empty_eval_zero vars d)
  | List.cons _ _ => QRat.eqv_refl _

def QPoly.add (p q : QPoly) : QPoly :=
  match p.terms with
  | List.nil => q
  | _ =>
    match q.terms with
    | List.nil => p
    | _ =>
      match Pos.beq p.den q.den with
      | Bool.true => QPoly.mkClean p.den (ipAdd p.terms q.terms)
      | Bool.false =>
        QPoly.mkClean (Pos.mul p.den q.den)
          (ipAdd (ipScale (ZInt.pos q.den) p.terms) (ipScale (ZInt.pos p.den) q.terms))

def QPoly.add_sound (vars : PNat -> QRat) :
    forall (p q : QPoly), QRat.Eqv (QPoly.eval vars (QPoly.add p q)) (QRat.add (QPoly.eval vars p) (QPoly.eval vars q))
  | QPoly.mk dp List.nil, _q =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.add_congr (QPoly.empty_eval_zero vars dp) (QRat.eqv_refl _)) (QRat.zero_add _))
  | QPoly.mk _dp (List.cons _pt _pts), QPoly.mk dq List.nil =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) (QPoly.empty_eval_zero vars dq)) (QRat.add_zero _))
  | QPoly.mk dp (List.cons pt pts), QPoly.mk dq (List.cons qt qts) =>
    let pts' := List.cons pt pts
    let qts' := List.cons qt qts
    have go : forall (b : Bool), Eq (Pos.beq dp dq) b ->
        QRat.Eqv
          (QPoly.eval vars
            (match b with
             | Bool.true => QPoly.mkClean dp (ipAdd pts' qts')
             | Bool.false => QPoly.mkClean (Pos.mul dp dq) (ipAdd (ipScale (ZInt.pos dq) pts') (ipScale (ZInt.pos dp) qts'))))
          (QRat.add (QPoly.eval vars (QPoly.mk dp pts')) (QPoly.eval vars (QPoly.mk dq qts'))) :=
      fun b hb =>
        match b, hb with
        | Bool.true, hb =>
          have hd : Eq dp dq := Pos.beq_eq dp dq hb
          Eq.subst (motive := fun dx =>
              QRat.Eqv (QPoly.eval vars (QPoly.mkClean dp (ipAdd pts' qts')))
                       (QRat.add (QPoly.eval vars (QPoly.mk dp pts')) (QPoly.eval vars (QPoly.mk dx qts'))))
            hd
            (QRat.eqv_trans (QPoly.mkClean_sound vars dp (ipAdd pts' qts'))
              (QRat.eqv_trans (QRat.divPos_congr dp (ipAdd_sound vars pts' qts'))
                (QRat.divPos_add_same (evalIntPoly vars pts') (evalIntPoly vars qts') dp)))
        | Bool.false, _ =>
          have s1 := ipAdd_sound vars (ipScale (ZInt.pos dq) pts') (ipScale (ZInt.pos dp) qts')
          have s2 := QRat.add_congr (ipScale_sound vars (ZInt.pos dq) pts') (ipScale_sound vars (ZInt.pos dp) qts')
          QRat.eqv_trans (QPoly.mkClean_sound vars (Pos.mul dp dq) _)
            (QRat.eqv_trans (QRat.divPos_congr (Pos.mul dp dq) (QRat.eqv_trans s1 s2))
              (QRat.divPos_add_gen (evalIntPoly vars pts') (evalIntPoly vars qts') dp dq))
    go (Pos.beq dp dq) (Eq.refl _)

def QPoly.sub (p q : QPoly) : QPoly := QPoly.add p (QPoly.neg q)

def QPoly.sub_sound (vars : PNat -> QRat) (p q : QPoly) :
    QRat.Eqv (QPoly.eval vars (QPoly.sub p q)) (QRat.sub (QPoly.eval vars p) (QPoly.eval vars q)) :=
  QRat.eqv_trans (QPoly.add_sound vars p (QPoly.neg q)) (QRat.add_congr (QRat.eqv_refl _) (QPoly.neg_sound vars q))

def QPoly.mul (p q : QPoly) : QPoly :=
  match p.terms with
  | List.nil => QPoly.zero
  | _ =>
    match q.terms with
    | List.nil => QPoly.zero
    | _ => QPoly.mk (Pos.mul p.den q.den) (ipMul p.terms q.terms)

def QPoly.mul_sound (vars : PNat -> QRat) :
    forall (p q : QPoly), QRat.Eqv (QPoly.eval vars (QPoly.mul p q)) (QRat.mul (QPoly.eval vars p) (QPoly.eval vars q))
  | QPoly.mk dp List.nil, _q =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.mul_congr (QPoly.empty_eval_zero vars dp) (QRat.eqv_refl _)) (QRat.zero_mul _))
  | QPoly.mk _dp (List.cons _pt _pts), QPoly.mk dq List.nil =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl _) (QPoly.empty_eval_zero vars dq)) (QRat.mul_zero _))
  | QPoly.mk dp (List.cons pt pts), QPoly.mk dq (List.cons qt qts) =>
    QRat.eqv_trans
      (QRat.divPos_congr (Pos.mul dp dq) (ipMul_sound vars (List.cons pt pts) (List.cons qt qts)))
      (QRat.divPos_mul (evalIntPoly vars (List.cons pt pts)) (evalIntPoly vars (List.cons qt qts)) dp dq)

def QPoly.divPos (p : QPoly) (d : Pos) : QPoly :=
  match p.terms with
  | List.nil => QPoly.zero
  | _ => QPoly.mk (Pos.mul p.den d) p.terms

def QPoly.divPos_sound (vars : PNat -> QRat) :
    forall (p : QPoly) (d : Pos), QRat.Eqv (QPoly.eval vars (QPoly.divPos p d)) (QRat.divPos (QPoly.eval vars p) d)
  | QPoly.mk dp List.nil, d =>
    QRat.eqv_symm (QRat.eqv_trans (QRat.divPos_congr d (QPoly.empty_eval_zero vars dp)) (QRat.divPos_zero d))
  | QPoly.mk dp (List.cons pt pts), d =>
    QRat.divPos_divPos (evalIntPoly vars (List.cons pt pts)) dp d

def QPoly.pow (p : QPoly) : PNat -> QPoly
  | PNat.zero => QPoly.constRat ZInt.one Pos.xH
  | PNat.succ k => QPoly.mul p (QPoly.pow p k)

def QPoly.pow_sound (vars : PNat -> QRat) (p : QPoly) :
    forall k : PNat, QRat.Eqv (QPoly.eval vars (QPoly.pow p k)) (QRat.pow (QPoly.eval vars p) k)
  | PNat.zero => QPoly.constRat_sound vars ZInt.one Pos.xH
  | PNat.succ k => QRat.eqv_trans (QPoly.mul_sound vars p (QPoly.pow p k)) (QRat.mul_congr (QRat.eqv_refl _) (QPoly.pow_sound vars p k))

def QPoly.eqCheck (p q : QPoly) : Bool :=
  match Pos.beq p.den q.den with
  | Bool.true => intPolyBeq p.terms q.terms
  | Bool.false =>
    intPolyBeq (ipScale (ZInt.pos q.den) p.terms) (ipScale (ZInt.pos p.den) q.terms)

def QPoly.eqCheck_sound (vars : PNat -> QRat) (p q : QPoly) (h : Eq (QPoly.eqCheck p q) Bool.true) :
    QRat.Eqv (QPoly.eval vars p) (QPoly.eval vars q) :=
  have go : forall (b : Bool), Eq (Pos.beq p.den q.den) b ->
      Eq (match b with
          | Bool.true => intPolyBeq p.terms q.terms
          | Bool.false => intPolyBeq (ipScale (ZInt.pos q.den) p.terms) (ipScale (ZInt.pos p.den) q.terms)) Bool.true ->
      QRat.Eqv (QPoly.eval vars p) (QPoly.eval vars q) :=
    fun b hb h0 =>
      match b, hb, h0 with
      | Bool.true, hb, h0 =>
        have hd : Eq p.den q.den := Pos.beq_eq p.den q.den hb
        have ht : Eq p.terms q.terms := intPolyBeq_eq p.terms q.terms h0
        have hpq : Eq p q :=
          match p, q, hd, ht with
          | QPoly.mk _dp _pts, QPoly.mk _dq _qts, hd, ht => congrArg2 QPoly.mk hd ht
        Eq.subst (motive := fun x => QRat.Eqv (QPoly.eval vars p) (QPoly.eval vars x)) hpq (QRat.eqv_refl _)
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

/-! ## 6. 4D Hurwitz Quaternions (`HQ`) over `QRat` -/

structure HQ where
  w : QRat
  x : QRat
  y : QRat
  z : QRat

def HQ.sc (r : QRat) : HQ := HQ.mk r QRat.zero QRat.zero QRat.zero
def HQ.ofZInt (n : ZInt) : HQ := HQ.sc (QRat.ofZInt n)
def HQ.rat (n : ZInt) (d : Pos) : HQ := HQ.sc (QRat.rat n d)
def HQ.zero : HQ := HQ.ofZInt ZInt.zero
def HQ.one : HQ := HQ.ofZInt ZInt.one
def HQ.basisI : HQ := HQ.mk QRat.zero QRat.one QRat.zero QRat.zero
def HQ.basisJ : HQ := HQ.mk QRat.zero QRat.zero QRat.one QRat.zero
def HQ.basisK : HQ := HQ.mk QRat.zero QRat.zero QRat.zero QRat.one

def HQ.quat (a b c d : HQ) : HQ := HQ.mk a.w b.w c.w d.w
def HQ.conj (q : HQ) : HQ := HQ.mk q.w (QRat.neg q.x) (QRat.neg q.y) (QRat.neg q.z)
def HQ.re (q : HQ) : HQ := HQ.sc q.w
def HQ.im (q : HQ) : HQ := HQ.mk QRat.zero q.x q.y q.z
def HQ.qx (q : HQ) : HQ := HQ.sc q.x
def HQ.qy (q : HQ) : HQ := HQ.sc q.y
def HQ.qz (q : HQ) : HQ := HQ.sc q.z

def HQ.add (a b : HQ) : HQ := HQ.mk (QRat.add a.w b.w) (QRat.add a.x b.x) (QRat.add a.y b.y) (QRat.add a.z b.z)
def HQ.neg (a : HQ) : HQ := HQ.mk (QRat.neg a.w) (QRat.neg a.x) (QRat.neg a.y) (QRat.neg a.z)
def HQ.sub (a b : HQ) : HQ := HQ.add a (HQ.neg b)

def HQ.mul (a b : HQ) : HQ :=
  HQ.mk
    (QRat.sub (QRat.sub (QRat.sub (QRat.mul a.w b.w) (QRat.mul a.x b.x)) (QRat.mul a.y b.y)) (QRat.mul a.z b.z))
    (QRat.sub (QRat.add (QRat.add (QRat.mul a.w b.x) (QRat.mul a.x b.w)) (QRat.mul a.y b.z)) (QRat.mul a.z b.y))
    (QRat.add (QRat.add (QRat.sub (QRat.mul a.w b.y) (QRat.mul a.x b.z)) (QRat.mul a.y b.w)) (QRat.mul a.z b.x))
    (QRat.add (QRat.sub (QRat.add (QRat.mul a.w b.z) (QRat.mul a.x b.y)) (QRat.mul a.y b.x)) (QRat.mul a.z b.w))

def HQ.divPos (a : HQ) (d : Pos) : HQ :=
  HQ.mk (QRat.divPos a.w d) (QRat.divPos a.x d) (QRat.divPos a.y d) (QRat.divPos a.z d)

def HQ.scaleRat (n : ZInt) (d : Pos) (a : HQ) : HQ :=
  HQ.mk (QRat.scaleRat n d a.w) (QRat.scaleRat n d a.x) (QRat.scaleRat n d a.y) (QRat.scaleRat n d a.z)

def HQ.pow (a : HQ) : PNat -> HQ
  | PNat.zero => HQ.one
  | PNat.succ k => HQ.mul a (HQ.pow a k)

def HQ.normSqScalar (q : HQ) : QRat :=
  QRat.add (QRat.add (QRat.mul q.w q.w) (QRat.mul q.x q.x))
           (QRat.add (QRat.mul q.y q.y) (QRat.mul q.z q.z))

def HQ.norm_sq (q : HQ) : HQ := HQ.sc (HQ.normSqScalar q)

def HQ.dot (a b : HQ) : HQ :=
  HQ.sc (QRat.add (QRat.add (QRat.mul a.w b.w) (QRat.mul a.x b.x))
               (QRat.add (QRat.mul a.y b.y) (QRat.mul a.z b.z)))

def HQ.cross (a b : HQ) : HQ :=
  HQ.mk QRat.zero
    (QRat.sub (QRat.mul a.y b.z) (QRat.mul a.z b.y))
    (QRat.sub (QRat.mul a.z b.x) (QRat.mul a.x b.z))
    (QRat.sub (QRat.mul a.x b.y) (QRat.mul a.y b.x))

def HQ.comm (a b : HQ) : HQ := HQ.sub (HQ.mul a b) (HQ.mul b a)
def HQ.plaquette (a b : HQ) : HQ := HQ.mul (HQ.mul a b) (HQ.mul (HQ.conj a) (HQ.conj b))

def HQ.compassTerm (w a b c : QRat) (v : HQ) : HQ :=
  let g : HQ := HQ.mk w a b c
  HQ.mul (HQ.mul g v) (HQ.conj g)

def HQ.pos3 : Pos := Pos.xI Pos.xH
def HQ.pos4 : Pos := Pos.xO (Pos.xO Pos.xH)
def HQ.pos12 : Pos := Pos.xO (Pos.xO (Pos.xI Pos.xH))

def HQ.compass (q v : HQ) : HQ :=
  let qw := q.w; let HQ.qx := q.x; let HQ.qy := q.y; let HQ.qz := q.z
  let nqx := QRat.neg HQ.qx; let nqy := QRat.neg HQ.qy; let nqz := QRat.neg HQ.qz
  let s0  := HQ.add HQ.zero (HQ.compassTerm qw HQ.qx HQ.qy HQ.qz v)
  let s1  := HQ.add s0   (HQ.compassTerm qw HQ.qy HQ.qz HQ.qx v)
  let s2  := HQ.add s1   (HQ.compassTerm qw HQ.qz HQ.qx HQ.qy v)
  let s3  := HQ.add s2   (HQ.compassTerm qw HQ.qx nqy nqz v)
  let s4  := HQ.add s3   (HQ.compassTerm qw nqy nqz HQ.qx v)
  let s5  := HQ.add s4   (HQ.compassTerm qw nqz HQ.qx nqy v)
  let s6  := HQ.add s5   (HQ.compassTerm qw nqx HQ.qy nqz v)
  let s7  := HQ.add s6   (HQ.compassTerm qw HQ.qy nqz nqx v)
  let s8  := HQ.add s7   (HQ.compassTerm qw nqz nqx HQ.qy v)
  let s9  := HQ.add s8   (HQ.compassTerm qw nqx nqy HQ.qz v)
  let s10 := HQ.add s9   (HQ.compassTerm qw nqy HQ.qz nqx v)
  let s11 := HQ.add s10  (HQ.compassTerm qw HQ.qz nqx nqy v)
  HQ.divPos s11 HQ.pos12

def HQ.compass_eig (q : HQ) : HQ :=
  HQ.sc (QRat.divPos (QRat.sub (QRat.mul (QRat.ofZInt (ZInt.pos HQ.pos4)) (QRat.mul q.w q.w)) (HQ.normSqScalar q)) HQ.pos3)

def HQ.Eqv (a b : HQ) : Prop :=
  And (QRat.Eqv a.w b.w) (And (QRat.Eqv a.x b.x) (And (QRat.Eqv a.y b.y) (QRat.Eqv a.z b.z)))

def HQ.Le (a b : HQ) : Prop := QRat.Le a.w b.w
def HQ.Ge (a b : HQ) : Prop := HQ.Le b a

def HQ.eqv_refl (a : HQ) : HQ.Eqv a a :=
  And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))

def HQ.eqv_symm {a b : HQ} (h : HQ.Eqv a b) : HQ.Eqv b a :=
  And.intro (QRat.eqv_symm h.left)
    (And.intro (QRat.eqv_symm h.right.left)
      (And.intro (QRat.eqv_symm h.right.right.left) (QRat.eqv_symm h.right.right.right)))

def HQ.eqv_trans {a b c : HQ} (hab : HQ.Eqv a b) (hbc : HQ.Eqv b c) : HQ.Eqv a c :=
  And.intro (QRat.eqv_trans hab.left hbc.left)
    (And.intro (QRat.eqv_trans hab.right.left hbc.right.left)
      (And.intro (QRat.eqv_trans hab.right.right.left hbc.right.right.left)
                 (QRat.eqv_trans hab.right.right.right hbc.right.right.right)))

def HQ.add_congr {a1 a2 b1 b2 : HQ} (ha : HQ.Eqv a1 a2) (hb : HQ.Eqv b1 b2) : HQ.Eqv (HQ.add a1 b1) (HQ.add a2 b2) :=
  And.intro (QRat.add_congr ha.left hb.left)
    (And.intro (QRat.add_congr ha.right.left hb.right.left)
      (And.intro (QRat.add_congr ha.right.right.left hb.right.right.left)
                 (QRat.add_congr ha.right.right.right hb.right.right.right)))

def HQ.neg_congr {a b : HQ} (h : HQ.Eqv a b) : HQ.Eqv (HQ.neg a) (HQ.neg b) :=
  And.intro (QRat.neg_congr h.left)
    (And.intro (QRat.neg_congr h.right.left)
      (And.intro (QRat.neg_congr h.right.right.left) (QRat.neg_congr h.right.right.right)))

def HQ.sub_congr {a1 a2 b1 b2 : HQ} (ha : HQ.Eqv a1 a2) (hb : HQ.Eqv b1 b2) : HQ.Eqv (HQ.sub a1 b1) (HQ.sub a2 b2) :=
  HQ.add_congr ha (HQ.neg_congr hb)

def HQ.mul_congr {a1 a2 b1 b2 : HQ} (ha : HQ.Eqv a1 a2) (hb : HQ.Eqv b1 b2) : HQ.Eqv (HQ.mul a1 b1) (HQ.mul a2 b2) :=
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

def HQ.divPos_congr {a b : HQ} (d : Pos) (h : HQ.Eqv a b) : HQ.Eqv (HQ.divPos a d) (HQ.divPos b d) :=
  And.intro (QRat.divPos_congr d h.left)
    (And.intro (QRat.divPos_congr d h.right.left)
      (And.intro (QRat.divPos_congr d h.right.right.left) (QRat.divPos_congr d h.right.right.right)))

def HQ.scaleRat_congr (n : ZInt) (d : Pos) {a b : HQ} (h : HQ.Eqv a b) : HQ.Eqv (HQ.scaleRat n d a) (HQ.scaleRat n d b) :=
  And.intro (QRat.mul_congr (QRat.eqv_refl _) h.left)
    (And.intro (QRat.mul_congr (QRat.eqv_refl _) h.right.left)
      (And.intro (QRat.mul_congr (QRat.eqv_refl _) h.right.right.left)
                 (QRat.mul_congr (QRat.eqv_refl _) h.right.right.right)))

def HQ.pow_congr {a b : HQ} (h : HQ.Eqv a b) : forall k : PNat, HQ.Eqv (HQ.pow a k) (HQ.pow b k)
  | PNat.zero => HQ.eqv_refl HQ.one
  | PNat.succ k => HQ.mul_congr h (HQ.pow_congr h k)

def HQ.conj_congr {a b : HQ} (h : HQ.Eqv a b) : HQ.Eqv (HQ.conj a) (HQ.conj b) :=
  And.intro h.left
    (And.intro (QRat.neg_congr h.right.left)
      (And.intro (QRat.neg_congr h.right.right.left) (QRat.neg_congr h.right.right.right)))

def HQ.sc_congr {a b : QRat} (h : QRat.Eqv a b) : HQ.Eqv (HQ.sc a) (HQ.sc b) :=
  And.intro h (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))

def HQ.normSqScalar_congr {a b : HQ} (h : HQ.Eqv a b) : QRat.Eqv (HQ.normSqScalar a) (HQ.normSqScalar b) :=
  QRat.add_congr
    (QRat.add_congr (QRat.mul_congr h.left h.left) (QRat.mul_congr h.right.left h.right.left))
    (QRat.add_congr (QRat.mul_congr h.right.right.left h.right.right.left)
                    (QRat.mul_congr h.right.right.right h.right.right.right))

def HQ.sub_w_zero {a b : HQ} (h : HQ.Eqv a b) : QRat.Eqv (HQ.sub a b).w QRat.zero := QRat.sub_eqv_zero_of_eqv h.left
def HQ.sub_x_zero {a b : HQ} (h : HQ.Eqv a b) : QRat.Eqv (HQ.sub a b).x QRat.zero := QRat.sub_eqv_zero_of_eqv h.right.left
def HQ.sub_y_zero {a b : HQ} (h : HQ.Eqv a b) : QRat.Eqv (HQ.sub a b).y QRat.zero := QRat.sub_eqv_zero_of_eqv h.right.right.left
def HQ.sub_z_zero {a b : HQ} (h : HQ.Eqv a b) : QRat.Eqv (HQ.sub a b).z QRat.zero := QRat.sub_eqv_zero_of_eqv h.right.right.right

/-! ## 7. 4D Normalized Polynomial Quaternions (`QPoly4`) -/

structure QPoly4 where
  w : QPoly
  x : QPoly
  y : QPoly
  z : QPoly

def QPoly4.eval (vars : PNat -> QRat) (p : QPoly4) : HQ :=
  HQ.mk (QPoly.eval vars p.w) (QPoly.eval vars p.x) (QPoly.eval vars p.y) (QPoly.eval vars p.z)

def QPoly4.sc (p : QPoly) : QPoly4 := QPoly4.mk p QPoly.zero QPoly.zero QPoly.zero
def QPoly4.zero : QPoly4 := QPoly4.sc QPoly.zero
def QPoly4.one : QPoly4 := QPoly4.sc (QPoly.constRat ZInt.one Pos.xH)
def QPoly4.basisI : QPoly4 := QPoly4.mk QPoly.zero (QPoly.constRat ZInt.one Pos.xH) QPoly.zero QPoly.zero
def QPoly4.basisJ : QPoly4 := QPoly4.mk QPoly.zero QPoly.zero (QPoly.constRat ZInt.one Pos.xH) QPoly.zero
def QPoly4.basisK : QPoly4 := QPoly4.mk QPoly.zero QPoly.zero QPoly.zero (QPoly.constRat ZInt.one Pos.xH)

def QPoly4.quat (a b c d : QPoly4) : QPoly4 := QPoly4.mk a.w b.w c.w d.w
def QPoly4.conj (q : QPoly4) : QPoly4 := QPoly4.mk q.w (QPoly.neg q.x) (QPoly.neg q.y) (QPoly.neg q.z)
def QPoly4.re (q : QPoly4) : QPoly4 := QPoly4.sc q.w
def QPoly4.im (q : QPoly4) : QPoly4 := QPoly4.mk QPoly.zero q.x q.y q.z
def QPoly4.qx (q : QPoly4) : QPoly4 := QPoly4.sc q.x
def QPoly4.qy (q : QPoly4) : QPoly4 := QPoly4.sc q.y
def QPoly4.qz (q : QPoly4) : QPoly4 := QPoly4.sc q.z

def QPoly4.add (a b : QPoly4) : QPoly4 :=
  QPoly4.mk (QPoly.add a.w b.w) (QPoly.add a.x b.x) (QPoly.add a.y b.y) (QPoly.add a.z b.z)

def QPoly4.neg (a : QPoly4) : QPoly4 :=
  QPoly4.mk (QPoly.neg a.w) (QPoly.neg a.x) (QPoly.neg a.y) (QPoly.neg a.z)

def QPoly4.sub (a b : QPoly4) : QPoly4 := QPoly4.add a (QPoly4.neg b)

def QPoly4.mul (a b : QPoly4) : QPoly4 :=
  QPoly4.mk
    (QPoly.sub (QPoly.sub (QPoly.sub (QPoly.mul a.w b.w) (QPoly.mul a.x b.x)) (QPoly.mul a.y b.y)) (QPoly.mul a.z b.z))
    (QPoly.sub (QPoly.add (QPoly.add (QPoly.mul a.w b.x) (QPoly.mul a.x b.w)) (QPoly.mul a.y b.z)) (QPoly.mul a.z b.y))
    (QPoly.add (QPoly.add (QPoly.sub (QPoly.mul a.w b.y) (QPoly.mul a.x b.z)) (QPoly.mul a.y b.w)) (QPoly.mul a.z b.x))
    (QPoly.add (QPoly.sub (QPoly.add (QPoly.mul a.w b.z) (QPoly.mul a.x b.y)) (QPoly.mul a.y b.x)) (QPoly.mul a.z b.w))

def QPoly4.divPos (a : QPoly4) (d : Pos) : QPoly4 :=
  QPoly4.mk (QPoly.divPos a.w d) (QPoly.divPos a.x d) (QPoly.divPos a.y d) (QPoly.divPos a.z d)

def QPoly4.scaleRat (n : ZInt) (d : Pos) (a : QPoly4) : QPoly4 :=
  let c := QPoly.constRat n d
  QPoly4.mk (QPoly.mul c a.w) (QPoly.mul c a.x) (QPoly.mul c a.y) (QPoly.mul c a.z)

def QPoly4.pow (a : QPoly4) : PNat -> QPoly4
  | PNat.zero => QPoly4.one
  | PNat.succ k => QPoly4.mul a (QPoly4.pow a k)

def QPoly4.normSqPoly (q : QPoly4) : QPoly :=
  QPoly.add (QPoly.add (QPoly.mul q.w q.w) (QPoly.mul q.x q.x))
            (QPoly.add (QPoly.mul q.y q.y) (QPoly.mul q.z q.z))

def QPoly4.norm_sq (q : QPoly4) : QPoly4 := QPoly4.sc (QPoly4.normSqPoly q)

def QPoly4.dot (a b : QPoly4) : QPoly4 :=
  QPoly4.sc (QPoly.add (QPoly.add (QPoly.mul a.w b.w) (QPoly.mul a.x b.x))
                (QPoly.add (QPoly.mul a.y b.y) (QPoly.mul a.z b.z)))

def QPoly4.cross (a b : QPoly4) : QPoly4 :=
  QPoly4.mk QPoly.zero
    (QPoly.sub (QPoly.mul a.y b.z) (QPoly.mul a.z b.y))
    (QPoly.sub (QPoly.mul a.z b.x) (QPoly.mul a.x b.z))
    (QPoly.sub (QPoly.mul a.x b.y) (QPoly.mul a.y b.x))

def QPoly4.comm (a b : QPoly4) : QPoly4 := QPoly4.sub (QPoly4.mul a b) (QPoly4.mul b a)
def QPoly4.plaquette (a b : QPoly4) : QPoly4 := QPoly4.mul (QPoly4.mul a b) (QPoly4.mul (QPoly4.conj a) (QPoly4.conj b))

def QPoly4.compassTerm (w a b c : QPoly) (v : QPoly4) : QPoly4 :=
  let g : QPoly4 := QPoly4.mk w a b c
  QPoly4.mul (QPoly4.mul g v) (QPoly4.conj g)

def QPoly4.compass (q v : QPoly4) : QPoly4 :=
  let qw := q.w; let QPoly4.qx := q.x; let QPoly4.qy := q.y; let QPoly4.qz := q.z
  let nqx := QPoly.neg QPoly4.qx; let nqy := QPoly.neg QPoly4.qy; let nqz := QPoly.neg QPoly4.qz
  let s0  := QPoly4.add QPoly4.zero (QPoly4.compassTerm qw QPoly4.qx QPoly4.qy QPoly4.qz v)
  let s1  := QPoly4.add s0   (QPoly4.compassTerm qw QPoly4.qy QPoly4.qz QPoly4.qx v)
  let s2  := QPoly4.add s1   (QPoly4.compassTerm qw QPoly4.qz QPoly4.qx QPoly4.qy v)
  let s3  := QPoly4.add s2   (QPoly4.compassTerm qw QPoly4.qx nqy nqz v)
  let s4  := QPoly4.add s3   (QPoly4.compassTerm qw nqy nqz QPoly4.qx v)
  let s5  := QPoly4.add s4   (QPoly4.compassTerm qw nqz QPoly4.qx nqy v)
  let s6  := QPoly4.add s5   (QPoly4.compassTerm qw nqx QPoly4.qy nqz v)
  let s7  := QPoly4.add s6   (QPoly4.compassTerm qw QPoly4.qy nqz nqx v)
  let s8  := QPoly4.add s7   (QPoly4.compassTerm qw nqz nqx QPoly4.qy v)
  let s9  := QPoly4.add s8   (QPoly4.compassTerm qw nqx nqy QPoly4.qz v)
  let s10 := QPoly4.add s9   (QPoly4.compassTerm qw nqy QPoly4.qz nqx v)
  let s11 := QPoly4.add s10  (QPoly4.compassTerm qw QPoly4.qz nqx nqy v)
  QPoly4.divPos s11 HQ.pos12

def QPoly4.compass_eig (q : QPoly4) : QPoly4 :=
  QPoly4.sc (QPoly.divPos (QPoly.sub (QPoly.mul (QPoly.constRat (ZInt.pos HQ.pos4) Pos.xH) (QPoly.mul q.w q.w)) (QPoly4.normSqPoly q)) HQ.pos3)

def QPoly4.eqCheck (a b : QPoly4) : Bool :=
  boolAnd (boolAnd (boolAnd (QPoly.eqCheck a.w b.w) (QPoly.eqCheck a.x b.x))
                   (QPoly.eqCheck a.y b.y))
          (QPoly.eqCheck a.z b.z)

def QPoly4.eqCheck_sound (vars : PNat -> QRat) (a b : QPoly4) (h : Eq (QPoly4.eqCheck a b) Bool.true) :
    HQ.Eqv (QPoly4.eval vars a) (QPoly4.eval vars b) :=
  have h123 := bool_and_left h
  have h4 := bool_and_right h
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  And.intro (QPoly.eqCheck_sound vars a.w b.w h1)
    (And.intro (QPoly.eqCheck_sound vars a.x b.x h2)
      (And.intro (QPoly.eqCheck_sound vars a.y b.y h3) (QPoly.eqCheck_sound vars a.z b.z h4)))

def QPoly4.add_sound (vars : PNat -> QRat) (a b : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.add a b)) (HQ.add (QPoly4.eval vars a) (QPoly4.eval vars b)) :=
  And.intro (QPoly.add_sound vars a.w b.w)
    (And.intro (QPoly.add_sound vars a.x b.x)
      (And.intro (QPoly.add_sound vars a.y b.y) (QPoly.add_sound vars a.z b.z)))

def QPoly4.neg_sound (vars : PNat -> QRat) (a : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.neg a)) (HQ.neg (QPoly4.eval vars a)) :=
  And.intro (QPoly.neg_sound vars a.w)
    (And.intro (QPoly.neg_sound vars a.x)
      (And.intro (QPoly.neg_sound vars a.y) (QPoly.neg_sound vars a.z)))

def QPoly4.sub_sound (vars : PNat -> QRat) (a b : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.sub a b)) (HQ.sub (QPoly4.eval vars a) (QPoly4.eval vars b)) :=
  HQ.eqv_trans (QPoly4.add_sound vars a (QPoly4.neg b)) (HQ.add_congr (HQ.eqv_refl _) (QPoly4.neg_sound vars b))

def QPoly4.mul_sound (vars : PNat -> QRat) (a b : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.mul a b)) (HQ.mul (QPoly4.eval vars a) (QPoly4.eval vars b)) :=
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

def QPoly4.divPos_sound (vars : PNat -> QRat) (a : QPoly4) (d : Pos) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.divPos a d)) (HQ.divPos (QPoly4.eval vars a) d) :=
  And.intro (QPoly.divPos_sound vars a.w d)
    (And.intro (QPoly.divPos_sound vars a.x d)
      (And.intro (QPoly.divPos_sound vars a.y d) (QPoly.divPos_sound vars a.z d)))

def QPoly4.scaleRat_sound (vars : PNat -> QRat) (n : ZInt) (d : Pos) (a : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.scaleRat n d a)) (HQ.scaleRat n d (QPoly4.eval vars a)) :=
  And.intro (QRat.eqv_trans (QPoly.mul_sound vars _ a.w) (QRat.mul_congr (QPoly.constRat_sound vars n d) (QRat.eqv_refl _)))
    (And.intro (QRat.eqv_trans (QPoly.mul_sound vars _ a.x) (QRat.mul_congr (QPoly.constRat_sound vars n d) (QRat.eqv_refl _)))
      (And.intro (QRat.eqv_trans (QPoly.mul_sound vars _ a.y) (QRat.mul_congr (QPoly.constRat_sound vars n d) (QRat.eqv_refl _)))
                 (QRat.eqv_trans (QPoly.mul_sound vars _ a.z) (QRat.mul_congr (QPoly.constRat_sound vars n d) (QRat.eqv_refl _)))))

def QPoly4.pow_sound (vars : PNat -> QRat) (a : QPoly4) :
    forall k : PNat, HQ.Eqv (QPoly4.eval vars (QPoly4.pow a k)) (HQ.pow (QPoly4.eval vars a) k)
  | PNat.zero =>
    And.intro (QPoly.constRat_sound vars ZInt.one Pos.xH)
      (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | PNat.succ k => HQ.eqv_trans (QPoly4.mul_sound vars a (QPoly4.pow a k)) (HQ.mul_congr (HQ.eqv_refl _) (QPoly4.pow_sound vars a k))

def QPoly4.conj_sound (vars : PNat -> QRat) (q : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.conj q)) (HQ.conj (QPoly4.eval vars q)) :=
  And.intro (QRat.eqv_refl _)
    (And.intro (QPoly.neg_sound vars q.x)
      (And.intro (QPoly.neg_sound vars q.y) (QPoly.neg_sound vars q.z)))

def QPoly4.normSqPoly_sound (vars : PNat -> QRat) (q : QPoly4) :
    QRat.Eqv (QPoly.eval vars (QPoly4.normSqPoly q)) (HQ.normSqScalar (QPoly4.eval vars q)) :=
  QRat.eqv_trans (QPoly.add_sound vars _ _)
    (QRat.add_congr
      (QRat.eqv_trans (QPoly.add_sound vars _ _)
        (QRat.add_congr (QPoly.mul_sound vars _ _) (QPoly.mul_sound vars _ _)))
      (QRat.eqv_trans (QPoly.add_sound vars _ _)
        (QRat.add_congr (QPoly.mul_sound vars _ _) (QPoly.mul_sound vars _ _))))

def QPoly4.compassTerm_sound (vars : PNat -> QRat) (w a b c : QPoly) (v : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.compassTerm w a b c v))
      (HQ.compassTerm (QPoly.eval vars w) (QPoly.eval vars a) (QPoly.eval vars b) (QPoly.eval vars c) (QPoly4.eval vars v)) :=
  HQ.eqv_trans (QPoly4.mul_sound vars _ _)
    (HQ.mul_congr (QPoly4.mul_sound vars _ _) (QPoly4.conj_sound vars _))

def QPoly4.compass_sound (vars : PNat -> QRat) (q v : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.compass q v)) (HQ.compass (QPoly4.eval vars q) (QPoly4.eval vars v)) :=
  have hn_x := QPoly.neg_sound vars q.x
  have hn_y := QPoly.neg_sound vars q.y
  have hn_z := QPoly.neg_sound vars q.z
  have c_congr : forall {w1 w2 a1 a2 b1 b2 c1 c2 : QRat},
      QRat.Eqv w1 w2 -> QRat.Eqv a1 a2 -> QRat.Eqv b1 b2 -> QRat.Eqv c1 c2 ->
      HQ.Eqv (HQ.compassTerm w1 a1 b1 c1 (QPoly4.eval vars v)) (HQ.compassTerm w2 a2 b2 c2 (QPoly4.eval vars v)) :=
    fun hw ha hb hc =>
      HQ.mul_congr (HQ.mul_congr (And.intro hw (And.intro ha (And.intro hb hc))) (HQ.eqv_refl _))
        (HQ.conj_congr (And.intro hw (And.intro ha (And.intro hb hc))))
  have t0  := QPoly4.compassTerm_sound vars q.w q.x q.y q.z v
  have t1  := QPoly4.compassTerm_sound vars q.w q.y q.z q.x v
  have t2  := QPoly4.compassTerm_sound vars q.w q.z q.x q.y v
  have t3  := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w q.x (QPoly.neg q.y) (QPoly.neg q.z) v) (c_congr (QRat.eqv_refl _) (QRat.eqv_refl _) hn_y hn_z)
  have t4  := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w (QPoly.neg q.y) (QPoly.neg q.z) q.x v) (c_congr (QRat.eqv_refl _) hn_y hn_z (QRat.eqv_refl _))
  have t5  := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w (QPoly.neg q.z) q.x (QPoly.neg q.y) v) (c_congr (QRat.eqv_refl _) hn_z (QRat.eqv_refl _) hn_y)
  have t6  := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w (QPoly.neg q.x) q.y (QPoly.neg q.z) v) (c_congr (QRat.eqv_refl _) hn_x (QRat.eqv_refl _) hn_z)
  have t7  := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w q.y (QPoly.neg q.z) (QPoly.neg q.x) v) (c_congr (QRat.eqv_refl _) (QRat.eqv_refl _) hn_z hn_x)
  have t8  := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w (QPoly.neg q.z) (QPoly.neg q.x) q.y v) (c_congr (QRat.eqv_refl _) hn_z hn_x (QRat.eqv_refl _))
  have t9  := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w (QPoly.neg q.x) (QPoly.neg q.y) q.z v) (c_congr (QRat.eqv_refl _) hn_x hn_y (QRat.eqv_refl _))
  have t10 := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w (QPoly.neg q.y) q.z (QPoly.neg q.x) v) (c_congr (QRat.eqv_refl _) hn_y (QRat.eqv_refl _) hn_x)
  have t11 := HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w q.z (QPoly.neg q.x) (QPoly.neg q.y) v) (c_congr (QRat.eqv_refl _) (QRat.eqv_refl _) hn_x hn_y)
  have step : forall {sa : QPoly4} {ha : HQ} {tb : QPoly4} {hb : HQ},
      HQ.Eqv (QPoly4.eval vars sa) ha -> HQ.Eqv (QPoly4.eval vars tb) hb -> HQ.Eqv (QPoly4.eval vars (QPoly4.add sa tb)) (HQ.add ha hb) :=
    fun hs ht => HQ.eqv_trans (QPoly4.add_sound vars _ _) (HQ.add_congr hs ht)
  HQ.eqv_trans (QPoly4.divPos_sound vars _ HQ.pos12)
    (HQ.divPos_congr HQ.pos12
      (step (step (step (step (step (step (step (step (step (step (step (step (HQ.eqv_refl _) t0) t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) t11))

def QPoly4.compass_eig_sound (vars : PNat -> QRat) (q : QPoly4) :
    HQ.Eqv (QPoly4.eval vars (QPoly4.compass_eig q)) (HQ.compass_eig (QPoly4.eval vars q)) :=
  HQ.sc_congr
    (QRat.eqv_trans (QPoly.divPos_sound vars _ HQ.pos3)
      (QRat.divPos_congr HQ.pos3
        (QRat.eqv_trans (QPoly.sub_sound vars _ _)
          (QRat.sub_congr
            (QRat.eqv_trans (QPoly.mul_sound vars _ _)
              (QRat.mul_congr (QPoly.constRat_sound vars (ZInt.pos HQ.pos4) Pos.xH) (QPoly.mul_sound vars q.w q.w)))
            (QPoly4.normSqPoly_sound vars q)))))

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

mutual
def HQExpr.evalList (vars : PNat -> QRat) (lenv : List HQ) : List HQExpr -> List HQ
  | List.nil => List.nil
  | List.cons e es => List.cons (HQExpr.eval vars lenv e) (HQExpr.evalList vars lenv es)

def HQExpr.eval (vars : PNat -> QRat) (lenv : List HQ) : HQExpr -> HQ
  | HQExpr.constZInt n => HQ.ofZInt n
  | HQExpr.varR i => HQ.sc (vars i)
  | HQExpr.varC r i => HQ.mk (vars r) (vars i) QRat.zero QRat.zero
  | HQExpr.varPure x y z => HQ.mk QRat.zero (vars x) (vars y) (vars z)
  | HQExpr.varHQ w x y z => HQ.mk (vars w) (vars x) (vars y) (vars z)
  | HQExpr.lvar idx => listGetD HQ.zero lenv idx
  | HQExpr.basisI => HQ.basisI
  | HQExpr.basisJ => HQ.basisJ
  | HQExpr.basisK => HQ.basisK
  | HQExpr.quat ew ex ey ez => HQ.quat (HQExpr.eval vars lenv ew) (HQExpr.eval vars lenv ex) (HQExpr.eval vars lenv ey) (HQExpr.eval vars lenv ez)
  | HQExpr.neg a => HQ.neg (HQExpr.eval vars lenv a)
  | HQExpr.add a b => HQ.add (HQExpr.eval vars lenv a) (HQExpr.eval vars lenv b)
  | HQExpr.sub a b => HQ.sub (HQExpr.eval vars lenv a) (HQExpr.eval vars lenv b)
  | HQExpr.mul a b => HQ.mul (HQExpr.eval vars lenv a) (HQExpr.eval vars lenv b)
  | HQExpr.divPos a d => HQ.divPos (HQExpr.eval vars lenv a) d
  | HQExpr.scaleRat n d a => HQ.scaleRat n d (HQExpr.eval vars lenv a)
  | HQExpr.pow a k => HQ.pow (HQExpr.eval vars lenv a) k
  | HQExpr.conj a => HQ.conj (HQExpr.eval vars lenv a)
  | HQExpr.re a => HQ.re (HQExpr.eval vars lenv a)
  | HQExpr.im a => HQ.im (HQExpr.eval vars lenv a)
  | HQExpr.qx a => HQ.qx (HQExpr.eval vars lenv a)
  | HQExpr.qy a => HQ.qy (HQExpr.eval vars lenv a)
  | HQExpr.qz a => HQ.qz (HQExpr.eval vars lenv a)
  | HQExpr.normSq a => HQ.norm_sq (HQExpr.eval vars lenv a)
  | HQExpr.dot a b => HQ.dot (HQExpr.eval vars lenv a) (HQExpr.eval vars lenv b)
  | HQExpr.cross a b => HQ.cross (HQExpr.eval vars lenv a) (HQExpr.eval vars lenv b)
  | HQExpr.comm a b => HQ.comm (HQExpr.eval vars lenv a) (HQExpr.eval vars lenv b)
  | HQExpr.plaquette a b => HQ.plaquette (HQExpr.eval vars lenv a) (HQExpr.eval vars lenv b)
  | HQExpr.compass a b => HQ.compass (HQExpr.eval vars lenv a) (HQExpr.eval vars lenv b)
  | HQExpr.compassEig a => HQ.compass_eig (HQExpr.eval vars lenv a)
  | HQExpr.letIn val body =>
    let v := HQExpr.eval vars lenv val
    HQExpr.eval vars (List.cons v lenv) body
  | HQExpr.callDef args body =>
    HQExpr.eval vars (HQExpr.evalList vars lenv args) body
end

mutual
def HQExpr.normList (lenv : List QPoly4) : List HQExpr -> List QPoly4
  | List.nil => List.nil
  | List.cons e es => List.cons (HQExpr.norm lenv e) (HQExpr.normList lenv es)

def HQExpr.norm (lenv : List QPoly4) : HQExpr -> QPoly4
  | HQExpr.constZInt n => QPoly4.sc (QPoly.constRat n Pos.xH)
  | HQExpr.varR i => QPoly4.sc (QPoly.var i)
  | HQExpr.varC r i => QPoly4.mk (QPoly.var r) (QPoly.var i) QPoly.zero QPoly.zero
  | HQExpr.varPure x y z => QPoly4.mk QPoly.zero (QPoly.var x) (QPoly.var y) (QPoly.var z)
  | HQExpr.varHQ w x y z => QPoly4.mk (QPoly.var w) (QPoly.var x) (QPoly.var y) (QPoly.var z)
  | HQExpr.lvar idx => listGetD QPoly4.zero lenv idx
  | HQExpr.basisI => QPoly4.basisI
  | HQExpr.basisJ => QPoly4.basisJ
  | HQExpr.basisK => QPoly4.basisK
  | HQExpr.quat ew ex ey ez => QPoly4.quat (HQExpr.norm lenv ew) (HQExpr.norm lenv ex) (HQExpr.norm lenv ey) (HQExpr.norm lenv ez)
  | HQExpr.neg a => QPoly4.neg (HQExpr.norm lenv a)
  | HQExpr.add a b => QPoly4.add (HQExpr.norm lenv a) (HQExpr.norm lenv b)
  | HQExpr.sub a b => QPoly4.sub (HQExpr.norm lenv a) (HQExpr.norm lenv b)
  | HQExpr.mul a b => QPoly4.mul (HQExpr.norm lenv a) (HQExpr.norm lenv b)
  | HQExpr.divPos a d => QPoly4.divPos (HQExpr.norm lenv a) d
  | HQExpr.scaleRat n d a => QPoly4.scaleRat n d (HQExpr.norm lenv a)
  | HQExpr.pow a k => QPoly4.pow (HQExpr.norm lenv a) k
  | HQExpr.conj a => QPoly4.conj (HQExpr.norm lenv a)
  | HQExpr.re a => QPoly4.re (HQExpr.norm lenv a)
  | HQExpr.im a => QPoly4.im (HQExpr.norm lenv a)
  | HQExpr.qx a => QPoly4.qx (HQExpr.norm lenv a)
  | HQExpr.qy a => QPoly4.qy (HQExpr.norm lenv a)
  | HQExpr.qz a => QPoly4.qz (HQExpr.norm lenv a)
  | HQExpr.normSq a => QPoly4.norm_sq (HQExpr.norm lenv a)
  | HQExpr.dot a b => QPoly4.dot (HQExpr.norm lenv a) (HQExpr.norm lenv b)
  | HQExpr.cross a b => QPoly4.cross (HQExpr.norm lenv a) (HQExpr.norm lenv b)
  | HQExpr.comm a b => QPoly4.comm (HQExpr.norm lenv a) (HQExpr.norm lenv b)
  | HQExpr.plaquette a b => QPoly4.plaquette (HQExpr.norm lenv a) (HQExpr.norm lenv b)
  | HQExpr.compass a b => QPoly4.compass (HQExpr.norm lenv a) (HQExpr.norm lenv b)
  | HQExpr.compassEig a => QPoly4.compass_eig (HQExpr.norm lenv a)
  | HQExpr.letIn val body =>
    let nv := HQExpr.norm lenv val
    HQExpr.norm (List.cons nv lenv) body
  | HQExpr.callDef args body =>
    HQExpr.norm (HQExpr.normList lenv args) body
end

def HQExpr.EnvRel (vars : PNat -> QRat) : List QPoly4 -> List HQ -> Prop
  | List.nil, List.nil => True
  | List.cons np nps, List.cons v vs => And (HQ.Eqv (QPoly4.eval vars np) v) (HQExpr.EnvRel vars nps vs)
  | _, _ => False

def HQExpr.envRel_lookup (vars : PNat -> QRat) :
    forall (nps : List QPoly4) (vs : List HQ) (idx : PNat),
      HQExpr.EnvRel vars nps vs -> HQ.Eqv (QPoly4.eval vars (listGetD QPoly4.zero nps idx)) (listGetD HQ.zero vs idx)
  | List.nil, List.nil, _ => fun _ => HQ.eqv_refl _
  | List.cons _ _, List.cons _ _, PNat.zero => fun h => h.left
  | List.cons _ nps, List.cons _ vs, PNat.succ k => fun h => HQExpr.envRel_lookup vars nps vs k h.right
  | List.nil, List.cons _ _, _ => fun h => False.elim h
  | List.cons _ _, List.nil, _ => fun h => False.elim h

mutual
def HQExpr.normList_sound (vars : PNat -> QRat) :
    forall (es : List HQExpr) (nps : List QPoly4) (vs : List HQ),
      HQExpr.EnvRel vars nps vs -> HQExpr.EnvRel vars (HQExpr.normList nps es) (HQExpr.evalList vars vs es)
  | List.nil, _, _, _ => True.intro
  | List.cons e es, nps, vs, henv =>
    And.intro (HQExpr.norm_sound vars e nps vs henv) (HQExpr.normList_sound vars es nps vs henv)

def HQExpr.norm_sound (vars : PNat -> QRat) :
    forall (e : HQExpr) (nps : List QPoly4) (vs : List HQ),
      HQExpr.EnvRel vars nps vs -> HQ.Eqv (QPoly4.eval vars (HQExpr.norm nps e)) (HQExpr.eval vars vs e)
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
  | HQExpr.lvar idx, nps, vs, henv => HQExpr.envRel_lookup vars nps vs idx henv
  | HQExpr.basisI, _, _, _ =>
    And.intro (QRat.eqv_refl _) (And.intro (QPoly.constRat_sound vars ZInt.one Pos.xH) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.basisJ, _, _, _ =>
    And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (And.intro (QPoly.constRat_sound vars ZInt.one Pos.xH) (QRat.eqv_refl _)))
  | HQExpr.basisK, _, _, _ =>
    And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QPoly.constRat_sound vars ZInt.one Pos.xH)))
  | HQExpr.quat ew ex ey ez, nps, vs, henv =>
    And.intro (HQExpr.norm_sound vars ew nps vs henv).left
      (And.intro (HQExpr.norm_sound vars ex nps vs henv).left
        (And.intro (HQExpr.norm_sound vars ey nps vs henv).left (HQExpr.norm_sound vars ez nps vs henv).left))
  | HQExpr.neg a, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.neg_sound vars _) (HQ.neg_congr (HQExpr.norm_sound vars a nps vs henv))
  | HQExpr.add a b, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.add_sound vars _ _)
      (HQ.add_congr (HQExpr.norm_sound vars a nps vs henv) (HQExpr.norm_sound vars b nps vs henv))
  | HQExpr.sub a b, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.sub_sound vars _ _)
      (HQ.sub_congr (HQExpr.norm_sound vars a nps vs henv) (HQExpr.norm_sound vars b nps vs henv))
  | HQExpr.mul a b, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.mul_sound vars _ _)
      (HQ.mul_congr (HQExpr.norm_sound vars a nps vs henv) (HQExpr.norm_sound vars b nps vs henv))
  | HQExpr.divPos a d, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.divPos_sound vars _ d)
      (HQ.divPos_congr d (HQExpr.norm_sound vars a nps vs henv))
  | HQExpr.scaleRat n d a, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.scaleRat_sound vars n d _)
      (HQ.scaleRat_congr n d (HQExpr.norm_sound vars a nps vs henv))
  | HQExpr.pow a k, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.pow_sound vars _ k)
      (HQ.pow_congr (HQExpr.norm_sound vars a nps vs henv) k)
  | HQExpr.conj a, nps, vs, henv =>
    HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr (HQExpr.norm_sound vars a nps vs henv))
  | HQExpr.re a, nps, vs, henv =>
    And.intro (HQExpr.norm_sound vars a nps vs henv).left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.im a, nps, vs, henv =>
    let ha := HQExpr.norm_sound vars a nps vs henv
    And.intro (QRat.eqv_refl _) (And.intro ha.right.left (And.intro ha.right.right.left ha.right.right.right))
  | HQExpr.qx a, nps, vs, henv =>
    And.intro (HQExpr.norm_sound vars a nps vs henv).right.left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.qy a, nps, vs, henv =>
    And.intro (HQExpr.norm_sound vars a nps vs henv).right.right.left (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.qz a, nps, vs, henv =>
    And.intro (HQExpr.norm_sound vars a nps vs henv).right.right.right (And.intro (QRat.eqv_refl _) (And.intro (QRat.eqv_refl _) (QRat.eqv_refl _)))
  | HQExpr.normSq a, nps, vs, henv =>
    HQ.sc_congr (QRat.eqv_trans (QPoly4.normSqPoly_sound vars _)
      (HQ.normSqScalar_congr (HQExpr.norm_sound vars a nps vs henv)))
  | HQExpr.dot a b, nps, vs, henv =>
    let ha := HQExpr.norm_sound vars a nps vs henv
    let hb := HQExpr.norm_sound vars b nps vs henv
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
    let ha := HQExpr.norm_sound vars a nps vs henv
    let hb := HQExpr.norm_sound vars b nps vs henv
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
    let ha := HQExpr.norm_sound vars a nps vs henv
    let hb := HQExpr.norm_sound vars b nps vs henv
    HQ.eqv_trans (QPoly4.sub_sound vars _ _)
      (HQ.sub_congr
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _) (HQ.mul_congr ha hb))
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _) (HQ.mul_congr hb ha)))
  | HQExpr.plaquette a b, nps, vs, henv =>
    let ha := HQExpr.norm_sound vars a nps vs henv
    let hb := HQExpr.norm_sound vars b nps vs henv
    HQ.eqv_trans (QPoly4.mul_sound vars _ _)
      (HQ.mul_congr
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _) (HQ.mul_congr ha hb))
        (HQ.eqv_trans (QPoly4.mul_sound vars _ _)
          (HQ.mul_congr
            (HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr ha))
            (HQ.eqv_trans (QPoly4.conj_sound vars _) (HQ.conj_congr hb)))))
  | HQExpr.compass a b, nps, vs, henv =>
    let ha := HQExpr.norm_sound vars a nps vs henv
    let hb := HQExpr.norm_sound vars b nps vs henv
    have c_cg : forall {w1 w2 x1 x2 y1 y2 z1 z2 : QRat},
        QRat.Eqv w1 w2 -> QRat.Eqv x1 x2 -> QRat.Eqv y1 y2 -> QRat.Eqv z1 z2 ->
        HQ.Eqv (HQ.compassTerm w1 x1 y1 z1 (QPoly4.eval vars (HQExpr.norm nps b)))
               (HQ.compassTerm w2 x2 y2 z2 (HQExpr.eval vars vs b)) :=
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
    let ha := HQExpr.norm_sound vars a nps vs henv
    HQ.eqv_trans (QPoly4.compass_eig_sound vars _)
      (HQ.sc_congr (QRat.divPos_congr HQ.pos3
        (QRat.sub_congr
          (QRat.mul_congr (QRat.eqv_refl _) (QRat.mul_congr ha.left ha.left))
          (HQ.normSqScalar_congr ha))))
  | HQExpr.letIn val body, nps, vs, henv =>
    HQExpr.norm_sound vars body (List.cons (HQExpr.norm nps val) nps) (List.cons (HQExpr.eval vars vs val) vs)
      (And.intro (HQExpr.norm_sound vars val nps vs henv) henv)
  | HQExpr.callDef args body, nps, vs, henv =>
    HQExpr.norm_sound vars body (HQExpr.normList nps args) (HQExpr.evalList vars vs args)
      (HQExpr.normList_sound vars args nps vs henv)
end

def verify_refl_hq (vars : PNat -> QRat) (lhs rhs : HQExpr)
    (h : Eq (QPoly4.eqCheck (HQExpr.norm List.nil lhs) (HQExpr.norm List.nil rhs)) Bool.true) :
    HQ.Eqv (HQExpr.eval vars List.nil lhs) (HQExpr.eval vars List.nil rhs) :=
  HQ.eqv_trans (HQ.eqv_symm (HQExpr.norm_sound vars lhs List.nil List.nil True.intro))
    (HQ.eqv_trans (QPoly4.eqCheck_sound vars _ _ h)
      (HQExpr.norm_sound vars rhs List.nil List.nil True.intro))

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

def qp4Comp_sound (vars : PNat -> QRat) (e : HQExpr) :
    forall c : PNat, QRat.Eqv (QPoly.eval vars (qp4Comp (HQExpr.norm List.nil e) c)) (hqComp (HQExpr.eval vars List.nil e) c)
  | PNat.zero => (HQExpr.norm_sound vars e List.nil List.nil True.intro).left
  | PNat.succ PNat.zero => (HQExpr.norm_sound vars e List.nil List.nil True.intro).right.left
  | PNat.succ (PNat.succ PNat.zero) => (HQExpr.norm_sound vars e List.nil List.nil True.intro).right.right.left
  | PNat.succ (PNat.succ (PNat.succ _)) => (HQExpr.norm_sound vars e List.nil List.nil True.intro).right.right.right

def eq_comp_zero {vars : PNat -> QRat} {lhs rhs : HQExpr} :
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

def normIdealComb_zero (vars : PNat -> QRat) :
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

def normGeAtom_sound (vars : PNat -> QRat) :
    forall (g : GeAtom), QRat.Eqv (QPoly.eval vars (normGeAtom g)) (evalGeAtom vars g)
  | GeAtom.hyp e => (HQExpr.norm_sound vars e List.nil List.nil True.intro).left
  | GeAtom.prod a b =>
    QRat.eqv_trans (QPoly.mul_sound vars _ _)
      (QRat.mul_congr (HQExpr.norm_sound vars a List.nil List.nil True.intro).left
                      (HQExpr.norm_sound vars b List.nil List.nil True.intro).left)

def AllGeZero (vars : PNat -> QRat) : List GeAtom -> Prop
  | List.nil => True
  | List.cons g gs => And (QRat.Le QRat.zero (evalGeAtom vars g)) (AllGeZero vars gs)

def ge_from_hq_le {vars : PNat -> QRat} {rhs lhs : HQExpr}
    (h : HQ.Le (HQExpr.eval vars List.nil rhs) (HQExpr.eval vars List.nil lhs)) :
    QRat.Le QRat.zero (evalGeAtom vars (GeAtom.hyp (HQExpr.sub lhs rhs))) :=
  QRat.sub_nonneg_of_le h

def ge_from_var_nonneg {vars : PNat -> QRat} (idx : PNat) (h : QRat.Le QRat.zero (vars idx)) :
    QRat.Le QRat.zero (evalGeAtom vars (GeAtom.hyp (HQExpr.varR idx))) := h

def allGeZero_get (vars : PNat -> QRat) :
    forall (gs : List GeAtom) (idx : PNat), AllGeZero vars gs ->
      QRat.Le QRat.zero (evalGeAtom vars (listGetD (GeAtom.hyp (HQExpr.constZInt ZInt.zero)) gs idx))
  | List.nil, _, _ => ZInt.le_refl ZInt.zero
  | List.cons _ _, PNat.zero, h => h.left
  | List.cons _ gs, PNat.succ k, h => allGeZero_get vars gs k h.right

def SqCert := List (Prod ZInt (Prod Pos QPoly))
def HypCert := List (Prod PNat (Prod ZInt (Prod Pos SqCert)))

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

def normSqCert_sound (vars : PNat -> QRat) :
    forall (sqs : SqCert), QRat.Eqv (QPoly.eval vars (normSqCert sqs)) (evalSqCert vars sqs)
  | List.nil => QRat.eqv_refl QRat.zero
  | List.cons (Prod.mk wn (Prod.mk wd sp)) rest =>
    QRat.eqv_trans (QPoly.add_sound vars _ _)
      (QRat.add_congr
        (QRat.eqv_trans (QPoly.mul_sound vars _ _)
          (QRat.mul_congr (QPoly.constRat_sound vars wn wd) (QPoly.mul_sound vars sp sp)))
        (normSqCert_sound vars rest))

def evalSqCert_nonneg (vars : PNat -> QRat) :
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

def normHypCert_nonneg (vars : PNat -> QRat) (ges : List GeAtom) (hges : AllGeZero vars ges) :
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

def verify_sos_ge (vars : PNat -> QRat) (lhs rhs : HQExpr)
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

def Polar.{u} : Type (u + 1) :=
  N1.Sig (Type u) fun P => N1.Sig (Type u) fun R => P → R → N1.Empty

def ofPolarity.{u} (sign : θ) : Polar.{u} :=
  let present := N1.ULift.{0, u} N1.Unit
  let absent  := N1.ULift.{0, u} N1.Empty
  let reject : absent → N1.Empty := fun | .up e => e
  match sign with
  | .positive => ⟨present, ⟨absent,  fun _ r => reject r⟩⟩
  | .neutral  => ⟨absent,  ⟨absent,  fun p _ => reject p⟩⟩
  | .negative => ⟨absent,  ⟨present, fun p _ => reject p⟩⟩

/-! ## Constructive arithmetic and proof by reflection -/

def Refutation.{u} (P : Type u) := P → N1.Empty

def Not0 := Refutation.{0}

def one_nat : Nat :=
  1

def two_nat : Nat :=
  Nat.succ one_nat

-- 1. Constructive arithmetic laws on `Nat` (built purely on `nat_ind`):
def add : Nat -> Nat -> Nat :=
  fun a b =>
    N1.nat_ind (fun (_ : Nat) => Nat) a b (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat) nk) => Nat.succ ih)

def mul : Nat -> Nat -> Nat :=
  fun a b =>
    N1.nat_ind (fun (_ : Nat) => Nat) a 0
        (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat) nk) => add b ih)

-- [PROVED | CertMLTT | U(0)] add_zero_r
def add_zero_r : (a : Nat) -> N1.Eq Nat (add a 0) a :=
  fun a =>
    N1.nat_ind (fun (x : Nat) => N1.Eq Nat (add x 0) x) a
        (@N1.Eq.refl Nat (add 0 0))
        (fun (x : Nat)
          (ih : (fun (x1 : Nat) => N1.Eq Nat (add x1 0) x1) x) => N1.eq_ind Nat
          (add x 0)
          (fun (y : Nat) (_ : N1.Eq Nat (add x 0) y) => N1.Eq Nat
            (Nat.succ (add x 0)) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (add x 0))) x ih)

def add_zero_r_staged := N1.atStage 8 add_zero_r

-- [PROVED | CertMLTT | U(0)] add_succ_r
def add_succ_r :
    (a : Nat) ->
    (b : Nat) ->
    N1.Eq Nat (add a (Nat.succ b)) (Nat.succ (add a b)) :=
  fun a b =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (add x (Nat.succ b))
          (Nat.succ (add x b))) a
        (@N1.Eq.refl Nat (add 0 (Nat.succ b)))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (add x1 (Nat.succ b))
              (Nat.succ (add x1 b))) x) => N1.eq_ind Nat
          (add x (Nat.succ b))
          (fun (y : Nat) (_ : N1.Eq Nat (add x (Nat.succ b)) y) => N1.Eq Nat
            (Nat.succ (add x (Nat.succ b))) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (add x (Nat.succ b))))
          (Nat.succ (add x b)) ih)

def add_succ_r_staged := N1.atStage 8 add_succ_r

-- [PROVED | CertMLTT | U(0)] add_assoc
def add_assoc :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    N1.Eq Nat (add (add a b) c)
        (add a (add b c)) :=
  fun a b c =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (add (add x b) c)
          (add x (add b c))) a
        (@N1.Eq.refl Nat (add (add 0 b) c))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (add (add x1 b) c)
              (add x1 (add b c))) x) => N1.eq_ind Nat
          (add (add x b) c)
          (fun (y : Nat)
            (_ : N1.Eq Nat (add (add x b) c) y) => N1.Eq Nat
            (Nat.succ (add (add x b) c)) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (add (add x b) c)))
          (add x (add b c)) ih)

def add_assoc_staged := N1.atStage 8 add_assoc

-- [PROVED | CertMLTT | U(0)] mul_one_l
def mul_one_l : (n : Nat) -> N1.Eq Nat (mul one_nat n) n :=
  fun n => add_zero_r n

def mul_one_l_staged := N1.atStage 8 mul_one_l

-- [PROVED | CertMLTT | U(0)] mul_one_r
def mul_one_r : (n : Nat) -> N1.Eq Nat (mul n one_nat) n :=
  fun n =>
    N1.nat_ind (fun (x : Nat) => N1.Eq Nat (mul x one_nat) x) n
        (@N1.Eq.refl Nat (mul 0 one_nat))
        (fun (x : Nat)
          (ih : (fun (x1 : Nat) => N1.Eq Nat (mul x1 one_nat) x1) x) =>
          N1.eq_ind Nat (mul x one_nat)
          (fun (y : Nat) (_ : N1.Eq Nat (mul x one_nat) y) => N1.Eq Nat
            (Nat.succ (mul x one_nat)) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (mul x one_nat))) x ih)

def mul_one_r_staged := N1.atStage 8 mul_one_r

-- [PROVED | CertMLTT | U(0)] mul_dist_l
def mul_dist_l :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    N1.Eq Nat (mul (add a b) c)
        (add (mul a c) (mul b c)) :=
  fun a b c =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (mul (add x b) c)
          (add (mul x c) (mul b c))) a
        (@N1.Eq.refl Nat (mul (add 0 b) c))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (mul (add x1 b) c)
              (add (mul x1 c) (mul b c))) x) => let
          step1 :=
          (N1.eq_ind Nat (mul (add x b) c)
            (fun (y : Nat)
              (_ : N1.Eq Nat (mul (add x b) c) y) => N1.Eq Nat
              (add c (mul (add x b) c))
              (add c y))
            (@N1.Eq.refl Nat
              (add c (mul (add x b) c)))
            (add (mul x c) (mul b c)) ih); let
          step2 :=
          (N1.eq_ind Nat
            (add (add c (mul x c))
              (mul b c))
            (fun (y : Nat)
              (_ : N1.Eq Nat
                (add (add c (mul x c))
                  (mul b c)) y) => N1.Eq Nat y
              (add (add c (mul x c))
                (mul b c)))
            (@N1.Eq.refl Nat
              (add (add c (mul x c))
                (mul b c)))
            (add c
              (add (mul x c) (mul b c)))
            (add_assoc c (mul x c) (mul b c)));
          N1.eq_ind Nat
          (add c
            (add (mul x c) (mul b c)))
          (fun (y : Nat)
            (_ : N1.Eq Nat
              (add c
                (add (mul x c) (mul b c))) y) =>
            N1.Eq Nat (add c (mul (add x b) c)) y)
          step1
          (add (add c (mul x c))
            (mul b c)) step2)

def mul_dist_l_staged := N1.atStage 8 mul_dist_l

-- [PROVED | CertMLTT | U(0)] mul_assoc
def mul_assoc :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    N1.Eq Nat (mul (mul a b) c)
        (mul a (mul b c)) :=
  fun a b c =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (mul (mul x b) c)
          (mul x (mul b c))) a
        (@N1.Eq.refl Nat (mul (mul 0 b) c))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (mul (mul x1 b) c)
              (mul x1 (mul b c))) x) => let step1 :=
          (mul_dist_l b (mul x b) c); N1.eq_ind Nat
          (mul (mul x b) c)
          (fun (y : Nat)
            (_ : N1.Eq Nat (mul (mul x b) c) y) => N1.Eq Nat
            (mul (add b (mul x b)) c)
            (add (mul b c) y)) step1
          (mul x (mul b c)) ih)

def mul_assoc_staged := N1.atStage 8 mul_assoc

-- 2. Constructive Divisibility & Primality:
def Divides : Nat -> Nat -> Type 0 :=
  fun d n => N1.Sig Nat (fun (q : Nat) => N1.Eq Nat (mul q d) n)

-- [PROVED | CertMLTT | U(0)] div_refl
def div_refl : (n : Nat) -> Divides n n :=
  fun n => ⟨one_nat, mul_one_l n⟩

def div_refl_staged := N1.atStage 8 div_refl

-- [PROVED | CertMLTT | U(0)] div_one
def div_one : (n : Nat) -> Divides one_nat n :=
  fun n => ⟨n, mul_one_r n⟩

def div_one_staged := N1.atStage 8 div_one

-- [PROVED | CertMLTT | U(0)] div_zero
def div_zero : (d : Nat) -> Divides d 0 :=
  fun d => ⟨0, @N1.Eq.refl Nat (mul 0 d)⟩

def div_zero_staged := N1.atStage 8 div_zero

-- [PROVED | CertMLTT | U(0)] div_trans
def div_trans :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    Divides a b ->
    Divides b c ->
    Divides a c :=
  fun a b c hab hbc =>
    let q1 := (N1.fst hab);
    let e1 := (N1.snd hab);
    let q2 := (N1.fst hbc);
    let e2 := (N1.snd hbc);
    let step1 :=
        (N1.eq_ind Nat (mul q1 a)
          (fun (y : Nat) (_ : N1.Eq Nat (mul q1 a) y) => N1.Eq Nat
            (mul q2 (mul q1 a)) (mul q2 y))
          (@N1.Eq.refl Nat (mul q2 (mul q1 a))) b e1);
    let step2 :=
        (N1.eq_ind Nat (mul q2 b)
          (fun (z : Nat) (_ : N1.Eq Nat (mul q2 b) z) => N1.Eq Nat
            (mul q2 (mul q1 a)) z) step1 c e2);
    ⟨mul q2 q1,
      N1.eq_ind Nat (mul q2 (mul q1 a))
          (fun (y : Nat)
            (_ : N1.Eq Nat (mul q2 (mul q1 a)) y) => N1.Eq Nat
            (mul (mul q2 q1) a) y)
          (mul_assoc q2 q1 a) c step2⟩

def div_trans_staged := N1.atStage 8 div_trans

def LeNat_nt : Nat -> Nat -> Type 0 :=
  fun m n => N1.Sig Nat (fun (k : Nat) => N1.Eq Nat (add k m) n)

def GtOne : Nat -> Type 0 :=
  fun n => LeNat_nt two_nat n

def PrimeWitness : Nat -> Type 0 :=
  fun p =>
    N1.Pair (GtOne p)
        ((d : Nat) -> Divides d p -> N1.Sum (N1.Eq Nat d one_nat)
          (N1.Eq Nat d p))

-- 4. In FINITE arithmetic (`Nat`), `1 + n != n` for ALL `n : Nat` (no absorption!):
def is_zero : Nat -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n N1.Unit
        (fun (nk : Nat) (_ : (fun (_ : Nat) => Type 0) nk) => N1.Empty)

def pred_nat : Nat -> Nat :=
  fun n => N1.nat_ind (fun (_ : Nat) => Nat) n 0 (fun (k : Nat) (_ : (fun (_ : Nat) => Nat) k) => k)

-- [PROVED | CertMLTT | U(0)] succ_inj_sym
def succ_inj_sym : (a : Nat) -> (b : Nat) -> N1.Eq Nat (Nat.succ a) (Nat.succ b) -> N1.Eq Nat a b :=
  fun a b h =>
    N1.eq_ind Nat (Nat.succ a)
        (fun (y : Nat) (_ : N1.Eq Nat (Nat.succ a) y) => N1.Eq Nat a (pred_nat y))
        (@N1.Eq.refl Nat a) (Nat.succ b) h

def succ_inj_sym_staged := N1.atStage 8 succ_inj_sym

-- [PROVED | CertMLTT | U(0)] finite_no_self_succ
def finite_no_self_succ : (n : Nat) -> Refutation.{0} (N1.Eq Nat (Nat.succ n) n) :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => Refutation.{0} (N1.Eq Nat (Nat.succ k) k)) n
        (fun (h0 : N1.Eq Nat 1 0) => N1.eq_ind Nat 0
          (fun (y : Nat) (_ : N1.Eq Nat 0 y) => is_zero y) N1.Unit.tt 1
          (N1.eq_ind Nat 1 (fun (z : Nat) (_ : N1.Eq Nat 1 z) => N1.Eq Nat z 1) (@N1.Eq.refl Nat 1) 0 h0))
        (fun (k : Nat) (ih : (fun (k1 : Nat) => Refutation.{0} (N1.Eq Nat (Nat.succ k1) k1)) k)
          (hsk : N1.Eq Nat (Nat.succ (Nat.succ k)) (Nat.succ k)) => ih
          (succ_inj_sym (Nat.succ k) k hsk))

def finite_no_self_succ_staged := N1.atStage 8 finite_no_self_succ

def E : Nat -> Nat -> Type 0 :=
  fun a b => N1.Eq Nat a b

def sym : (a : Nat) -> (b : Nat) -> E a b -> E b a :=
  fun a b h =>
    N1.eq_ind Nat a (fun (x : Nat) (_ : N1.Eq Nat a x) => E x a) (@N1.Eq.refl Nat a) b h

def trans :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    E a b ->
    E b c ->
    E a c :=
  fun a b c h k =>
    N1.eq_ind Nat b (fun (x : Nat) (_ : N1.Eq Nat b x) => E a x) h c k

def cong :
    (f : Nat -> Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    E a b ->
    E (f a) (f b) :=
  fun f a b h =>
    N1.eq_ind Nat a (fun (x : Nat) (_ : N1.Eq Nat a x) => E (f a) (f x))
        (@N1.Eq.refl Nat (f a)) b h

def zero_ne_succ : (n : Nat) -> E 0 (Nat.succ n) -> N1.Empty :=
  fun n h =>
    N1.eq_ind Nat 0 (fun (x : Nat) (_ : N1.Eq Nat 0 x) => is_zero x) N1.Unit.tt
        (Nat.succ n) h

-- [PROVED | CertMLTT | U(0)] add_cancel_l
def add_cancel_l :
    (c : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    E (add c a) (add c b) ->
    E a b :=
  fun c a b =>
    N1.nat_ind
        (fun (k : Nat) => E (add k a)
          (add k b) -> E a b) c
        (fun (h : E (add 0 a) (add 0 b)) => h)
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => E (add k1 a)
              (add k1 b) -> E a b) k)
          (h : E (add (Nat.succ k) a)
            (add (Nat.succ k) b)) => ih
          (succ_inj_sym (add k a) (add k b) h))

def add_cancel_l_staged := N1.atStage 8 add_cancel_l

-- [PROVED | CertMLTT | U(0)] add_comm
def add_comm :
    (a : Nat) ->
    (b : Nat) ->
    E (add a b) (add b a) :=
  fun a b =>
    N1.nat_ind
        (fun (k : Nat) => E (add k b) (add b k)) a
        (sym (add b 0) b (add_zero_r b))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => E (add k1 b)
              (add b k1)) k) => trans
          (Nat.succ (add k b)) (Nat.succ (add b k))
          (add b (Nat.succ k))
          (cong (fun (x : Nat) => Nat.succ x) (add k b)
            (add b k) ih)
          (sym (add b (Nat.succ k))
            (Nat.succ (add b k)) (add_succ_r b k)))

def add_comm_staged := N1.atStage 8 add_comm

-- [PROVED | CertMLTT | U(0)] prime_non_degeneracy
def prime_non_degeneracy :
    (p : Nat) ->
    PrimeWitness p ->
    N1.Pair (Not0 (E p 0))
        (Not0 (E p one_nat)) :=
  fun p prime =>
    let k := (N1.fst (N1.fst prime));
    let h :=
        (trans p (add k two_nat)
          (Nat.succ (Nat.succ k))
          (sym (add k two_nat) p
            (N1.snd (N1.fst prime))) (add_comm k two_nat));
    ⟨fun e =>
        zero_ne_succ (Nat.succ k)
            (trans 0 p (Nat.succ (Nat.succ k)) (sym p 0 e) h),
      fun e =>
        zero_ne_succ k
            (succ_inj_sym 0 (Nat.succ k)
              (trans one_nat p (Nat.succ (Nat.succ k))
                (sym p one_nat e) h))⟩

def prime_non_degeneracy_staged := N1.atStage 8 prime_non_degeneracy

-- [PROVED | CertMLTT | U(0)] mul_zero_r
def mul_zero_r : (a : Nat) -> E (mul a 0) 0 :=
  fun a =>
    N1.nat_ind (fun (k : Nat) => E (mul k 0) 0) a
        (@N1.Eq.refl Nat (mul 0 0))
        (fun (nk : Nat)
          (ih : (fun (k : Nat) => E (mul k 0) 0) nk) => ih)

def mul_zero_r_staged := N1.atStage 8 mul_zero_r

-- [PROVED | CertMLTT | U(0)] add_swap
def add_swap :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    E (add a (add b c))
        (add b (add a c)) :=
  fun a b c =>
    trans (add a (add b c))
        (add (add a b) c)
        (add b (add a c))
        (sym (add (add a b) c)
          (add a (add b c)) (add_assoc a b c))
        (trans (add (add a b) c)
          (add (add b a) c)
          (add b (add a c))
          (cong (fun (x : Nat) => add x c)
            (add a b) (add b a) (add_comm a b))
          (add_assoc b a c))

def add_swap_staged := N1.atStage 8 add_swap

-- [PROVED | CertMLTT | U(0)] mul_succ_r
def mul_succ_r :
    (a : Nat) ->
    (b : Nat) ->
    E (mul a (Nat.succ b))
        (add a (mul a b)) :=
  fun a b =>
    N1.nat_ind
        (fun (k : Nat) => E (mul k (Nat.succ b))
          (add k (mul k b))) a
        (@N1.Eq.refl Nat (mul 0 (Nat.succ b)))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => E (mul k1 (Nat.succ b))
              (add k1 (mul k1 b))) k) => cong
          (fun (t : Nat) => Nat.succ t) (add b (mul k (Nat.succ b)))
          (add k (add b (mul k b)))
          (trans (add b (mul k (Nat.succ b)))
            (add b (add k (mul k b)))
            (add k (add b (mul k b)))
            (cong (fun (t : Nat) => add b t)
              (mul k (Nat.succ b))
              (add k (mul k b)) ih)
            (add_swap b k (mul k b))))

def mul_succ_r_staged := N1.atStage 8 mul_succ_r

-- [PROVED | CertMLTT | U(0)] mul_comm
def mul_comm :
    (a : Nat) ->
    (b : Nat) ->
    E (mul a b) (mul b a) :=
  fun a b =>
    N1.nat_ind
        (fun (k : Nat) => E (mul k b) (mul b k)) a
        (sym (mul b 0) 0 (mul_zero_r b))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => E (mul k1 b)
              (mul b k1)) k) => trans
          (add b (mul k b))
          (add b (mul b k)) (mul b (Nat.succ k))
          (cong (fun (t : Nat) => add b t)
            (mul k b) (mul b k) ih)
          (sym (mul b (Nat.succ k))
            (add b (mul b k)) (mul_succ_r b k)))

def mul_comm_staged := N1.atStage 8 mul_comm

-- [PROVED | CertMLTT | U(0)] mul_cancel_r_pos
-- Cancel a strictly positive multiplier by stripping a copy from each successor.
def mul_cancel_r_pos :
    (c : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    E (mul a (Nat.succ c)) (mul b (Nat.succ c)) ->
    E a b :=
  fun c a =>
    N1.nat_ind
        (fun (k : Nat) => (b : Nat) -> E (mul k (Nat.succ c))
          (mul b (Nat.succ c)) -> E k b) a
        (fun (b : Nat) => N1.nat_ind
          (fun (j : Nat) => E 0
            (mul j (Nat.succ c)) -> E 0 j) b
          (fun (_ : E 0 (mul 0 (Nat.succ c))) => @N1.Eq.refl Nat 0)
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) => E 0
                (mul j1 (Nat.succ c)) -> E 0 j1) j)
            (h : E 0 (mul (Nat.succ j) (Nat.succ c))) => N1.empty_elim
            (E 0 (Nat.succ j))
            (zero_ne_succ
              (add c (mul j (Nat.succ c))) h)))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => (b : Nat) -> E (mul k1 (Nat.succ c))
              (mul b (Nat.succ c)) -> E k1 b) k)
          (b : Nat) => N1.nat_ind
          (fun (j : Nat) => E (mul (Nat.succ k) (Nat.succ c))
            (mul j (Nat.succ c)) -> E (Nat.succ k) j) b
          (fun
            (h : E (mul (Nat.succ k) (Nat.succ c))
              (mul 0 (Nat.succ c))) => N1.empty_elim (E (Nat.succ k) 0)
            (zero_ne_succ
              (add c (mul k (Nat.succ c)))
              (sym (mul (Nat.succ k) (Nat.succ c)) 0 h)))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) => E (mul (Nat.succ k) (Nat.succ c))
                (mul j1 (Nat.succ c)) -> E (Nat.succ k) j1) j)
            (h : E (mul (Nat.succ k) (Nat.succ c))
              (mul (Nat.succ j) (Nat.succ c))) => cong
            (fun (x : Nat) => Nat.succ x) k j
            (ih j
              (add_cancel_l (Nat.succ c) (mul k (Nat.succ c))
                (mul j (Nat.succ c)) h))))

def mul_cancel_r_pos_staged := N1.atStage 8 mul_cancel_r_pos

-- [PROVED | CertMLTT | U(0)] mul_cancel_l
def mul_cancel_l :
    (c : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    E (mul (Nat.succ c) a) (mul (Nat.succ c) b) ->
    E a b :=
  fun c a b h =>
    mul_cancel_r_pos c a b
        (trans (mul a (Nat.succ c))
          (mul (Nat.succ c) a) (mul b (Nat.succ c))
          (mul_comm a (Nat.succ c))
          (trans (mul (Nat.succ c) a)
            (mul (Nat.succ c) b) (mul b (Nat.succ c)) h
            (mul_comm (Nat.succ c) b)))

def mul_cancel_l_staged := N1.atStage 8 mul_cancel_l

def CayleyAdd : Nat -> Nat -> Nat :=
  add

def CayleyMul : Nat -> Nat -> Nat :=
  mul

-- [PROVED | CertMLTT | U(0)] cayley_add_reflect
def cayley_add_reflect :
    (a : Nat) ->
    (b : Nat) ->
    ((x : Nat) -> E (CayleyAdd a x)
          (CayleyAdd b x)) ->
    E a b :=
  fun a b h =>
    trans a (add a 0) b
        (sym (add a 0) a (add_zero_r a))
        (trans (add a 0) (add b 0) b (h 0)
          (add_zero_r b))

def cayley_add_reflect_staged := N1.atStage 8 cayley_add_reflect

-- [PROVED | CertMLTT | U(0)] cayley_mul_reflect
def cayley_mul_reflect :
    (a : Nat) ->
    (b : Nat) ->
    ((x : Nat) -> E (CayleyMul a x)
          (CayleyMul b x)) ->
    E a b :=
  fun a b h =>
    trans a (mul a one_nat) b
        (sym (mul a one_nat) a
          (mul_one_r a))
        (trans (mul a one_nat)
          (mul b one_nat) b (h one_nat)
          (mul_one_r b))

def cayley_mul_reflect_staged := N1.atStage 8 cayley_mul_reflect

def Division : Nat -> Nat -> Type 0 :=
  fun a d =>
    N1.Sig Nat
        (fun (q : Nat) => N1.Sig Nat
          (fun (r : Nat) => N1.Sig Nat
            (fun (gap : Nat) => N1.Pair
              (E a (add (mul q (Nat.succ d)) r))
              (E (add r gap) d))))

-- [PROVED | CertMLTT | U(0)] division_step
-- Increment the remainder until the gap reaches zero, then increment the quotient.
def division_step :
    (a : Nat) ->
    (d : Nat) ->
    (q : Nat) ->
    (r : Nat) ->
    (gap : Nat) ->
    E a (add (mul q (Nat.succ d)) r) ->
    E (add r gap) d ->
    Division (Nat.succ a) d :=
  fun a d q r gap h =>
    let m := (mul q (Nat.succ d));
    N1.nat_ind
        (fun (k : Nat) => E (add r k) d -> Division
          (Nat.succ a) d) gap
        (fun (bound : E (add r 0) d) => let rd :=
          (trans r (add r 0) d
            (sym (add r 0) r (add_zero_r r))
            bound); let ar :=
          (trans a (add m r) (add d m) h
            (trans (add m r) (add r m)
              (add d m) (add_comm m r)
              (cong (fun (t : Nat) => add t m) r d rd))); @N1.Sig.mk
          Nat
          (fun (q1 : Nat) => N1.Sig Nat
            (fun (r1 : Nat) => N1.Sig Nat
              (fun (gap1 : Nat) => N1.Pair
                (E (Nat.succ a)
                  (add (mul q1 (Nat.succ d)) r1))
                (E (add r1 gap1) d)))) (Nat.succ q)
          (@N1.Sig.mk Nat
            (fun (r1 : Nat) => N1.Sig Nat
              (fun (gap1 : Nat) => N1.Pair
                (E (Nat.succ a)
                  (add (mul (Nat.succ q) (Nat.succ d)) r1))
                (E (add r1 gap1) d))) 0
            (@N1.Sig.mk Nat
              (fun (gap1 : Nat) => N1.Pair
                (E (Nat.succ a)
                  (add (mul (Nat.succ q) (Nat.succ d)) 0))
                (E (add 0 gap1) d)) d
              (@N1.Sig.mk
                (E (Nat.succ a)
                  (add (mul (Nat.succ q) (Nat.succ d)) 0))
                (fun
                  (_ : E (Nat.succ a)
                    (add (mul (Nat.succ q) (Nat.succ d)) 0)) =>
                  E (add 0 d) d)
                (trans (Nat.succ a) (mul (Nat.succ q) (Nat.succ d))
                  (add (mul (Nat.succ q) (Nat.succ d)) 0)
                  (cong (fun (t : Nat) => Nat.succ t) a (add d m) ar)
                  (sym
                    (add (mul (Nat.succ q) (Nat.succ d)) 0)
                    (mul (Nat.succ q) (Nat.succ d))
                    (add_zero_r (mul (Nat.succ q) (Nat.succ d)))))
                (@N1.Eq.refl Nat (add 0 d))))))
        (fun (k : Nat)
          (_ :
            (fun (k1 : Nat) => E
              (add r k1) d -> Division (Nat.succ a) d) k)
          (bound : E (add r (Nat.succ k)) d) => @N1.Sig.mk Nat
          (fun (q1 : Nat) => N1.Sig Nat
            (fun (r1 : Nat) => N1.Sig Nat
              (fun (gap1 : Nat) => N1.Pair
                (E (Nat.succ a)
                  (add (mul q1 (Nat.succ d)) r1))
                (E (add r1 gap1) d)))) q
          (@N1.Sig.mk Nat
            (fun (r1 : Nat) => N1.Sig Nat
              (fun (gap1 : Nat) => N1.Pair
                (E (Nat.succ a)
                  (add (mul q (Nat.succ d)) r1))
                (E (add r1 gap1) d))) (Nat.succ r)
            (@N1.Sig.mk Nat
              (fun (gap1 : Nat) => N1.Pair
                (E (Nat.succ a)
                  (add (mul q (Nat.succ d)) (Nat.succ r)))
                (E (add (Nat.succ r) gap1) d)) k
              (@N1.Sig.mk
                (E (Nat.succ a)
                  (add (mul q (Nat.succ d)) (Nat.succ r)))
                (fun
                  (_ : E (Nat.succ a)
                    (add (mul q (Nat.succ d)) (Nat.succ r))) =>
                  E (add (Nat.succ r) k) d)
                (trans (Nat.succ a) (Nat.succ (add m r))
                  (add m (Nat.succ r))
                  (cong (fun (t : Nat) => Nat.succ t) a (add m r) h)
                  (sym (add m (Nat.succ r))
                    (Nat.succ (add m r)) (add_succ_r m r)))
                (trans (Nat.succ (add r k))
                  (add r (Nat.succ k)) d
                  (sym (add r (Nat.succ k))
                    (Nat.succ (add r k)) (add_succ_r r k)) bound)))))

def division_step_staged := N1.atStage 8 division_step

-- [PROVED | CertMLTT | U(0)] euclid_div
def euclid_div : (a : Nat) -> (d : Nat) -> Division a d :=
  fun a d =>
    N1.nat_ind (fun (k : Nat) => Division k d) a
        (@N1.Sig.mk Nat
          (fun (q : Nat) => N1.Sig Nat
            (fun (r : Nat) => N1.Sig Nat
              (fun (gap : Nat) => N1.Pair
                (E 0 (add (mul q (Nat.succ d)) r))
                (E (add r gap) d)))) 0
          (@N1.Sig.mk Nat
            (fun (r : Nat) => N1.Sig Nat
              (fun (gap : Nat) => N1.Pair
                (E 0 (add (mul 0 (Nat.succ d)) r))
                (E (add r gap) d))) 0
            (@N1.Sig.mk Nat
              (fun (gap : Nat) => N1.Pair
                (E 0 (add (mul 0 (Nat.succ d)) 0))
                (E (add 0 gap) d)) d
              (@N1.Sig.mk
                (E 0 (add (mul 0 (Nat.succ d)) 0))
                (fun
                  (_ : E 0
                    (add (mul 0 (Nat.succ d)) 0)) =>
                  E (add 0 d) d) (@N1.Eq.refl Nat 0)
                (@N1.Eq.refl Nat (add 0 d))))))
        (fun (k : Nat)
          (ih : (fun (k1 : Nat) => Division k1 d) k) => division_step k
          d (N1.fst ih) (N1.fst (N1.snd ih)) (N1.fst (N1.snd (N1.snd ih)))
          (N1.fst (N1.snd (N1.snd (N1.snd ih)))) (N1.snd (N1.snd (N1.snd (N1.snd ih)))))

def euclid_div_staged := N1.atStage 8 euclid_div

-- LE(i,n) exhibits a gap g with g + i = n. LT exhibits a positive gap.
def LE : Nat -> Nat -> Type 0 :=
  LeNat_nt

def LT : Nat -> Nat -> Type 0 :=
  fun i n =>
    N1.Sig Nat (fun (g : Nat) => E (Nat.succ (add g i)) n)

def Dec : Type 0 -> Type 0 :=
  fun P => N1.Sum P (Not0 P)

def split_le :
    (i : Nat) ->
    (n : Nat) ->
    LE i n ->
    N1.Sum (E i n) (LT i n) :=
  fun i n h =>
    (N1.nat_ind
          (fun (k : Nat) => E (add k i) n -> N1.Sum
            (E i n) (LT i n)) (N1.fst h)
          (fun (e : E (add 0 i) n) => @N1.Sum.inl
            (E i n) (LT i n) e)
          (fun (k : Nat)
            (_ :
              (fun (k1 : Nat) => E (add k1 i) n -> N1.Sum
                (E i n) (LT i n)) k)
            (e : E (add (Nat.succ k) i) n) => @N1.Sum.inr
            (E i n) (LT i n)
            (@N1.Sig.mk Nat
              (fun (g : Nat) => E (Nat.succ (add g i)) n) k e)))
        (N1.snd h)

def lt_succ_le : (i : Nat) -> (n : Nat) -> LT i
    (Nat.succ n) -> LE i n :=
  fun i n h =>
    ⟨N1.fst h, succ_inj_sym (add (N1.fst h) i) n (N1.snd h)⟩

def le_step : (i : Nat) -> (n : Nat) -> LE i n -> LE i (Nat.succ n) :=
  fun i n h =>
    ⟨Nat.succ (N1.fst h),
      cong (fun (t : Nat) => Nat.succ t) (add (N1.fst h) i) n
          (N1.snd h)⟩

def le_refl : (i : Nat) -> LE i i :=
  fun i => ⟨0, @N1.Eq.refl Nat (add 0 i)⟩

def lt_zero : (i : Nat) -> LT i 0 -> N1.Empty :=
  fun i h =>
    zero_ne_succ (add (N1.fst h) i)
        (sym (Nat.succ (add (N1.fst h) i)) 0 (N1.snd h))

-- step(n) can query previously built values at every strictly smaller argument.
def strong_ind :
    (P : Nat -> Type 0) ->
    ((n : Nat) -> ((i : Nat) -> LT i n -> P i) -> P n) ->
    (n : Nat) ->
    P n :=
  fun P step n =>
    let table :=
        (N1.nat_ind (fun (k : Nat) => (i : Nat) -> LT i k -> P i) (Nat.succ n)
          (fun (i : Nat) (h : LT i 0) => N1.empty_elim (P i)
            (lt_zero i h))
          (fun (k : Nat) (ih : (fun (k1 : Nat) => (i : Nat) -> LT i k1 -> P i) k) (i : Nat)
            (h : LT i (Nat.succ k)) => @N1.sum_ind (E i k)
            (LT i k)
            (fun (_ : N1.Sum (E i k) (LT i k)) => P i)
            (split_le i k (lt_succ_le i k h))
            (fun (e : E i k) => N1.eq_ind Nat k (fun (t : Nat) (_ : N1.Eq Nat k t) => P t)
              (step k ih) i (sym i k e))
            (fun (l : LT i k) => ih i l)));
    table n
        (@N1.Sig.mk Nat
          (fun (g : Nat) => E (Nat.succ (add g n)) (Nat.succ n)) 0
          (@N1.Eq.refl Nat (Nat.succ (add 0 n))))

def Least : (Nat -> Type 0) -> Nat -> Type 0 :=
  fun P n =>
    N1.Sig Nat
        (fun (i : Nat) => N1.Pair (LE i n)
          (N1.Pair (P i) ((j : Nat) -> LT j i -> Not0 (P j))))

def Missing : (Nat -> Type 0) -> Nat -> Type 0 :=
  fun P n => (i : Nat) -> LE i n -> Not0 (P i)

def Scan : (Nat -> Type 0) -> Nat -> Type 0 :=
  fun P n => N1.Sum (Least P n) (Missing P n)

-- [PROVED | CertMLTT | U(1)] bounded_minimum
def bounded_minimum :
    (P : Nat -> Type 0) ->
    ((i : Nat) -> Dec (P i)) ->
    (n : Nat) ->
    Scan P n :=
  fun P dec n =>
    N1.nat_ind (fun (k : Nat) => Scan P k) n
        (@N1.sum_ind (P 0) (Not0 (P 0))
          (fun (_ : N1.Sum (P 0) (Not0 (P 0))) => Scan P 0) (dec 0)
          (fun (hit : P 0) => @N1.Sum.inl (Least P 0) (Missing P 0)
            (@N1.Sig.mk Nat
              (fun (i : Nat) => N1.Pair (LE i 0)
                (N1.Pair (P i) ((j : Nat) -> LT j i -> Not0 (P j)))) 0
              (@N1.Sig.mk (LE 0 0)
                (fun (_ : LE 0 0) => N1.Pair (P 0)
                  ((j : Nat) -> LT j 0 -> Not0 (P j)))
                (le_refl 0)
                (@N1.Sig.mk (P 0)
                  (fun (_ : P 0) => (j : Nat) -> LT j 0 -> Not0 (P j))
                  hit
                  (fun (j : Nat) (l : LT j 0)
                    (_ : P j) => lt_zero j l)))))
          (fun (miss : Not0 (P 0)) => @N1.Sum.inr (Least P 0)
            (Missing P 0)
            (fun (i : Nat) (h : LE i 0) (p : P i) => @N1.sum_ind
              (E i 0) (LT i 0)
              (fun (_ : N1.Sum (E i 0) (LT i 0)) => N1.Empty)
              (split_le i 0 h)
              (fun (e : E i 0) => miss
                (N1.eq_ind Nat i (fun (t : Nat) (_ : N1.Eq Nat i t) => P t) p 0 e))
              (fun (l : LT i 0) => lt_zero i l))))
        (fun (k : Nat) (ih : (fun (k1 : Nat) => Scan P k1) k) => @N1.sum_ind
          (Least P k) (Missing P k)
          (fun
            (_ : N1.Sum (Least P k) (Missing P k)) =>
            Scan P (Nat.succ k)) ih
          (fun (hit : Least P k) => @N1.Sum.inl (Least P (Nat.succ k))
            (Missing P (Nat.succ k))
            (@N1.Sig.mk Nat
              (fun (i : Nat) => N1.Pair (LE i (Nat.succ k))
                (N1.Pair (P i) ((j : Nat) -> LT j i -> Not0 (P j))))
              (N1.fst hit)
              (@N1.Sig.mk (LE (N1.fst hit) (Nat.succ k))
                (fun (_ : LE (N1.fst hit) (Nat.succ k)) => N1.Pair (P (N1.fst hit))
                  ((j : Nat) -> LT j (N1.fst hit) -> Not0 (P j)))
                (le_step (N1.fst hit) k (N1.fst (N1.snd hit))) (N1.snd (N1.snd hit)))))
          (fun (miss : Missing P k) => @N1.sum_ind (P (Nat.succ k))
            (Not0 (P (Nat.succ k)))
            (fun
              (_ : N1.Sum (P (Nat.succ k)) (Not0 (P (Nat.succ k)))) =>
              Scan P (Nat.succ k)) (dec (Nat.succ k))
            (fun (p : P (Nat.succ k)) => @N1.Sum.inl (Least P (Nat.succ k))
              (Missing P (Nat.succ k))
              (@N1.Sig.mk Nat
                (fun (i : Nat) => N1.Pair (LE i (Nat.succ k))
                  (N1.Pair (P i) ((j : Nat) -> LT j i -> Not0 (P j))))
                (Nat.succ k)
                (@N1.Sig.mk (LE (Nat.succ k) (Nat.succ k))
                  (fun (_ : LE (Nat.succ k) (Nat.succ k)) => N1.Pair (P (Nat.succ k))
                    ((j : Nat) -> LT j (Nat.succ k) -> Not0 (P j)))
                  (le_refl (Nat.succ k))
                  (@N1.Sig.mk (P (Nat.succ k))
                    (fun (_ : P (Nat.succ k)) => (j : Nat) -> LT j
                      (Nat.succ k) -> Not0 (P j)) p
                    (fun (i : Nat) (l : LT i (Nat.succ k)) => miss i
                      (lt_succ_le i k l))))))
            (fun (np : Not0 (P (Nat.succ k))) => @N1.Sum.inr
              (Least P (Nat.succ k)) (Missing P (Nat.succ k))
              (fun (i : Nat) (h : LE i (Nat.succ k)) (p : P i) => @N1.sum_ind
                (E i (Nat.succ k)) (LT i (Nat.succ k))
                (fun
                  (_ : N1.Sum (E i (Nat.succ k)) (LT i (Nat.succ k)))
                  => N1.Empty) (split_le i (Nat.succ k) h)
                (fun (e : E i (Nat.succ k)) => np
                  (N1.eq_ind Nat i (fun (t : Nat) (_ : N1.Eq Nat i t) => P t) p (Nat.succ k) e))
                (fun (l : LT i (Nat.succ k)) => miss i
                  (lt_succ_le i k l) p)))))

def bounded_minimum_staged := N1.atStage 8 bounded_minimum

-- [PROVED | CertMLTT | U(0)] nat_dec
def nat_dec : (a : Nat) -> (b : Nat) -> Dec (E a b) :=
  fun a =>
    N1.nat_ind (fun (k : Nat) => (b : Nat) -> Dec (E k b)) a
        (fun (b : Nat) => N1.nat_ind (fun (j : Nat) => Dec (E 0 j)) b
          (@N1.Sum.inl (E 0 0) (Not0 (E 0 0))
            (@N1.Eq.refl Nat 0))
          (fun (j : Nat)
            (_ : (fun (j1 : Nat) => Dec (E 0 j1)) j) => @N1.Sum.inr
            (E 0 (Nat.succ j))
            (Not0 (E 0 (Nat.succ j)))
            (zero_ne_succ j)))
        (fun (k : Nat)
          (ih : (fun (k1 : Nat) => (b : Nat) -> Dec (E k1 b)) k)
          (b : Nat) => N1.nat_ind
          (fun (j : Nat) => Dec (E (Nat.succ k) j)) b
          (@N1.Sum.inr (E (Nat.succ k) 0)
            (Not0 (E (Nat.succ k) 0))
            (fun (e : E (Nat.succ k) 0) => zero_ne_succ k
              (sym (Nat.succ k) 0 e)))
          (fun (j : Nat)
            (_ : (fun (j1 : Nat) => Dec (E (Nat.succ k) j1)) j) =>
            @N1.sum_ind (E k j) (Not0 (E k j))
            (fun
              (_ : N1.Sum (E k j) (Not0 (E k j)))
              => Dec (E (Nat.succ k) (Nat.succ j))) (ih j)
            (fun (e : E k j) => @N1.Sum.inl
              (E (Nat.succ k) (Nat.succ j))
              (Not0 (E (Nat.succ k) (Nat.succ j)))
              (cong (fun (t : Nat) => Nat.succ t) k j e))
            (fun (ne : Not0 (E k j)) => @N1.Sum.inr
              (E (Nat.succ k) (Nat.succ j))
              (Not0 (E (Nat.succ k) (Nat.succ j)))
              (fun (e : E (Nat.succ k) (Nat.succ j)) => ne
                (succ_inj_sym k j e)))))

def nat_dec_staged := N1.atStage 8 nat_dec

def quotient_bound :
    (d : Nat) ->
    (n : Nat) ->
    (q : Nat) ->
    E (mul q (Nat.succ d)) n ->
    LE q n :=
  fun d n q h =>
    ⟨mul q d,
      trans (add (mul q d) q)
          (add q (mul q d)) n
          (add_comm (mul q d) q)
          (trans (add q (mul q d))
            (mul q (Nat.succ d)) n
            (sym (mul q (Nat.succ d))
              (add q (mul q d)) (mul_succ_r q d))
            h)⟩

-- [PROVED | CertMLTT | U(0)] dec_divides
def dec_divides : (d : Nat) -> (n : Nat) -> Dec (Divides d n) :=
  fun d n =>
    N1.nat_ind (fun (k : Nat) => Dec (Divides k n)) d
        (@N1.sum_ind (E 0 n) (Not0 (E 0 n))
          (fun
            (_ : N1.Sum (E 0 n) (Not0 (E 0 n))) =>
            Dec (Divides 0 n)) (nat_dec 0 n)
          (fun (e : E 0 n) => @N1.Sum.inl (Divides 0 n)
            (Not0 (Divides 0 n))
            (@N1.Sig.mk Nat (fun (q : Nat) => N1.Eq Nat (mul q 0) n) 0 e))
          (fun (ne : Not0 (E 0 n)) => @N1.Sum.inr
            (Divides 0 n) (Not0 (Divides 0 n))
            (fun (h : Divides 0 n) => ne
              (trans 0 (mul (N1.fst h) 0) n
                (sym (mul (N1.fst h) 0) 0
                  (mul_zero_r (N1.fst h))) (N1.snd h)))))
        (fun (k : Nat)
          (_ : (fun (k1 : Nat) => Dec (Divides k1 n)) k) => @N1.sum_ind
          (Least
            (fun (q : Nat) => E (mul q (Nat.succ k)) n) n)
          (Missing
            (fun (q : Nat) => E (mul q (Nat.succ k)) n) n)
          (fun
            (_ : N1.Sum
              (Least
                (fun (q : Nat) => E (mul q (Nat.succ k)) n) n)
              (Missing
                (fun (q : Nat) => E (mul q (Nat.succ k)) n) n)) =>
            Dec (Divides (Nat.succ k) n))
          (bounded_minimum
            (fun (q : Nat) => E (mul q (Nat.succ k)) n)
            (fun (q : Nat) => nat_dec (mul q (Nat.succ k)) n) n)
          (fun
            (hit : Least
              (fun (q : Nat) => E (mul q (Nat.succ k)) n) n) =>
            @N1.Sum.inl (Divides (Nat.succ k) n)
            (Not0 (Divides (Nat.succ k) n))
            (@N1.Sig.mk Nat (fun (q : Nat) => N1.Eq Nat (mul q (Nat.succ k)) n)
              (N1.fst hit) (N1.fst (N1.snd (N1.snd hit)))))
          (fun
            (miss : Missing
              (fun (q : Nat) => E (mul q (Nat.succ k)) n) n) =>
            @N1.Sum.inr (Divides (Nat.succ k) n)
            (Not0 (Divides (Nat.succ k) n))
            (fun (h : Divides (Nat.succ k) n) => miss (N1.fst h)
              (quotient_bound k n (N1.fst h) (N1.snd h)) (N1.snd h))))

def dec_divides_staged := N1.atStage 8 dec_divides

def two_more : Nat -> Nat :=
  fun k => Nat.succ (Nat.succ k)

def divisor_bound :
    (d : Nat) ->
    (k : Nat) ->
    Divides d (Nat.succ k) ->
    LE d (Nat.succ k) :=
  fun d k h =>
    (N1.nat_ind
          (fun (q : Nat) => E (mul q d)
            (Nat.succ k) -> LE d (Nat.succ k)) (N1.fst h)
          (fun (e : E (mul 0 d) (Nat.succ k)) => N1.empty_elim
            (LE d (Nat.succ k)) (zero_ne_succ k e))
          (fun (q : Nat)
            (_ :
              (fun (q1 : Nat) => E (mul q1 d)
                (Nat.succ k) -> LE d (Nat.succ k)) q)
            (e : E (mul (Nat.succ q) d) (Nat.succ k)) => @N1.Sig.mk Nat
            (fun (k1 : Nat) => N1.Eq Nat (add k1 d) (Nat.succ k))
            (mul q d)
            (trans (add (mul q d) d)
              (add d (mul q d)) (Nat.succ k)
              (add_comm (mul q d) d) e))) (N1.snd h)

def lt_unshift :
    (i : Nat) ->
    (j : Nat) ->
    LT (Nat.succ i) (Nat.succ j) ->
    LT i j :=
  fun i j h =>
    let g := (N1.fst h);
    ⟨g,
      trans (Nat.succ (add g i))
          (add g (Nat.succ i)) j
          (sym (add g (Nat.succ i))
            (Nat.succ (add g i)) (add_succ_r g i))
          (succ_inj_sym (add g (Nat.succ i)) j (N1.snd h))⟩

-- The least divisor among 2, 3, ..., n must be prime. A proper nonunit
-- divisor of it would divide n by transitivity and would occur earlier.
def least_prime :
    (k : Nat) ->
    (i : Nat) ->
    Divides (two_more i) (two_more k) ->
    ((j : Nat) -> LT j i -> Not0
          (Divides (two_more j) (two_more k))) ->
    PrimeWitness (two_more i) :=
  fun k i hit earlier =>
    let p := (two_more i);
    ⟨⟨i, add_comm i two_nat⟩,
      fun d =>
        N1.nat_ind
            (fun (t : Nat) => Divides t p -> N1.Sum
              (E t one_nat) (E t p)) d
            (fun (h : Divides 0 p) => N1.empty_elim
              (N1.Sum (E 0 one_nat) (E 0 p))
              (zero_ne_succ (Nat.succ i)
                (trans 0 (mul (N1.fst h) 0) p
                  (sym (mul (N1.fst h) 0) 0
                    (mul_zero_r (N1.fst h))) (N1.snd h))))
            (fun (t : Nat)
              (_ :
                (fun (t1 : Nat) => Divides t1 p -> N1.Sum
                  (E t1 one_nat) (E t1 p)) t) =>
              N1.nat_ind
              (fun (j : Nat) => Divides (Nat.succ j) p -> N1.Sum
                (E (Nat.succ j) one_nat)
                (E (Nat.succ j) p)) t
              (fun (_ : Divides 1 p) => @N1.Sum.inl
                (E 1 one_nat) (E 1 p)
                (@N1.Eq.refl Nat 1))
              (fun (j : Nat)
                (_ :
                  (fun (j1 : Nat) => Divides (Nat.succ j1) p -> N1.Sum
                    (E (Nat.succ j1) one_nat)
                    (E (Nat.succ j1) p)) j)
                (h : Divides (Nat.succ (Nat.succ j)) p) => @N1.sum_ind
                (E (two_more j) p)
                (LT (two_more j) p)
                (fun
                  (_ : N1.Sum (E (two_more j) p)
                    (LT (two_more j) p)) => N1.Sum
                  (E (two_more j) one_nat)
                  (E (two_more j) p))
                (split_le (two_more j) p
                  (divisor_bound (two_more j) (Nat.succ i) h))
                (fun (eq : E (two_more j) p) => @N1.Sum.inr
                  (E (two_more j) one_nat)
                  (E (two_more j) p) eq)
                (fun (smaller : LT (two_more j) p) => N1.empty_elim
                  ((fun
                      (_ : N1.Sum (E (two_more j) p)
                        (LT (two_more j) p)) => N1.Sum
                      (E (two_more j) one_nat)
                      (E (two_more j) p))
                    (@N1.Sum.inr (E (two_more j) p)
                      (LT (two_more j) p) smaller))
                  (earlier j
                    (lt_unshift j i
                      (lt_unshift (Nat.succ j) (Nat.succ i) smaller))
                    (div_trans (two_more j) p
                      (two_more k) h hit)))))⟩

-- [PROVED | CertMLTT | U(0)] exists_prime_divisor
def exists_prime_divisor :
    (k : Nat) ->
    N1.Sig Nat
        (fun (p : Nat) => N1.Pair (PrimeWitness p)
          (Divides p (two_more k))) :=
  fun k =>
    let n := (two_more k);
    @N1.sum_ind
        (Least
          (fun (i : Nat) => Divides (two_more i) n) k)
        (Missing
          (fun (i : Nat) => Divides (two_more i) n) k)
        (fun
          (_ : N1.Sum
            (Least
              (fun (i : Nat) => Divides (two_more i) n) k)
            (Missing
              (fun (i : Nat) => Divides (two_more i) n) k)) => N1.Sig
          Nat (fun (p : Nat) => N1.Pair (PrimeWitness p) (Divides p n)))
        (bounded_minimum
          (fun (i : Nat) => Divides (two_more i) n)
          (fun (i : Nat) => dec_divides (two_more i) n) k)
        (fun
          (hit : Least
            (fun (i : Nat) => Divides (two_more i) n) k) => let i :=
          (N1.fst hit); let cert := (N1.snd (N1.snd hit)); @N1.Sig.mk Nat
          (fun (p : Nat) => N1.Pair (PrimeWitness p) (Divides p n))
          (two_more i)
          (@N1.Sig.mk (PrimeWitness (two_more i))
            (fun
              (_ : PrimeWitness (two_more i)) => Divides
              (two_more i) n)
            (least_prime k i (N1.fst cert) (N1.snd cert)) (N1.fst cert)))
        (fun
          (miss : Missing
            (fun (i : Nat) => Divides (two_more i) n) k) =>
          N1.empty_elim
          ((fun
              (_ : N1.Sum
                (Least
                  (fun (i : Nat) => Divides (two_more i) n) k)
                (Missing
                  (fun (i : Nat) => Divides (two_more i) n) k)) =>
              N1.Sig Nat
              (fun (p : Nat) => N1.Pair (PrimeWitness p) (Divides p n)))
            (@N1.Sum.inr
              (Least
                (fun (i : Nat) => Divides (two_more i) n) k)
              (Missing
                (fun (i : Nat) => Divides (two_more i) n) k) miss))
          (miss k (le_refl k) (div_refl n)))

def exists_prime_divisor_staged := N1.atStage 8 exists_prime_divisor

-- A length-indexed sequence is built by adjoining a head to a shorter tail.
def Vec : Nat -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n N1.Unit
        (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)

def partial_prod : (n : Nat) -> Vec n -> Nat :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => Vec k -> Nat) n
        (fun (_ : Vec 0) => one_nat)
        (fun (k : Nat) (prod : (fun (k1 : Nat) => Vec k1 -> Nat) k)
          (v : Vec (Nat.succ k)) => mul (prod (N1.snd v)) (N1.fst v))

def AllPrime : (n : Nat) -> Vec n -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => Vec k -> Type 0) n
        (fun (_ : Vec 0) => N1.Unit)
        (fun (k : Nat) (all : (fun (k1 : Nat) => Vec k1 -> Type 0) k)
          (v : Vec (Nat.succ k)) => N1.Pair (PrimeWitness (N1.fst v))
          (all (N1.snd v)))

def Factorization : Nat -> Type 0 :=
  fun n =>
    N1.Sig Nat
        (fun (l : Nat) => N1.Sig (Vec l)
          (fun (v : Vec l) => N1.Pair (AllPrime l v)
            (E (partial_prod l v) n)))

def nonzero : Nat -> Type 0 :=
  fun n => Not0 (E n 0)

def gt_shape :
    (p : Nat) ->
    GtOne p ->
    N1.Sig Nat (fun (w : Nat) => E p (two_more w)) :=
  fun p h =>
    let w := (N1.fst h);
    ⟨w,
      trans p (add w two_nat)
          (two_more w)
          (sym (add w two_nat) p (N1.snd h))
          (add_comm w two_nat)⟩

def quotient_strict :
    (u : Nat) ->
    (w : Nat) ->
    (n : Nat) ->
    E (mul (Nat.succ u) (two_more w)) n ->
    LT (Nat.succ u) n :=
  fun u w n h =>
    let q := (Nat.succ u);
    let m := (mul q (Nat.succ w));
    ⟨add w (mul u (Nat.succ w)),
      trans (add m q) (add q m) n
          (add_comm m q)
          (trans (add q m)
            (mul q (two_more w)) n
            (sym (mul q (two_more w))
              (add q m) (mul_succ_r q (Nat.succ w))) h)⟩

def reduce_factor :
    (n : Nat) ->
    (p : Nat) ->
    (q : Nat) ->
    PrimeWitness p ->
    E (mul q p) (two_more n) ->
    ((i : Nat) -> LT i
          (two_more n) -> nonzero i ->
          Factorization i) ->
    Factorization (two_more n) :=
  fun n p q prime =>
    let N := (two_more n);
    N1.nat_ind
        (fun (t : Nat) => E (mul t p) N ->
          ((i : Nat) -> LT i N -> nonzero i ->
            Factorization i) -> Factorization N) q
        (fun (h : E (mul 0 p) N)
          (_ :
            (i : Nat) -> LT i N -> nonzero i ->
            Factorization i) => N1.empty_elim (Factorization N)
          (zero_ne_succ (Nat.succ n) h))
        (fun (u : Nat)
          (_ :
            (fun (t : Nat) => E (mul t p) N ->
              ((i : Nat) -> LT i N -> nonzero i ->
                Factorization i) -> Factorization N) u)
          (h : E (mul (Nat.succ u) p) N)
          (smaller :
            (i : Nat) -> LT i N -> nonzero i ->
            Factorization i) => let q1 := (Nat.succ u); let shape :=
          (gt_shape p (N1.fst prime)); let w := (N1.fst shape); let small :=
          (quotient_strict u w N
            (N1.eq_ind Nat p
              (fun (t : Nat) (_ : N1.Eq Nat p t) => E (mul q1 t) N) h
              (two_more w) (N1.snd shape))); let f :=
          (smaller q1 small
            (fun (e : E q1 0) => zero_ne_succ u
              (sym q1 0 e))); let l := (N1.fst f); let v :=
          (N1.fst (N1.snd f)); let cert := (N1.snd (N1.snd f)); @N1.Sig.mk Nat
          (fun (l1 : Nat) => N1.Sig (Vec l1)
            (fun (v1 : Vec l1) => N1.Pair (AllPrime l1 v1)
              (E (partial_prod l1 v1) N))) (Nat.succ l)
          (@N1.Sig.mk (Vec (Nat.succ l))
            (fun (v1 : Vec (Nat.succ l)) => N1.Pair
              (AllPrime (Nat.succ l) v1)
              (E (partial_prod (Nat.succ l) v1) N))
            (@N1.Sig.mk Nat
              (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v)
            (@N1.Sig.mk
              (AllPrime (Nat.succ l)
                (@N1.Sig.mk Nat
                  (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                    (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v))
              (fun
                (_ : AllPrime (Nat.succ l)
                  (@N1.Sig.mk Nat
                    (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                      (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v)) =>
                E
                (partial_prod (Nat.succ l)
                  (@N1.Sig.mk Nat
                    (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                      (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v)) N)
              (@N1.Sig.mk
                (PrimeWitness
                  (N1.fst
                    (@N1.Sig.mk Nat
                      (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                        (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v)))
                (fun
                  (_ : PrimeWitness
                    (N1.fst
                      (@N1.Sig.mk Nat
                        (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                          (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v))) =>
                  (N1.nat_ind (fun (k : Nat) => Vec k -> Type 0) l
                    (fun (_ : Vec 0) => N1.Unit)
                    (fun (k : Nat) (all : (fun (k1 : Nat) => Vec k1 -> Type 0) k)
                      (v1 : Vec (Nat.succ k)) => N1.Pair
                      (PrimeWitness (N1.fst v1)) (all (N1.snd v1))))
                  (N1.snd
                    (@N1.Sig.mk Nat
                      (fun (_ : Nat) => N1.nat_ind (fun (_ : Nat) => Type 0) l N1.Unit
                        (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair Nat V)) p v))) prime
                (N1.fst cert))
              (trans (mul (partial_prod l v) p)
                (mul q1 p) N
                (cong (fun (t : Nat) => mul t p)
                  (partial_prod l v) q1 (N1.snd cert)) h))))

-- [PROVED | CertMLTT | U(0)] factor_nonzero
def factor_nonzero : (n : Nat) -> nonzero n -> Factorization n :=
  strong_ind
      (fun (n : Nat) => nonzero n -> Factorization n)
      (fun (n : Nat) => N1.nat_ind
        (fun (t : Nat) =>
          ((i : Nat) -> LT i t -> nonzero i ->
            Factorization i) -> nonzero t ->
          Factorization t) n
        (fun
          (_ :
            (i : Nat) -> LT i 0 -> nonzero i ->
            Factorization i) (nz : nonzero 0) => N1.empty_elim
          (Factorization 0) (nz (@N1.Eq.refl Nat 0)))
        (fun (k : Nat)
          (_ :
            (fun (t : Nat) =>
              ((i : Nat) -> LT i t -> nonzero i ->
                Factorization i) -> nonzero t ->
              Factorization t) k) => N1.nat_ind
          (fun (j : Nat) =>
            ((i : Nat) -> LT i
              (Nat.succ j) -> nonzero i -> Factorization i) ->
            nonzero (Nat.succ j) -> Factorization (Nat.succ j)) k
          (fun
            (_ :
              (i : Nat) -> LT i 1 -> nonzero i ->
              Factorization i) (_ : nonzero 1) => @N1.Sig.mk Nat
            (fun (l : Nat) => N1.Sig (Vec l)
              (fun (v : Vec l) => N1.Pair (AllPrime l v)
                (E (partial_prod l v) 1))) 0
            (@N1.Sig.mk (Vec 0)
              (fun (v : Vec 0) => N1.Pair (AllPrime 0 v)
                (E (partial_prod 0 v) 1)) N1.Unit.tt
              (@N1.Sig.mk (AllPrime 0 N1.Unit.tt)
                (fun (_ : AllPrime 0 N1.Unit.tt) => E
                  (partial_prod 0 N1.Unit.tt) 1) N1.Unit.tt
                (@N1.Eq.refl Nat (partial_prod 0 N1.Unit.tt)))))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) =>
                ((i : Nat) -> LT i
                  (Nat.succ j1) -> nonzero i -> Factorization i) ->
                nonzero (Nat.succ j1) -> Factorization (Nat.succ j1))
              j)
            (smaller : (i : Nat) -> LT i
              (Nat.succ (Nat.succ j)) -> nonzero i -> Factorization i)
            (_ : nonzero (Nat.succ (Nat.succ j))) => let pd :=
            (exists_prime_divisor j); let divides :=
            (N1.snd (N1.snd pd)); reduce_factor j (N1.fst pd) (N1.fst divides)
            (N1.fst (N1.snd pd)) (N1.snd divides) smaller)))

def factor_nonzero_staged := N1.atStage 8 factor_nonzero

-- [PROVED | CertMLTT | U(0)] fta_existence
def fta_existence : (k : Nat) -> Factorization (Nat.succ k) :=
  fun k =>
    factor_nonzero (Nat.succ k)
        (fun (e : E (Nat.succ k) 0) => zero_ne_succ k
          (sym (Nat.succ k) 0 e))

def fta_existence_staged := N1.atStage 8 fta_existence

-- Subtract equal blocks of d from both sides of q*d = v*d + g.
def sum_zero_right :
    (x : Nat) ->
    (g : Nat) ->
    E (add x g) 0 ->
    E g 0 :=
  fun x g =>
    N1.nat_ind
        (fun (k : Nat) => E (add k g) 0 -> E g 0) x
        (fun (h : E (add 0 g) 0) => h)
        (fun (k : Nat)
          (_ :
            (fun (k1 : Nat) => E
              (add k1 g) 0 -> E g 0) k)
          (h : E (add (Nat.succ k) g) 0) => N1.empty_elim
          (E g 0)
          (zero_ne_succ (add k g)
            (sym (Nat.succ (add k g)) 0 h)))

def cancel_blocks :
    (d : Nat) ->
    (g : Nat) ->
    (v : Nat) ->
    (q : Nat) ->
    E (mul q d)
        (add (mul v d) g) ->
    Divides d g :=
  fun d g v =>
    N1.nat_ind
        (fun (j : Nat) => (q : Nat) -> E (mul q d)
          (add (mul j d) g) -> Divides d g) v
        (fun (q : Nat)
          (h : E (mul q d)
            (add (mul 0 d) g)) => @N1.Sig.mk Nat
          (fun (q1 : Nat) => N1.Eq Nat (mul q1 d) g) q h)
        (fun (j : Nat)
          (ih :
            (fun (j1 : Nat) => (q : Nat) -> E (mul q d)
              (add (mul j1 d) g) -> Divides d g) j)
          (q : Nat) => N1.nat_ind
          (fun (k : Nat) => E (mul k d)
            (add (mul (Nat.succ j) d) g) -> Divides
            d g) q
          (fun
            (h : E (mul 0 d)
              (add (mul (Nat.succ j) d) g)) => let gz :=
            (sum_zero_right (mul (Nat.succ j) d) g
              (sym 0
                (add (mul (Nat.succ j) d) g) h)); @N1.Sig.mk Nat
            (fun (q1 : Nat) => N1.Eq Nat (mul q1 d) g) 0 (sym g 0 gz))
          (fun (k : Nat)
            (_ :
              (fun (k1 : Nat) => E (mul k1 d)
                (add (mul (Nat.succ j) d) g) ->
                Divides d g) k)
            (h : E (mul (Nat.succ k) d)
              (add (mul (Nat.succ j) d) g)) => ih k
            (add_cancel_l d (mul k d)
              (add (mul j d) g)
              (trans (mul (Nat.succ k) d)
                (add (mul (Nat.succ j) d) g)
                (add d (add (mul j d) g)) h
                (add_assoc d (mul j d) g)))))

def div_difference :
    (d : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    (g : Nat) ->
    Divides d x ->
    Divides d y ->
    E x (add y g) ->
    Divides d g :=
  fun d x y g dx dy h =>
    let q := (N1.fst dx);
    let v := (N1.fst dy);
    cancel_blocks d g v q
        (trans (mul q d) x
          (add (mul v d) g) (N1.snd dx)
          (trans x (add y g)
            (add (mul v d) g) h
            (cong (fun (t : Nat) => add t g) y
              (mul v d)
              (sym (mul v d) y (N1.snd dy)))))

def div_sum :
    (d : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    Divides d x ->
    Divides d y ->
    Divides d (add x y) :=
  fun d x y dx dy =>
    let q := (N1.fst dx);
    let v := (N1.fst dy);
    ⟨add q v,
      trans (mul (add q v) d)
          (add (mul q d) (mul v d))
          (add x y) (mul_dist_l q v d)
          (trans
            (add (mul q d) (mul v d))
            (add x (mul v d)) (add x y)
            (cong
              (fun (t : Nat) => add t (mul v d))
              (mul q d) x (N1.snd dx))
            (cong (fun (t : Nat) => add x t)
              (mul v d) y (N1.snd dy)))⟩

def div_scale :
    (d : Nat) ->
    (x : Nat) ->
    (c : Nat) ->
    Divides d x ->
    Divides d (mul c x) :=
  fun d x c h =>
    div_trans d x (mul c x) h
        (@N1.Sig.mk Nat
          (fun (q : Nat) => N1.Eq Nat (mul q x) (mul c x)) c
          (@N1.Eq.refl Nat (mul c x)))

def div_rewrite :
    (d : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    E x y ->
    Divides d x ->
    Divides d y :=
  fun d x y e h =>
    ⟨N1.fst h, trans (mul (N1.fst h) d) x y (N1.snd h) e⟩

-- [PROVED | CertMLTT | U(0)] mul_dist_r
def mul_dist_r :
    (c : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    E (mul c (add x y))
        (add (mul c x) (mul c y)) :=
  fun c x y =>
    trans (mul c (add x y))
        (mul (add x y) c)
        (add (mul c x) (mul c y))
        (mul_comm c (add x y))
        (trans (mul (add x y) c)
          (add (mul x c) (mul y c))
          (add (mul c x) (mul c y))
          (mul_dist_l x y c)
          (trans
            (add (mul x c) (mul y c))
            (add (mul c x) (mul y c))
            (add (mul c x) (mul c y))
            (cong
              (fun (t : Nat) => add t (mul y c))
              (mul x c) (mul c x) (mul_comm x c))
            (cong
              (fun (t : Nat) => add (mul c x) t)
              (mul y c) (mul c y) (mul_comm y c))))

def mul_dist_r_staged := N1.atStage 8 mul_dist_r

def Bezout : Nat -> Nat -> Nat -> Type 0 :=
  fun a b g =>
    N1.Sig Nat
        (fun (u : Nat) => N1.Sig Nat
          (fun (v : Nat) => N1.Sum
            (E (mul u a)
              (add (mul v b) g))
            (E (mul v b)
              (add (mul u a) g))))

def Common : Nat -> Nat -> Nat -> Type 0 :=
  fun a b g => N1.Pair (Divides g a) (Divides g b)

def Greatest : Nat -> Nat -> Nat -> Type 0 :=
  fun a b g => (d : Nat) -> Common a b d -> Divides d g

def GCD : Nat -> Nat -> Type 0 :=
  fun a b =>
    N1.Sig Nat
        (fun (g : Nat) => N1.Pair (Common a b g)
          (N1.Pair (Greatest a b g) (Bezout a b g)))

def greatest_from_bezout :
    (a : Nat) ->
    (b : Nat) ->
    (g : Nat) ->
    Bezout a b g ->
    Greatest a b g :=
  fun a b g bez d h =>
    let u := (N1.fst bez);
    let v := (N1.fst (N1.snd bez));
    let x := (mul u a);
    let y := (mul v b);
    let dx := (div_scale d a u (N1.fst h));
    let dy := (div_scale d b v (N1.snd h));
    @N1.sum_ind
        (E (mul (N1.fst bez) a)
          (add (mul (N1.fst (N1.snd bez)) b) g))
        (E (mul (N1.fst (N1.snd bez)) b)
          (add (mul (N1.fst bez) a) g))
        (fun
          (_ : N1.Sum
            (E (mul (N1.fst bez) a)
              (add (mul (N1.fst (N1.snd bez)) b) g))
            (E (mul (N1.fst (N1.snd bez)) b)
              (add (mul (N1.fst bez) a) g))) =>
          Divides d g) (N1.snd (N1.snd bez))
        (fun
          (e : E (mul (N1.fst bez) a)
            (add (mul (N1.fst (N1.snd bez)) b) g)) =>
          div_difference d x y g dx dy e)
        (fun
          (e : E (mul (N1.fst (N1.snd bez)) b)
            (add (mul (N1.fst bez) a) g)) =>
          div_difference d y x g dy dx e)

-- If X = c+x and Y = c+y, then x = y+g gives X = Y+g.
def translate_difference :
    (c : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    (X : Nat) ->
    (Y : Nat) ->
    (g : Nat) ->
    E X (add c x) ->
    E Y (add c y) ->
    E x (add y g) ->
    E X (add Y g) :=
  fun c x y X Y g hx hy h =>
    trans X (add c x) (add Y g) hx
        (trans (add c x)
          (add c (add y g)) (add Y g)
          (cong (fun (t : Nat) => add c t) x
            (add y g) h)
          (trans (add c (add y g))
            (add (add c y) g) (add Y g)
            (sym (add (add c y) g)
              (add c (add y g)) (add_assoc c y g))
            (cong (fun (t : Nat) => add t g)
              (add c y) Y (sym Y (add c y) hy))))

def bezout_lift :
    (a : Nat) ->
    (b : Nat) ->
    (q : Nat) ->
    (r : Nat) ->
    (g : Nat) ->
    E a (add (mul q b) r) ->
    Bezout b r g ->
    Bezout a b g :=
  fun a b q r g h bez =>
    let u := (N1.fst bez);
    let v := (N1.fst (N1.snd bez));
    let coef := (add (mul v q) u);
    let c := (mul (mul v q) b);
    let x := (mul u b);
    let y := (mul v r);
    let X := (mul coef b);
    let Y := (mul v a);
    let hx := (mul_dist_l (mul v q) u b);
    let hy :=
        (trans Y
          (mul v (add (mul q b) r))
          (add c y)
          (cong (fun (t : Nat) => mul v t) a
            (add (mul q b) r) h)
          (trans
            (mul v (add (mul q b) r))
            (add (mul v (mul q b)) y)
            (add c y) (mul_dist_r v (mul q b) r)
            (cong (fun (t : Nat) => add t y)
              (mul v (mul q b)) c
              (sym c (mul v (mul q b))
                (mul_assoc v q b)))));
    ⟨v,
      ⟨coef,
        @N1.sum_ind
            (E (mul (N1.fst bez) b)
              (add (mul (N1.fst (N1.snd bez)) r) g))
            (E (mul (N1.fst (N1.snd bez)) r)
              (add (mul (N1.fst bez) b) g))
            (fun
              (_ : N1.Sum
                (E (mul (N1.fst bez) b)
                  (add (mul (N1.fst (N1.snd bez)) r) g))
                (E (mul (N1.fst (N1.snd bez)) r)
                  (add (mul (N1.fst bez) b) g))) => N1.Sum
              (E Y (add X g))
              (E X (add Y g))) (N1.snd (N1.snd bez))
            (fun
              (e : E (mul (N1.fst bez) b)
                (add (mul (N1.fst (N1.snd bez)) r) g)) => @N1.Sum.inr
              (E Y (add X g))
              (E X (add Y g))
              (translate_difference c x y X Y g hx hy e))
            (fun
              (e : E (mul (N1.fst (N1.snd bez)) r)
                (add (mul (N1.fst bez) b) g)) => @N1.Sum.inl
              (E Y (add X g))
              (E X (add Y g))
              (translate_difference c y x Y X g hy hx e))⟩⟩

def gcd_step :
    (a : Nat) ->
    (d : Nat) ->
    ((r : Nat) -> LT r (Nat.succ d) -> (t : Nat) -> GCD t r) ->
    GCD a (Nat.succ d) :=
  fun a d v_rec =>
    let b := (Nat.succ d);
    let div := (euclid_div a d);
    let q := (N1.fst div);
    let r := (N1.fst (N1.snd div));
    let gap := (N1.fst (N1.snd (N1.snd div)));
    let h := (N1.fst (N1.snd (N1.snd (N1.snd div))));
    let bound := (N1.snd (N1.snd (N1.snd (N1.snd div))));
    let l :=
        (trans (add gap r) (add r gap) d
          (add_comm gap r) bound);
    let sub :=
        (v_rec r
          (@N1.Sig.mk Nat
            (fun (g : Nat) => E (Nat.succ (add g r)) (Nat.succ d)) gap
            (cong (fun (t : Nat) => Nat.succ t) (add gap r) d l)) b);
    let g := (N1.fst sub);
    let common := (N1.fst (N1.snd sub));
    let gb := (N1.fst common);
    let gr := (N1.snd common);
    let bez := (bezout_lift a b q r g h (N1.snd (N1.snd (N1.snd sub))));
    ⟨g,
      ⟨⟨div_rewrite g (add (mul q b) r) a
          (sym a (add (mul q b) r) h)
          (div_sum g (mul q b) r
            (div_scale g b q gb) gr),
          gb⟩,
        ⟨greatest_from_bezout a b g bez, bez⟩⟩⟩

-- [PROVED | CertMLTT | U(0)] euclid_gcd_bezout
def euclid_gcd_bezout : (a : Nat) -> (b : Nat) -> GCD a b :=
  fun a b =>
    strong_ind (fun (k : Nat) => (t : Nat) -> GCD t k)
        (fun (k : Nat) => N1.nat_ind
          (fun (j : Nat) =>
            ((i : Nat) -> LT i j -> (t : Nat) -> GCD t i) ->
            (t : Nat) -> GCD t j) k
          (fun (_ : (i : Nat) -> LT i 0 -> (t : Nat) -> GCD t i)
            (t : Nat) => @N1.Sig.mk Nat
            (fun (g : Nat) => N1.Pair (Common t 0 g)
              (N1.Pair (Greatest t 0 g) (Bezout t 0 g))) t
            (@N1.Sig.mk (Common t 0 t)
              (fun (_ : Common t 0 t) => N1.Pair (Greatest t 0 t)
                (Bezout t 0 t))
              (@N1.Sig.mk (Divides t t)
                (fun (_ : Divides t t) => Divides t 0)
                (div_refl t) (div_zero t))
              (@N1.Sig.mk (Greatest t 0 t)
                (fun (_ : Greatest t 0 t) => Bezout t 0 t)
                (fun (d : Nat) (common : Common t 0 d) => N1.fst common)
                (@N1.Sig.mk Nat
                  (fun (u : Nat) => N1.Sig Nat
                    (fun (v : Nat) => N1.Sum
                      (E (mul u t)
                        (add (mul v 0) t))
                      (E (mul v 0)
                        (add (mul u t) t))))
                  one_nat
                  (@N1.Sig.mk Nat
                    (fun (v : Nat) => N1.Sum
                      (E (mul one_nat t)
                        (add (mul v 0) t))
                      (E (mul v 0)
                        (add (mul one_nat t) t))) 0
                    (@N1.Sum.inl
                      (E (mul one_nat t)
                        (add (mul 0 0) t))
                      (E (mul 0 0)
                        (add (mul one_nat t) t))
                      (mul_one_l t)))))))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) =>
                ((i : Nat) -> LT i j1 -> (t : Nat) -> GCD t i) ->
                (t : Nat) -> GCD t j1) j)
            (v_rec : (i : Nat) -> LT i (Nat.succ j) ->
              (t : Nat) -> GCD t i) (t : Nat) => gcd_step t j v_rec)) b
        a

def euclid_gcd_bezout_staged := N1.atStage 8 euclid_gcd_bezout

def scaled_difference :
    (x : Nat) ->
    (y : Nat) ->
    (g : Nat) ->
    (b : Nat) ->
    E x (add y g) ->
    E (mul x b)
        (add (mul y b) (mul g b)) :=
  fun x y g b h =>
    trans (mul x b)
        (mul (add y g) b)
        (add (mul y b) (mul g b))
        (cong (fun (t : Nat) => mul t b) x
          (add y g) h) (mul_dist_l y g b)

def product_swap :
    (u : Nat) ->
    (p : Nat) ->
    (b : Nat) ->
    E (mul (mul u p) b)
        (mul (mul u b) p) :=
  fun u p b =>
    trans (mul (mul u p) b)
        (mul u (mul p b))
        (mul (mul u b) p) (mul_assoc u p b)
        (trans (mul u (mul p b))
          (mul u (mul b p))
          (mul (mul u b) p)
          (cong (fun (t : Nat) => mul u t)
            (mul p b) (mul b p) (mul_comm p b))
          (sym (mul (mul u b) p)
            (mul u (mul b p)) (mul_assoc u b p)))

def coprime_product :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    Bezout p a one_nat ->
    Divides p (mul a b) ->
    Divides p b :=
  fun p a b bez hab =>
    let u := (N1.fst bez);
    let v := (N1.fst (N1.snd bez));
    let x := (mul u p);
    let y := (mul v a);
    let X := (mul x b);
    let Y := (mul y b);
    let B := (mul one_nat b);
    let dx :=
        (div_rewrite p (mul (mul u b) p) X
          (sym X (mul (mul u b) p)
            (product_swap u p b))
          (@N1.Sig.mk Nat
            (fun (q : Nat) => N1.Eq Nat (mul q p)
              (mul (mul u b) p)) (mul u b)
            (@N1.Eq.refl Nat (mul (mul u b) p))));
    let dy :=
        (div_rewrite p (mul v (mul a b)) Y
          (sym Y (mul v (mul a b))
            (mul_assoc v a b))
          (div_scale p (mul a b) v hab));
    div_rewrite p B b (mul_one_l b)
        (@N1.sum_ind
          (E (mul (N1.fst bez) p)
            (add
              (mul (N1.fst (N1.snd bez)) a) one_nat))
          (E (mul (N1.fst (N1.snd bez)) a)
            (add (mul (N1.fst bez) p) one_nat))
          (fun
            (_ : N1.Sum
              (E (mul (N1.fst bez) p)
                (add
                  (mul (N1.fst (N1.snd bez)) a) one_nat))
              (E (mul (N1.fst (N1.snd bez)) a)
                (add
                  (mul (N1.fst bez) p) one_nat))) =>
            Divides p B) (N1.snd (N1.snd bez))
          (fun
            (e : E (mul (N1.fst bez) p)
              (add
                (mul (N1.fst (N1.snd bez)) a) one_nat)) =>
            div_difference p X Y B dx dy
            (scaled_difference x y one_nat b e))
          (fun
            (e : E (mul (N1.fst (N1.snd bez)) a)
              (add (mul (N1.fst bez) p) one_nat))
            => div_difference p Y X B dy dx
            (scaled_difference y x one_nat b e)))

def split_gcd :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    PrimeWitness p ->
    Divides p (mul a b) ->
    GCD p a ->
    N1.Sum (Divides p a) (Divides p b) :=
  fun p a b prime hab gcd =>
    let g := (N1.fst gcd);
    let common := (N1.fst (N1.snd gcd));
    let bez := (N1.snd (N1.snd (N1.snd gcd)));
    @N1.sum_ind (N1.Eq Nat g one_nat) (N1.Eq Nat g p)
        (fun (_ : N1.Sum (N1.Eq Nat g one_nat) (N1.Eq Nat g p)) => N1.Sum
          (Divides p a) (Divides p b))
        ((N1.snd prime) g (N1.fst common))
        (fun (e : N1.Eq Nat g one_nat) => @N1.Sum.inr (Divides p a)
          (Divides p b)
          (coprime_product p a b
            (N1.eq_ind Nat g
              (fun (t : Nat) (_ : N1.Eq Nat g t) => Bezout p a t) bez
              one_nat e) hab))
        (fun (e : N1.Eq Nat g p) => @N1.Sum.inl (Divides p a)
          (Divides p b)
          (N1.eq_ind Nat g (fun (t : Nat) (_ : N1.Eq Nat g t) => Divides t a)
            (N1.snd common) p e))

-- [PROVED | CertMLTT | U(0)] euclid_lemma
def euclid_lemma :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    PrimeWitness p ->
    Divides p (mul a b) ->
    N1.Sum (Divides p a) (Divides p b) :=
  fun p a b prime h =>
    split_gcd p a b prime h (euclid_gcd_bezout p a)

def euclid_lemma_staged := N1.atStage 8 euclid_lemma

def indicator : Nat -> Nat -> Nat :=
  fun t p =>
    @N1.sum_ind (E t p) (Not0 (E t p))
        (fun
          (_ : N1.Sum (E t p) (Not0 (E t p))) =>
          Nat) (nat_dec t p)
        (fun (_ : E t p) => one_nat)
        (fun (_ : Not0 (E t p)) => 0)

def count : (t : Nat) -> (l : Nat) -> Vec l -> Nat :=
  fun t l =>
    N1.nat_ind (fun (k : Nat) => Vec k -> Nat) l (fun (_ : Vec 0) => 0)
        (fun (k : Nat) (tail : (fun (k1 : Nat) => Vec k1 -> Nat) k)
          (v : Vec (Nat.succ k)) => add
          (indicator t (N1.fst v)) (tail (N1.snd v)))

def prime_not_div_one :
    (p : Nat) ->
    PrimeWitness p ->
    Not0 (Divides p one_nat) :=
  fun p prime h =>
    let shape := (gt_shape p (N1.fst prime));
    let i := (N1.fst shape);
    let le := (divisor_bound p 0 h);
    let g := (N1.fst le);
    let e :=
        (N1.eq_ind Nat p
          (fun (t : Nat) (_ : N1.Eq Nat p t) => E
            (add g t) one_nat) (N1.snd le)
          (two_more i) (N1.snd shape));
    let h1 :=
        (trans (Nat.succ (add g (Nat.succ i)))
          (add g (two_more i)) one_nat
          (sym (add g (two_more i))
            (Nat.succ (add g (Nat.succ i)))
            (add_succ_r g (Nat.succ i))) e);
    let h2 :=
        (trans (Nat.succ (add g i))
          (add g (Nat.succ i)) 0
          (sym (add g (Nat.succ i))
            (Nat.succ (add g i)) (add_succ_r g i))
          (succ_inj_sym (add g (Nat.succ i)) 0 h1));
    zero_ne_succ (add g i)
        (sym (Nat.succ (add g i)) 0 h2)

-- Removing one occurrence preserves primality, divides the product by p,
-- and subtracts exactly one from the multiplicity of p.
def Removed : (p : Nat) -> (l : Nat) -> Vec l -> Type 0 :=
  fun p l v =>
    N1.Sig Nat
        (fun (k : Nat) => N1.Sig (Vec k)
          (fun (w : Vec k) => N1.Pair (AllPrime k w)
            (N1.Pair
              (E (partial_prod l v)
                (mul (partial_prod k w) p))
              ((t : Nat) -> E (count t l v)
                (add (indicator t p)
                  (count t k w))))))

def remove_head :
    (p : Nat) ->
    (l : Nat) ->
    (v : Vec (Nat.succ l)) ->
    E p (N1.fst v) ->
    AllPrime l (N1.snd v) ->
    Removed p (Nat.succ l) v :=
  fun p l v e primes =>
    N1.eq_ind Nat (N1.fst v)
        (fun (t : Nat) (_ : N1.Eq Nat (N1.fst v) t) => Removed t (Nat.succ l) v)
        (@N1.Sig.mk Nat
          (fun (k : Nat) => N1.Sig (Vec k)
            (fun (w : Vec k) => N1.Pair (AllPrime k w)
              (N1.Pair
                (E (partial_prod (Nat.succ l) v)
                  (mul (partial_prod k w) (N1.fst v)))
                ((t : Nat) -> E (count t (Nat.succ l) v)
                  (add (indicator t (N1.fst v))
                    (count t k w)))))) l
          (@N1.Sig.mk (Vec l)
            (fun (w : Vec l) => N1.Pair (AllPrime l w)
              (N1.Pair
                (E (partial_prod (Nat.succ l) v)
                  (mul (partial_prod l w) (N1.fst v)))
                ((t : Nat) -> E (count t (Nat.succ l) v)
                  (add (indicator t (N1.fst v))
                    (count t l w))))) (N1.snd v)
            (@N1.Sig.mk (AllPrime l (N1.snd v))
              (fun (_ : AllPrime l (N1.snd v)) => N1.Pair
                (E (partial_prod (Nat.succ l) v)
                  (mul (partial_prod l (N1.snd v)) (N1.fst v)))
                ((t : Nat) -> E (count t (Nat.succ l) v)
                  (add (indicator t (N1.fst v))
                    (count t l (N1.snd v))))) primes
              (@N1.Sig.mk
                (E (partial_prod (Nat.succ l) v)
                  (mul (partial_prod l (N1.snd v)) (N1.fst v)))
                (fun
                  (_ : E (partial_prod (Nat.succ l) v)
                    (mul (partial_prod l (N1.snd v)) (N1.fst v))) =>
                  (t : Nat) -> E (count t (Nat.succ l) v)
                  (add (indicator t (N1.fst v))
                    (count t l (N1.snd v))))
                (@N1.Eq.refl Nat (partial_prod (Nat.succ l) v))
                (fun (t : Nat) => @N1.Eq.refl Nat (count t (Nat.succ l) v)))))) p
        (sym p (N1.fst v) e)

def remove_tail :
    (p : Nat) ->
    (l : Nat) ->
    (v : Vec (Nat.succ l)) ->
    PrimeWitness (N1.fst v) ->
    Removed p l (N1.snd v) ->
    Removed p (Nat.succ l) v :=
  fun p l v prime removed =>
    let h := (N1.fst v);
    let k := (N1.fst removed);
    let w := (N1.fst (N1.snd removed));
    let cert := (N1.snd (N1.snd removed));
    let prod := (partial_prod k w);
    let old := (partial_prod l (N1.snd v));
    ⟨Nat.succ k,
      ⟨⟨h, w⟩,
        ⟨⟨prime, N1.fst cert⟩,
          ⟨trans (mul old h)
              (mul (mul prod p) h)
              (mul (mul prod h) p)
              (cong (fun (x : Nat) => mul x h) old
                (mul prod p) (N1.fst (N1.snd cert)))
              (product_swap prod p h),
            fun t =>
              let H := (indicator t h);
              let P := (indicator t p);
              let c := (count t k w);
              trans (add H (count t l (N1.snd v)))
                  (add H (add P c))
                  (add P (add H c))
                  (cong (fun (x : Nat) => add H x)
                    (count t l (N1.snd v)) (add P c)
                    ((N1.snd (N1.snd cert)) t)) (add_swap H P c)⟩⟩⟩⟩

-- [PROVED | CertMLTT | U(0)] remove_prime
def remove_prime :
    (p : Nat) ->
    (l : Nat) ->
    (v : Vec l) ->
    PrimeWitness p ->
    AllPrime l v ->
    Divides p (partial_prod l v) ->
    Removed p l v :=
  fun p l =>
    N1.nat_ind
        (fun (k : Nat) =>
          (v : Vec k) -> PrimeWitness p -> AllPrime k v
          -> Divides p
          (partial_prod k v) -> Removed p k v) l
        (fun (v : Vec 0) (prime : PrimeWitness p)
          (_ : AllPrime 0 v)
          (h : Divides p (partial_prod 0 v)) => N1.empty_elim
          (Removed p 0 v) (prime_not_div_one p prime h))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) =>
              (v : Vec k1) -> PrimeWitness p -> AllPrime
              k1 v -> Divides p
              (partial_prod k1 v) -> Removed p k1 v) k)
          (v : Vec (Nat.succ k)) (prime : PrimeWitness p)
          (all : AllPrime (Nat.succ k) v)
          (h : Divides p (partial_prod (Nat.succ k) v)) => let head :=
          (N1.fst v); let tail := (N1.snd v); @N1.sum_ind
          (Divides p (partial_prod k tail))
          (Divides p head)
          (fun
            (_ : N1.Sum (Divides p (partial_prod k tail))
              (Divides p head)) => Removed p (Nat.succ k) v)
          (euclid_lemma p (partial_prod k tail) head prime h)
          (fun
            (dt : Divides p (partial_prod k tail)) =>
            remove_tail p k v (N1.fst all) (ih tail prime (N1.snd all) dt))
          (fun (dh : Divides p head) => @N1.sum_ind
            (N1.Eq Nat p one_nat) (N1.Eq Nat p (N1.fst v))
            (fun
              (_ : N1.Sum (N1.Eq Nat p one_nat) (N1.Eq Nat p (N1.fst v))) =>
              Removed p (Nat.succ k) v) ((N1.snd (N1.fst all)) p dh)
            (fun (e : N1.Eq Nat p one_nat) => N1.empty_elim
              ((fun
                  (_ : N1.Sum (N1.Eq Nat p one_nat) (N1.Eq Nat p (N1.fst v))) =>
                  Removed p (Nat.succ k) v)
                (@N1.Sum.inl (N1.Eq Nat p one_nat) (N1.Eq Nat p (N1.fst v)) e))
              ((N1.snd (prime_non_degeneracy p prime)) e))
            (fun (e : N1.Eq Nat p (N1.fst v)) => remove_head p k v e (N1.snd all))))

def remove_prime_staged := N1.atStage 8 remove_prime

def SameMultiset : (l : Nat) -> Vec l -> (m : Nat) -> Vec m -> Type 0 :=
  fun l v m w =>
    (t : Nat) -> E (count t l v) (count t m w)

def prime_cancel :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    PrimeWitness p ->
    E (mul a p) (mul b p) ->
    E a b :=
  fun p a b prime h =>
    let shape := (gt_shape p (N1.fst prime));
    let i := (N1.fst shape);
    mul_cancel_r_pos (Nat.succ i) a b
        (N1.eq_ind Nat p
          (fun (t : Nat) (_ : N1.Eq Nat p t) => E (mul a t)
            (mul b t)) h (two_more i) (N1.snd shape))

def match_removed :
    (l : Nat) ->
    (v : Vec (Nat.succ l)) ->
    (m : Nat) ->
    (w : Vec m) ->
    AllPrime (Nat.succ l) v ->
    E (partial_prod (Nat.succ l) v)
        (partial_prod m w) ->
    ((k : Nat) -> (z : Vec k) -> AllPrime k z -> E
          (partial_prod l (N1.snd v))
          (partial_prod k z) -> SameMultiset l (N1.snd v) k z) ->
    Removed (N1.fst v) m w ->
    SameMultiset (Nat.succ l) v m w :=
  fun l v m w all h ih removed =>
    let p := (N1.fst v);
    let tail := (N1.snd v);
    let k := (N1.fst removed);
    let z := (N1.fst (N1.snd removed));
    let cert := (N1.snd (N1.snd removed));
    let x := (partial_prod l tail);
    let y := (partial_prod k z);
    let eq :=
        (prime_cancel p x y (N1.fst all)
          (trans (mul x p) (partial_prod m w)
            (mul y p) h (N1.fst (N1.snd cert))));
    let counts := (ih k z (N1.fst cert) eq);
    fun t =>
      let i := (indicator t p);
      trans (add i (count t l tail))
          (add i (count t k z)) (count t m w)
          (cong (fun (x1 : Nat) => add i x1)
            (count t l tail) (count t k z) (counts t))
          (sym (count t m w)
            (add i (count t k z)) ((N1.snd (N1.snd cert)) t))

-- [PROVED | CertMLTT | U(0)] fta_uniqueness
def fta_uniqueness :
    (l : Nat) ->
    (v : Vec l) ->
    (m : Nat) ->
    (w : Vec m) ->
    AllPrime l v ->
    AllPrime m w ->
    E (partial_prod l v) (partial_prod m w) ->
    SameMultiset l v m w :=
  fun l =>
    N1.nat_ind
        (fun (k : Nat) => (v : Vec k) -> (m : Nat) ->
          (w : Vec m) -> AllPrime k v -> AllPrime m
          w -> E (partial_prod k v)
          (partial_prod m w) -> SameMultiset k v m w) l
        (fun (v : Vec 0) (m : Nat) => N1.nat_ind
          (fun (j : Nat) =>
            (w : Vec j) -> AllPrime 0 v -> AllPrime
            j w -> E one_nat
            (partial_prod j w) -> SameMultiset 0 v j w) m
          (fun (w : Vec 0) (_ : AllPrime 0 v)
            (_ : AllPrime 0 w)
            (_ : E one_nat (partial_prod 0 w))
            (t : Nat) => @N1.Eq.refl Nat (count t 0 v))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) =>
                (w : Vec j1) -> AllPrime 0 v ->
                AllPrime j1 w -> E one_nat
                (partial_prod j1 w) -> SameMultiset 0 v j1 w) j)
            (w : Vec (Nat.succ j)) (_ : AllPrime 0 v)
            (all : AllPrime (Nat.succ j) w)
            (h : E one_nat
              (partial_prod (Nat.succ j) w)) => N1.empty_elim
            (SameMultiset 0 v (Nat.succ j) w)
            (prime_not_div_one (N1.fst w) (N1.fst all)
              (@N1.Sig.mk Nat
                (fun (q : Nat) => N1.Eq Nat (mul q (N1.fst w)) one_nat)
                (partial_prod j (N1.snd w))
                (sym one_nat
                  (partial_prod (Nat.succ j) w) h)))))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => (v : Vec k1) -> (m : Nat) ->
              (w : Vec m) -> AllPrime k1 v ->
              AllPrime m w -> E (partial_prod k1 v)
              (partial_prod m w) -> SameMultiset k1 v m w) k)
          (v : Vec (Nat.succ k)) (m : Nat) (w : Vec m)
          (all : AllPrime (Nat.succ k) v) (av : AllPrime m w)
          (h : E (partial_prod (Nat.succ k) v)
            (partial_prod m w)) => match_removed k v m w all h
          (fun (j : Nat) (z : Vec j) (az : AllPrime j z)
            (e : E (partial_prod k (N1.snd v))
              (partial_prod j z)) => ih (N1.snd v) j z (N1.snd all) az e)
          (remove_prime (N1.fst v) m w (N1.fst all) av
            (@N1.Sig.mk Nat
              (fun (q : Nat) => N1.Eq Nat (mul q (N1.fst v))
                (partial_prod m w)) (partial_prod k (N1.snd v)) h)))

def fta_uniqueness_staged := N1.atStage 8 fta_uniqueness

-- Canonical polynomial syntax. A polynomial is an ordered list of monomials.
-- A monomial is an ordered list of variable indices. Repetition records
-- coefficients in the outer list and exponents in the inner list.
def Seq : Type 0 -> Nat -> Type 0 :=
  fun A n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n N1.Unit
        (fun (nk : Nat) (V : (fun (_ : Nat) => Type 0) nk) => N1.Pair A V)

def v_List : Type 0 -> Type 0 :=
  fun A => N1.Sig Nat (fun (n : Nat) => Seq A n)

def nil : (A : Type 0) -> v_List A :=
  fun _A => ⟨0, N1.Unit.tt⟩

def cons : (A : Type 0) -> A -> v_List A -> v_List A :=
  fun _A x s => ⟨Nat.succ (N1.fst s), ⟨x, N1.snd s⟩⟩

def list_rec :
    (A : Type 0) ->
    (B : Type 0) ->
    B ->
    (A -> v_List A -> B -> B) ->
    v_List A ->
    B :=
  fun A B z step s =>
    (N1.nat_ind (fun (n : Nat) => Seq A n -> B) (N1.fst s)
          (fun (_ : Seq A 0) => z)
          (fun (k : Nat) (ih : (fun (n : Nat) => Seq A n -> B) k)
            (v : Seq A (Nat.succ k)) => step (N1.fst v)
            (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) k (N1.snd v)) (ih (N1.snd v))))
        (N1.snd s)

def list_proof :
    (A : Type 0) ->
    (P : v_List A -> Type 0) ->
    ((u : N1.Unit) -> P (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) 0 u)) ->
    ((k : Nat) -> (v : Seq A (Nat.succ k)) -> P
          (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) k (N1.snd v)) -> P
          (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) (Nat.succ k) v)) ->
    (n : Nat) ->
    (v : Seq A n) ->
    P (@N1.Sig.mk Nat (fun (n1 : Nat) => Seq A n1) n v) :=
  fun A P base step n =>
    N1.nat_ind
        (fun (k : Nat) => (v : Seq A k) -> P
          (@N1.Sig.mk Nat (fun (n1 : Nat) => Seq A n1) k v)) n base
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => (v : Seq A k1) -> P
              (@N1.Sig.mk Nat (fun (n1 : Nat) => Seq A n1) k1 v)) k)
          (v : Seq A (Nat.succ k)) => step k v (ih (N1.snd v)))

def nat_le_bool : Nat -> Nat -> N1.Bool :=
  fun a =>
    N1.nat_ind (fun (_ : Nat) => Nat -> N1.Bool) a (fun (_ : Nat) => N1.Bool.btrue)
        (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat -> N1.Bool) nk) (b : Nat) => N1.nat_ind
          (fun (_ : Nat) => N1.Bool) b N1.Bool.bfalse
          (fun (j : Nat) (_ : (fun (_ : Nat) => N1.Bool) j) => ih j))

def Mono : Type 0 :=
  v_List Nat

def Poly : Type 0 :=
  v_List Mono

def mono_le_bool : Mono -> Mono -> N1.Bool :=
  list_rec Nat (Mono -> N1.Bool)
      (fun (_ : Mono) => N1.Bool.btrue)
      (fun (a : Nat) (_ : v_List Nat) (compare : Mono -> N1.Bool)
        (s : Mono) =>
        (N1.nat_ind (fun (k : Nat) => Seq Nat k -> N1.Bool) (N1.fst s)
          (fun (_ : Seq Nat 0) => N1.Bool.bfalse)
          (fun (k : Nat) (_ : (fun (k1 : Nat) => Seq Nat k1 -> N1.Bool) k)
            (v : Seq Nat (Nat.succ k)) => let b := (N1.fst v); N1.bool_ind
            (fun (_ : N1.Bool) => N1.Bool) (nat_le_bool a b)
            (N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) (nat_le_bool b a)
              (compare (@N1.Sig.mk Nat (fun (n : Nat) => Seq Nat n) k (N1.snd v)))
              N1.Bool.btrue) N1.Bool.bfalse)) (N1.snd s))

def insert :
    (A : Type 0) ->
    (A -> A -> N1.Bool) ->
    A ->
    v_List A ->
    v_List A :=
  fun A le x =>
    list_rec A (v_List A)
        (cons A x (nil A))
        (fun (y : A) (ys : v_List A) (ih : v_List A) => N1.bool_ind
          (fun (_ : N1.Bool) => v_List A) (le x y)
          (cons A x (cons A y ys)) (cons A y ih))

def fold_values : (A : Type 0) -> Nat -> (Nat -> Nat -> Nat) ->
    (A -> Nat) -> v_List A -> Nat :=
  fun A unit op value =>
    list_rec A Nat unit
        (fun (x : A) (_ : v_List A) (ih : Nat) => op (value x) ih)

def SwapLaw : (Nat -> Nat -> Nat) -> Type 0 :=
  fun op =>
    (x : Nat) -> (y : Nat) -> (z : Nat) -> E (op x (op y z)) (op y (op x z))

def insert_sound :
    (A : Type 0) ->
    (le : A -> A -> N1.Bool) ->
    (unit : Nat) ->
    (op : Nat -> Nat -> Nat) ->
    (value : A -> Nat) ->
    SwapLaw op ->
    (x : A) ->
    (s : v_List A) ->
    E
        (fold_values A unit op value (insert A le x s))
        (op (value x) (fold_values A unit op value s)) :=
  fun A le unit op value swap x s =>
    let ev := (fold_values A unit op value);
    list_proof A
        (fun (z : v_List A) => E
          (ev (insert A le x z)) (op (value x) (ev z)))
        (fun (u : N1.Unit) => @N1.Eq.refl Nat
          (ev
            (insert A le x
              (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) 0 u))))
        (fun (k : Nat) (v : Seq A (Nat.succ k))
          (ih :
            (fun (z : v_List A) => E
              (ev (insert A le x z)) (op (value x) (ev z)))
            (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) k (N1.snd v))) => let y :=
          (N1.fst v); let ys : (v_List A) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) k (N1.snd v)); let ins :=
          (insert A le x ys); N1.bool_ind
          (fun (b : N1.Bool) => E
            (ev
              (N1.bool_ind (fun (_ : N1.Bool) => v_List A) b
                (cons A x (cons A y ys))
                (cons A y ins))) (op (value x) (op (value y) (ev ys)))) (le x y)
          (@N1.Eq.refl Nat
            (ev
              (N1.bool_ind (fun (_ : N1.Bool) => v_List A) N1.Bool.btrue
                (cons A x (cons A y ys))
                (cons A y ins))))
          (trans (op (value y) (ev ins)) (op (value y) (op (value x) (ev ys)))
            (op (value x) (op (value y) (ev ys)))
            (cong (fun (t : Nat) => op (value y) t) (ev ins) (op (value x) (ev ys)) ih)
            (swap (value y) (value x) (ev ys)))) (N1.fst s) (N1.snd s)

def merge :
    (A : Type 0) ->
    (A -> A -> N1.Bool) ->
    v_List A ->
    v_List A ->
    v_List A :=
  fun A le xs ys =>
    list_rec A (v_List A) ys
        (fun (x : A) (_ : v_List A)
          (ih : v_List A) => insert A le x ih) xs

def AssocLaw : (Nat -> Nat -> Nat) -> Type 0 :=
  fun op =>
    (x : Nat) -> (y : Nat) -> (z : Nat) -> E (op (op x y) z) (op x (op y z))

def merge_sound :
    (A : Type 0) ->
    (le : A -> A -> N1.Bool) ->
    (unit : Nat) ->
    (op : Nat -> Nat -> Nat) ->
    (value : A -> Nat) ->
    ((y : Nat) -> E (op unit y) y) ->
    AssocLaw op ->
    SwapLaw op ->
    (xs : v_List A) ->
    (ys : v_List A) ->
    E
        (fold_values A unit op value (merge A le xs ys))
        (op (fold_values A unit op value xs)
          (fold_values A unit op value ys)) :=
  fun A le unit op value left_id assoc swap xs ys =>
    let ev := (fold_values A unit op value);
    list_proof A
        (fun (z : v_List A) => E
          (ev (merge A le z ys)) (op (ev z) (ev ys)))
        (fun (_u : N1.Unit) => sym (op unit (ev ys)) (ev ys) (left_id (ev ys)))
        (fun (k : Nat) (v : Seq A (Nat.succ k))
          (ih :
            (fun (z : v_List A) => E
              (ev (merge A le z ys)) (op (ev z) (ev ys)))
            (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) k (N1.snd v))) => let x :=
          (N1.fst v); let tail : (v_List A) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) k (N1.snd v)); let merged :=
          (merge A le tail ys); let a := (value x); let b := (ev tail); let c :=
          (ev ys); trans (ev (insert A le x merged)) (op a (ev merged))
          (op (op a b) c) (insert_sound A le unit op value swap x merged)
          (trans (op a (ev merged)) (op a (op b c)) (op (op a b) c)
            (cong (fun (t : Nat) => op a t) (ev merged) (op b c) ih)
            (sym (op (op a b) c) (op a (op b c)) (assoc a b c)))) (N1.fst xs) (N1.snd xs)

def mul_swap : SwapLaw mul :=
  fun x y z =>
    trans (mul x (mul y z))
        (mul (mul x y) z)
        (mul y (mul x z))
        (sym (mul (mul x y) z)
          (mul x (mul y z)) (mul_assoc x y z))
        (trans (mul (mul x y) z)
          (mul (mul y x) z)
          (mul y (mul x z))
          (cong (fun (t : Nat) => mul t z)
            (mul x y) (mul y x) (mul_comm x y))
          (mul_assoc y x z))

def mono_eval : (Nat -> Nat) -> Mono -> Nat :=
  fun rho =>
    fold_values Nat one_nat mul rho

def poly_eval : (Nat -> Nat) -> Poly -> Nat :=
  fun rho =>
    fold_values Mono 0 add
        (mono_eval rho)

def mono_mul : Mono -> Mono -> Mono :=
  merge Nat nat_le_bool

def poly_add : Poly -> Poly -> Poly :=
  merge Mono mono_le_bool

def mono_mul_sound :
    (rho : Nat -> Nat) ->
    (x : Mono) ->
    (y : Mono) ->
    E (mono_eval rho (mono_mul x y))
        (mul (mono_eval rho x) (mono_eval rho y)) :=
  fun rho =>
    merge_sound Nat nat_le_bool one_nat
        mul rho mul_one_l mul_assoc
        mul_swap

def add_left_id : (n : Nat) -> E (add 0 n) n :=
  fun n => @N1.Eq.refl Nat (add 0 n)

def add_associative : AssocLaw add :=
  add_assoc

def add_swappable : SwapLaw add :=
  add_swap

def poly_add_sound :
    (rho : Nat -> Nat) ->
    (x : Poly) ->
    (y : Poly) ->
    E (poly_eval rho (poly_add x y))
        (add (poly_eval rho x) (poly_eval rho y)) :=
  fun rho x y =>
    merge_sound Mono mono_le_bool 0
        add
        (mono_eval rho) add_left_id add_associative
        add_swappable x y

def times_mono : Mono -> Poly -> Poly :=
  fun m =>
    list_rec Mono Poly
        (nil Mono)
        (fun (x : Mono) (_ : v_List Mono)
          (acc : Poly) => insert Mono
          mono_le_bool (mono_mul m x) acc)

def poly_mul : Poly -> Poly -> Poly :=
  fun p q =>
    list_rec Mono Poly
        (nil Mono)
        (fun (m : Mono) (_ : v_List Mono)
          (acc : Poly) => poly_add
          (times_mono m q) acc) p

def times_mono_sound :
    (rho : Nat -> Nat) ->
    (m : Mono) ->
    (q : Poly) ->
    E (poly_eval rho (times_mono m q))
        (mul (mono_eval rho m) (poly_eval rho q)) :=
  fun rho m q =>
    let ev := (poly_eval rho);
    let val := (mono_eval rho);
    let a := (val m);
    list_proof Mono
        (fun (z : v_List Mono) => E
          (ev (times_mono m z)) (mul a (ev z)))
        (fun (_u : N1.Unit) => sym (mul a 0) 0
          (mul_zero_r a))
        (fun (k : Nat) (v : Seq Mono (Nat.succ k))
          (ih :
            (fun (z : v_List Mono) => E
              (ev (times_mono m z)) (mul a (ev z)))
            (@N1.Sig.mk Nat (fun (n : Nat) => Seq Mono n) k
              (N1.snd v))) => let x := (N1.fst v); let tail : (Poly) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => Seq Mono n) k (N1.snd v));
          let acc := (times_mono m tail); let prod :=
          (mono_mul m x); let b := (val x); let c := (ev tail); trans
          (ev (insert Mono mono_le_bool prod acc))
          (add (val prod) (ev acc))
          (mul a (add b c))
          (insert_sound Mono mono_le_bool 0
            add val add_swap prod acc)
          (trans (add (val prod) (ev acc))
            (add (mul a b) (ev acc))
            (mul a (add b c))
            (cong (fun (t : Nat) => add t (ev acc)) (val prod)
              (mul a b) (mono_mul_sound rho m x))
            (trans (add (mul a b) (ev acc))
              (add (mul a b) (mul a c))
              (mul a (add b c))
              (cong
                (fun (t : Nat) => add (mul a b) t) (ev acc)
                (mul a c) ih)
              (sym (mul a (add b c))
                (add (mul a b) (mul a c))
                (mul_dist_r a b c))))) (N1.fst q) (N1.snd q)

def poly_mul_sound :
    (rho : Nat -> Nat) ->
    (p : Poly) ->
    (q : Poly) ->
    E (poly_eval rho (poly_mul p q))
        (mul (poly_eval rho p) (poly_eval rho q)) :=
  fun rho p q =>
    let ev := (poly_eval rho);
    let val := (mono_eval rho);
    let c := (ev q);
    list_proof Mono
        (fun (z : v_List Mono) => E
          (ev (poly_mul z q)) (mul (ev z) c))
        (fun (u : N1.Unit) => @N1.Eq.refl Nat
          (ev
            (poly_mul
              (@N1.Sig.mk Nat (fun (n : Nat) => Seq Mono n) 0 u) q)))
        (fun (k : Nat) (v : Seq Mono (Nat.succ k))
          (ih :
            (fun (z : v_List Mono) => E
              (ev (poly_mul z q)) (mul (ev z) c))
            (@N1.Sig.mk Nat (fun (n : Nat) => Seq Mono n) k
              (N1.snd v))) => let m := (N1.fst v); let tail : (Poly) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => Seq Mono n) k (N1.snd v));
          let acc := (poly_mul tail q); let row :=
          (times_mono m q); let a := (val m); let b := (ev tail); trans
          (ev (poly_add row acc)) (add (ev row) (ev acc))
          (mul (add a b) c)
          (poly_add_sound rho row acc)
          (trans (add (ev row) (ev acc))
            (add (mul a c) (ev acc))
            (mul (add a b) c)
            (cong (fun (t : Nat) => add t (ev acc)) (ev row)
              (mul a c) (times_mono_sound rho m q))
            (trans (add (mul a c) (ev acc))
              (add (mul a c) (mul b c))
              (mul (add a b) c)
              (cong
                (fun (t : Nat) => add (mul a c) t) (ev acc)
                (mul b c) ih)
              (sym (mul (add a b) c)
                (add (mul a c) (mul b c))
                (mul_dist_l a b c))))) (N1.fst p) (N1.snd p)

-- A depth bound gives structural recursion for every finite expression.
-- Atoms are 0, 1, or an arbitrary variable. Internal nodes are sums or products.
def Atom : Type 0 :=
  N1.Sum N1.Bool Nat

def Binary : Type 0 -> Type 0 :=
  fun A => N1.Sum (N1.Pair A A) (N1.Pair A A)

def Expr : Nat -> Type 0 :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => Type 0) n Atom
        (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
          (Binary A))

def expr_fold :
    (C : Type 0) ->
    (Atom -> C) ->
    (C -> C -> C) ->
    (C -> C -> C) ->
    (n : Nat) ->
    Expr n ->
    C :=
  fun C atom plus times n =>
    N1.nat_ind (fun (k : Nat) => Expr k -> C) n atom
        (fun (k : Nat) (v_rec : (fun (k1 : Nat) => Expr k1 -> C) k)
          (e : Expr (Nat.succ k)) => @N1.sum_ind Atom
          (Binary
            (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
              (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                (Binary A))))
          (fun
            (_ : N1.Sum Atom
              (Binary
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A))))) => C) e atom
          (fun
            (op : Binary
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A)))) => @N1.sum_ind
            (N1.Pair
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A)))
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A))))
            (N1.Pair
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A)))
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A))))
            (fun
              (_ : N1.Sum
                (N1.Pair
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                      (Binary A)))
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                      (Binary A))))
                (N1.Pair
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                      (Binary A)))
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                      (Binary A))))) => C) op
            (fun
              (p : N1.Pair
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A)))
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A)))) => plus (v_rec (N1.fst p)) (v_rec (N1.snd p)))
            (fun
              (p : N1.Pair
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A)))
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A)))) => times (v_rec (N1.fst p)) (v_rec (N1.snd p)))))

def atom_eval : (Nat -> Nat) -> Atom -> Nat :=
  fun rho z =>
    @N1.sum_ind N1.Bool Nat (fun (_ : N1.Sum N1.Bool Nat) => Nat) z
        (fun (b : N1.Bool) => N1.bool_ind (fun (_ : N1.Bool) => Nat) b one_nat 0) rho

def eval : (rho : Nat -> Nat) -> (n : Nat) -> Expr n -> Nat :=
  fun rho =>
    expr_fold Nat
        (atom_eval rho) add mul

def atom_norm : Atom -> Poly :=
  fun z =>
    @N1.sum_ind N1.Bool Nat (fun (_ : N1.Sum N1.Bool Nat) => Poly) z
        (fun (b : N1.Bool) => N1.bool_ind (fun (_ : N1.Bool) => Poly) b
          (cons Mono (nil Nat)
            (nil Mono))
          (nil Mono))
        (fun (i : Nat) => cons Mono
          (cons Nat i (nil Nat))
          (nil Mono))

def norm : (n : Nat) -> Expr n -> Poly :=
  expr_fold Poly atom_norm
      poly_add poly_mul

def atom_sound :
    (rho : Nat -> Nat) ->
    (z : Atom) ->
    E (poly_eval rho (atom_norm z))
        (atom_eval rho z) :=
  fun rho z =>
    @N1.sum_ind N1.Bool Nat
        (fun (t : N1.Sum N1.Bool Nat) => E
          (poly_eval rho (atom_norm t))
          (atom_eval rho t)) z
        (fun (b : N1.Bool) => N1.bool_ind
          (fun (t : N1.Bool) => E
            (poly_eval rho (atom_norm (@N1.Sum.inl N1.Bool Nat t)))
            (atom_eval rho (@N1.Sum.inl N1.Bool Nat t))) b
          (@N1.Eq.refl Nat
            (poly_eval rho
              (atom_norm (@N1.Sum.inl N1.Bool Nat N1.Bool.btrue))))
          (@N1.Eq.refl Nat
            (poly_eval rho
              (atom_norm (@N1.Sum.inl N1.Bool Nat N1.Bool.bfalse)))))
        (fun (i : Nat) => trans
          (add (mul (rho i) one_nat) 0)
          (mul (rho i) one_nat) (rho i)
          (add_zero_r (mul (rho i) one_nat))
          (mul_one_r (rho i)))

def binary_sound :
    (rho : Nat -> Nat) ->
    (op : Poly -> Poly -> Poly) ->
    (f : Nat -> Nat -> Nat) ->
    ((p : Poly) -> (q : Poly) -> E
          (poly_eval rho (op p q))
          (f (poly_eval rho p) (poly_eval rho q))) ->
    (p : Poly) ->
    (q : Poly) ->
    (x : Nat) ->
    (y : Nat) ->
    E (poly_eval rho p) x ->
    E (poly_eval rho q) y ->
    E (poly_eval rho (op p q)) (f x y) :=
  fun rho op f sound p q x y h k =>
    let ev := (poly_eval rho);
    trans (ev (op p q)) (f (ev p) (ev q)) (f x y) (sound p q)
        (trans (f (ev p) (ev q)) (f x (ev q)) (f x y)
          (cong (fun (t : Nat) => f t (ev q)) (ev p) x h)
          (cong (fun (t : Nat) => f x t) (ev q) y k))

-- [PROVED | CertMLTT | U(0)] norm_sound
def norm_sound :
    (rho : Nat -> Nat) ->
    (n : Nat) ->
    (e : Expr n) ->
    E (poly_eval rho (norm n e))
        (eval rho n e) :=
  fun rho n =>
    let ev := (poly_eval rho);
    N1.nat_ind
        (fun (k : Nat) => (e : Expr k) -> E
          (ev (norm k e)) (eval rho k e)) n
        (atom_sound rho)
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => (e : Expr k1) -> E
              (ev (norm k1 e)) (eval rho k1 e)) k)
          (e : Expr (Nat.succ k)) => @N1.sum_ind Atom
          (Binary
            (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
              (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                (Binary A))))
          (fun
            (x : N1.Sum Atom
              (Binary
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A))))) => E
            (ev (norm (Nat.succ k) x)) (eval rho (Nat.succ k) x)) e
          (atom_sound rho)
          (fun
            (op : Binary
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A)))) => @N1.sum_ind
            (N1.Pair
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A)))
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A))))
            (N1.Pair
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A)))
              (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                  (Binary A))))
            (fun
              (s : N1.Sum
                (N1.Pair
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                      (Binary A)))
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                      (Binary A))))
                (N1.Pair
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                      (Binary A)))
                  (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                    (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                      (Binary A))))) => E
              (ev
                (norm (Nat.succ k)
                  (@N1.Sum.inr Atom
                    (Binary
                      (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                        (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                          (Binary A)))) s)))
              (eval rho (Nat.succ k)
                (@N1.Sum.inr Atom
                  (Binary
                    (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                      (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                        (Binary A)))) s))) op
            (fun
              (p : N1.Pair
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A)))
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A)))) => binary_sound rho
              poly_add add (poly_add_sound rho)
              (norm k (N1.fst p)) (norm k (N1.snd p))
              (eval rho k (N1.fst p)) (eval rho k (N1.snd p))
              (ih (N1.fst p)) (ih (N1.snd p)))
            (fun
              (p : N1.Pair
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A)))
                (N1.nat_ind (fun (_ : Nat) => Type 0) k Atom
                  (fun (nk : Nat) (A : (fun (_ : Nat) => Type 0) nk) => N1.Sum Atom
                    (Binary A)))) => binary_sound rho
              poly_mul mul (poly_mul_sound rho)
              (norm k (N1.fst p)) (norm k (N1.snd p))
              (eval rho k (N1.fst p)) (eval rho k (N1.snd p))
              (ih (N1.fst p)) (ih (N1.snd p)))))

def norm_sound_staged := N1.atStage 8 norm_sound

-- [PROVED | CertMLTT | U(0)] semiring_reflection
def semiring_reflection :
    (i : Nat) ->
    (j : Nat) ->
    (e : Expr i) ->
    (f : Expr j) ->
    N1.Eq Poly (norm i e) (norm j f) ->
    (rho : Nat -> Nat) ->
    E (eval rho i e) (eval rho j f) :=
  fun i j e f h rho =>
    let x := (eval rho i e);
    let y := (eval rho j f);
    let ev := (poly_eval rho);
    trans x (ev (norm i e)) y
        (sym (ev (norm i e)) x
          (norm_sound rho i e))
        (trans (ev (norm i e)) (ev (norm j f)) y
          (N1.eq_ind Poly (norm i e)
            (fun (t : Poly)
              (_ : N1.Eq Poly (norm i e) t) => E
              (ev (norm i e)) (ev t)) (@N1.Eq.refl Nat (ev (norm i e)))
            (norm j f) h) (norm_sound rho j f))

def semiring_reflection_staged := N1.atStage 8 semiring_reflection

-- [PROVED | CertMLTT | U(0)] cayley_add_comp
def cayley_add_comp :
    (a : Nat) ->
    (b : Nat) ->
    (x : Nat) ->
    E (CayleyAdd (add a b) x)
        (CayleyAdd a (CayleyAdd b x)) :=
  add_assoc

def cayley_add_comp_staged := N1.atStage 8 cayley_add_comp

-- [PROVED | CertMLTT | U(0)] cayley_mul_comp
def cayley_mul_comp :
    (a : Nat) ->
    (b : Nat) ->
    (x : Nat) ->
    E (CayleyMul (mul a b) x)
        (CayleyMul a (CayleyMul b x)) :=
  mul_assoc

def cayley_mul_comp_staged := N1.atStage 8 cayley_mul_comp

def PrimeArithmetic : Type 0 :=
  N1.Pair
      ((c : Nat) -> (a : Nat) -> (b : Nat) -> E (add c a)
        (add c b) -> E a b)
      (N1.Pair
        ((c : Nat) -> (a : Nat) -> (b : Nat) -> E (mul (Nat.succ c) a)
          (mul (Nat.succ c) b) -> E a b)
        (N1.Pair ((a : Nat) -> (d : Nat) -> Division a d)
          (N1.Pair ((d : Nat) -> (n : Nat) -> Dec (Divides d n))
            (N1.Pair
              ((k : Nat) -> N1.Sig Nat
                (fun (p : Nat) => N1.Pair (PrimeWitness p)
                  (Divides p (two_more k))))
              (N1.Pair ((a : Nat) -> (b : Nat) -> GCD a b)
                (N1.Pair
                  ((p : Nat) -> (a : Nat) ->
                    (b : Nat) -> PrimeWitness p -> Divides p
                    (mul a b) -> N1.Sum (Divides p a)
                    (Divides p b))
                  (N1.Pair ((k : Nat) -> Factorization (Nat.succ k))
                    ((l : Nat) -> (v : Vec l) -> (m : Nat) ->
                      (w : Vec m) -> AllPrime l v ->
                      AllPrime m w -> E
                      (partial_prod l v)
                      (partial_prod m w) -> SameMultiset l v m w))))))))

-- [PROVED | CertMLTT | U(0)] PrimeArithmetic_witness
def PrimeArithmetic_witness : PrimeArithmetic :=
  ⟨add_cancel_l,
    ⟨mul_cancel_l,
      ⟨euclid_div,
        ⟨dec_divides,
          ⟨exists_prime_divisor,
            ⟨euclid_gcd_bezout,
              ⟨euclid_lemma,
                ⟨fta_existence, fta_uniqueness⟩⟩⟩⟩⟩⟩⟩⟩

def PrimeArithmetic_witness_staged := N1.atStage 8 PrimeArithmetic_witness

def PolynomialReflection : Type 0 :=
  N1.Pair
      ((a : Nat) -> (b : Nat) -> (x : Nat) -> E
        (CayleyAdd (add a b) x)
        (CayleyAdd a (CayleyAdd b x)))
      (N1.Pair
        ((a : Nat) -> (b : Nat) -> (x : Nat) -> E
          (CayleyMul (mul a b) x)
          (CayleyMul a (CayleyMul b x)))
        (N1.Pair
          ((a : Nat) -> (b : Nat) ->
            ((x : Nat) -> E (CayleyAdd a x)
              (CayleyAdd b x)) -> E a b)
          (N1.Pair
            ((a : Nat) -> (b : Nat) ->
              ((x : Nat) -> E (CayleyMul a x)
                (CayleyMul b x)) -> E a b)
            (N1.Pair
              ((rho : Nat -> Nat) -> (n : Nat) -> (e : Expr n) -> E
                (poly_eval rho (norm n e))
                (eval rho n e))
              ((i : Nat) -> (j : Nat) -> (e : Expr i) ->
                (f : Expr j) -> N1.Eq Poly
                (norm i e) (norm j f) ->
                (rho : Nat -> Nat) -> E (eval rho i e)
                (eval rho j f))))))

-- [PROVED | CertMLTT | U(0)] PolynomialReflection_witness
def PolynomialReflection_witness : PolynomialReflection :=
  ⟨cayley_add_comp,
    ⟨cayley_mul_comp,
      ⟨cayley_add_reflect,
        ⟨cayley_mul_reflect,
          ⟨norm_sound, semiring_reflection⟩⟩⟩⟩⟩

def PolynomialReflection_witness_staged := N1.atStage 8 PolynomialReflection_witness

-- Constructive bijection / cardinal isomorphism `Iso.{u}(A, B)` across ALL universes `u`:
def Iso.{nu_u} : Type nu_u -> Type nu_u -> Type nu_u :=
  fun A B =>
    N1.Sig (A -> B)
        (fun (to : A -> B) => N1.Sig (B -> A)
          (fun (v_from : B -> A) => N1.Pair ((a : A) -> N1.Eq A (v_from (to a)) a)
            ((b : B) -> N1.Eq B (to (v_from b)) b)))

-- 5. In INFINITE N-theory cardinal arithmetic (`NOmega = Nat`),
--    `1 + NOmega ~= NOmega` (Hilbert's Hotel — EXACT constructive bijection!):
def hh_to : N1.Sum N1.Unit Nat -> Nat :=
  fun s =>
    @N1.sum_ind N1.Unit Nat (fun (_ : N1.Sum N1.Unit Nat) => Nat) s (fun (_xl : N1.Unit) => 0)
        (fun (n : Nat) => Nat.succ n)

def hh_from : Nat -> N1.Sum N1.Unit Nat :=
  fun n =>
    N1.nat_ind (fun (_ : Nat) => N1.Sum N1.Unit Nat) n (@N1.Sum.inl N1.Unit Nat N1.Unit.tt)
        (fun (k : Nat) (_ : (fun (_ : Nat) => N1.Sum N1.Unit Nat) k) => @N1.Sum.inr N1.Unit Nat k)

-- [PROVED | CertMLTT | U(0)] hilbert_hotel_iso
def hilbert_hotel_iso : Iso.{0} (N1.Sum N1.Unit Nat) Nat :=
  ⟨hh_to,
    ⟨hh_from,
      ⟨fun s =>
          @N1.sum_ind N1.Unit Nat
              (fun (x : N1.Sum N1.Unit Nat) => N1.Eq (N1.Sum N1.Unit Nat)
                (hh_from (hh_to x)) x) s
              (fun (u : N1.Unit) => N1.unit_ind
                (fun (w : N1.Unit) => N1.Eq (N1.Sum N1.Unit Nat) (@N1.Sum.inl N1.Unit Nat N1.Unit.tt)
                  (@N1.Sum.inl N1.Unit Nat w)) u
                (@N1.Eq.refl (N1.Sum N1.Unit Nat) (@N1.Sum.inl N1.Unit Nat N1.Unit.tt)))
              (fun (n : Nat) => @N1.Eq.refl (N1.Sum N1.Unit Nat)
                (hh_from (hh_to (@N1.Sum.inr N1.Unit Nat n)))),
        fun n =>
          N1.nat_ind
              (fun (k : Nat) => N1.Eq Nat (hh_to (hh_from k)) k) n
              (@N1.Eq.refl Nat (hh_to (hh_from 0)))
              (fun (k : Nat)
                (_ :
                  (fun (k1 : Nat) => N1.Eq Nat (hh_to (hh_from k1)) k1)
                  k) => @N1.Eq.refl Nat
                (hh_to (hh_from (Nat.succ k))))⟩⟩⟩

def hilbert_hotel_iso_staged := N1.atStage 8 hilbert_hotel_iso

-- [PROVED | CertMLTT | U(1)] disprove_cardinal_cancellation
def disprove_cardinal_cancellation :
    Refutation.{1}
        ((X : Type 0) -> Refutation.{0} (Iso.{0} (N1.Sum N1.Unit X) X)) :=
  fun cancel_all => cancel_all Nat hilbert_hotel_iso

def disprove_cardinal_cancellation_staged := N1.atStage 8 disprove_cardinal_cancellation

#print axioms hilbert_hotel_iso
#print axioms disprove_cardinal_cancellation

def oct_mul_l (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) : HQ :=
  ((HQ.sub (HQ.mul aL bL) (HQ.mul (HQ.conj bR) aR)) : HQ)

def oct_mul_l_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons aL (List.cons aR (List.cons bL (List.cons bR List.nil))))
      (HQExpr.sub (HQExpr.mul (HQExpr.lvar 0) (HQExpr.lvar 2))
        (HQExpr.mul (HQExpr.conj (HQExpr.lvar 3)) (HQExpr.lvar 1)))

def oct_mul_r (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) : HQ :=
  ((HQ.add (HQ.mul bR aL) (HQ.mul aR (HQ.conj bL))) : HQ)

def oct_mul_r_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons aL (List.cons aR (List.cons bL (List.cons bR List.nil))))
      (HQExpr.add (HQExpr.mul (HQExpr.lvar 3) (HQExpr.lvar 0))
        (HQExpr.mul (HQExpr.lvar 1) (HQExpr.conj (HQExpr.lvar 2))))

def oct_norm_sq (aL : HQ) (aR : HQ) : HQ :=
  ((HQ.add (HQ.norm_sq aL) (HQ.norm_sq aR)) : HQ)

def oct_norm_sq_hq_ast (aL : HQExpr) (aR : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons aL (List.cons aR List.nil))
      (HQExpr.add (HQExpr.normSq (HQExpr.lvar 0)) (HQExpr.normSq (HQExpr.lvar 1)))

def oct_assoc_l (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) (cL : HQ) (cR : HQ) : HQ :=
  ((HQ.sub (oct_mul_l (oct_mul_l aL aR bL bR) (oct_mul_r aL aR bL bR) cL cR)
          (oct_mul_l aL aR (oct_mul_l bL bR cL cR) (oct_mul_r bL bR cL cR))) : HQ)

def oct_assoc_l_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) (cL : HQExpr)
    (cR : HQExpr) : HQExpr :=
  HQExpr.callDef
      (List.cons aL (List.cons aR (List.cons bL (List.cons bR (List.cons cL (List.cons cR List.nil))))))
      (HQExpr.sub
        (oct_mul_l_hq_ast (oct_mul_l_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3))
          (oct_mul_r_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3)) (HQExpr.lvar 4)
          (HQExpr.lvar 5))
        (oct_mul_l_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1)
          (oct_mul_l_hq_ast (HQExpr.lvar 2) (HQExpr.lvar 3) (HQExpr.lvar 4) (HQExpr.lvar 5))
          (oct_mul_r_hq_ast (HQExpr.lvar 2) (HQExpr.lvar 3) (HQExpr.lvar 4) (HQExpr.lvar 5))))

def oct_assoc_r (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) (cL : HQ) (cR : HQ) : HQ :=
  ((HQ.sub (oct_mul_r (oct_mul_l aL aR bL bR) (oct_mul_r aL aR bL bR) cL cR)
          (oct_mul_r aL aR (oct_mul_l bL bR cL cR) (oct_mul_r bL bR cL cR))) : HQ)

def oct_assoc_r_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) (cL : HQExpr)
    (cR : HQExpr) : HQExpr :=
  HQExpr.callDef
      (List.cons aL (List.cons aR (List.cons bL (List.cons bR (List.cons cL (List.cons cR List.nil))))))
      (HQExpr.sub
        (oct_mul_r_hq_ast (oct_mul_l_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3))
          (oct_mul_r_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3)) (HQExpr.lvar 4)
          (HQExpr.lvar 5))
        (oct_mul_r_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1)
          (oct_mul_l_hq_ast (HQExpr.lvar 2) (HQExpr.lvar 3) (HQExpr.lvar 4) (HQExpr.lvar 5))
          (oct_mul_r_hq_ast (HQExpr.lvar 2) (HQExpr.lvar 3) (HQExpr.lvar 4) (HQExpr.lvar 5))))

def sed_mul_0 (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) (cL : HQ) (cR : HQ) (dL : HQ) (dR : HQ) : HQ :=
  ((HQ.sub (oct_mul_l aL aR cL cR) (oct_mul_l (HQ.conj dL) (HQ.neg dR) bL bR)) : HQ)

def sed_mul_0_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) (cL : HQExpr) (cR : HQExpr)
    (dL : HQExpr) (dR : HQExpr) : HQExpr :=
  HQExpr.callDef
      (List.cons aL
        (List.cons aR
          (List.cons bL (List.cons bR (List.cons cL (List.cons cR (List.cons dL (List.cons dR List.nil))))))))
      (HQExpr.sub (oct_mul_l_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 4) (HQExpr.lvar 5))
        (oct_mul_l_hq_ast (HQExpr.conj (HQExpr.lvar 6)) (HQExpr.neg (HQExpr.lvar 7)) (HQExpr.lvar 2)
          (HQExpr.lvar 3)))

def sed_mul_1 (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) (cL : HQ) (cR : HQ) (dL : HQ) (dR : HQ) : HQ :=
  ((HQ.sub (oct_mul_r aL aR cL cR) (oct_mul_r (HQ.conj dL) (HQ.neg dR) bL bR)) : HQ)

def sed_mul_1_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) (cL : HQExpr) (cR : HQExpr)
    (dL : HQExpr) (dR : HQExpr) : HQExpr :=
  HQExpr.callDef
      (List.cons aL
        (List.cons aR
          (List.cons bL (List.cons bR (List.cons cL (List.cons cR (List.cons dL (List.cons dR List.nil))))))))
      (HQExpr.sub (oct_mul_r_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 4) (HQExpr.lvar 5))
        (oct_mul_r_hq_ast (HQExpr.conj (HQExpr.lvar 6)) (HQExpr.neg (HQExpr.lvar 7)) (HQExpr.lvar 2)
          (HQExpr.lvar 3)))

def sed_mul_2 (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) (cL : HQ) (cR : HQ) (dL : HQ) (dR : HQ) : HQ :=
  ((HQ.add (oct_mul_l dL dR aL aR) (oct_mul_l bL bR (HQ.conj cL) (HQ.neg cR))) : HQ)

def sed_mul_2_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) (cL : HQExpr) (cR : HQExpr)
    (dL : HQExpr) (dR : HQExpr) : HQExpr :=
  HQExpr.callDef
      (List.cons aL
        (List.cons aR
          (List.cons bL (List.cons bR (List.cons cL (List.cons cR (List.cons dL (List.cons dR List.nil))))))))
      (HQExpr.add (oct_mul_l_hq_ast (HQExpr.lvar 6) (HQExpr.lvar 7) (HQExpr.lvar 0) (HQExpr.lvar 1))
        (oct_mul_l_hq_ast (HQExpr.lvar 2) (HQExpr.lvar 3) (HQExpr.conj (HQExpr.lvar 4))
          (HQExpr.neg (HQExpr.lvar 5))))

def sed_mul_3 (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) (cL : HQ) (cR : HQ) (dL : HQ) (dR : HQ) : HQ :=
  ((HQ.add (oct_mul_r dL dR aL aR) (oct_mul_r bL bR (HQ.conj cL) (HQ.neg cR))) : HQ)

def sed_mul_3_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) (cL : HQExpr) (cR : HQExpr)
    (dL : HQExpr) (dR : HQExpr) : HQExpr :=
  HQExpr.callDef
      (List.cons aL
        (List.cons aR
          (List.cons bL (List.cons bR (List.cons cL (List.cons cR (List.cons dL (List.cons dR List.nil))))))))
      (HQExpr.add (oct_mul_r_hq_ast (HQExpr.lvar 6) (HQExpr.lvar 7) (HQExpr.lvar 0) (HQExpr.lvar 1))
        (oct_mul_r_hq_ast (HQExpr.lvar 2) (HQExpr.lvar 3) (HQExpr.conj (HQExpr.lvar 4))
          (HQExpr.neg (HQExpr.lvar 5))))

def sed_norm_diff (aL : HQ) (aR : HQ) (bL : HQ) (bR : HQ) (cL : HQ) (cR : HQ) (dL : HQ) (dR : HQ) : HQ :=
  ((HQ.sub
          (HQ.add
            (HQ.add
              (HQ.add (HQ.norm_sq (sed_mul_0 aL aR bL bR cL cR dL dR))
                (HQ.norm_sq (sed_mul_1 aL aR bL bR cL cR dL dR)))
              (HQ.norm_sq (sed_mul_2 aL aR bL bR cL cR dL dR)))
            (HQ.norm_sq (sed_mul_3 aL aR bL bR cL cR dL dR)))
          (HQ.mul (HQ.add (oct_norm_sq aL aR) (oct_norm_sq bL bR))
            (HQ.add (oct_norm_sq cL cR) (oct_norm_sq dL dR)))) : HQ)

def sed_norm_diff_hq_ast (aL : HQExpr) (aR : HQExpr) (bL : HQExpr) (bR : HQExpr) (cL : HQExpr) (cR : HQExpr)
    (dL : HQExpr) (dR : HQExpr) : HQExpr :=
  HQExpr.callDef
      (List.cons aL
        (List.cons aR
          (List.cons bL (List.cons bR (List.cons cL (List.cons cR (List.cons dL (List.cons dR List.nil))))))))
      (HQExpr.sub
        (HQExpr.add
          (HQExpr.add
            (HQExpr.add
              (HQExpr.normSq
                (sed_mul_0_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3)
                  (HQExpr.lvar 4) (HQExpr.lvar 5) (HQExpr.lvar 6) (HQExpr.lvar 7)))
              (HQExpr.normSq
                (sed_mul_1_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3)
                  (HQExpr.lvar 4) (HQExpr.lvar 5) (HQExpr.lvar 6) (HQExpr.lvar 7))))
            (HQExpr.normSq
              (sed_mul_2_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3) (HQExpr.lvar 4)
                (HQExpr.lvar 5) (HQExpr.lvar 6) (HQExpr.lvar 7))))
          (HQExpr.normSq
            (sed_mul_3_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3) (HQExpr.lvar 4)
              (HQExpr.lvar 5) (HQExpr.lvar 6) (HQExpr.lvar 7))))
        (HQExpr.mul
          (HQExpr.add (oct_norm_sq_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1))
            (oct_norm_sq_hq_ast (HQExpr.lvar 2) (HQExpr.lvar 3)))
          (HQExpr.add (oct_norm_sq_hq_ast (HQExpr.lvar 4) (HQExpr.lvar 5))
            (oct_norm_sq_hq_ast (HQExpr.lvar 6) (HQExpr.lvar 7)))))

def dot4 (a : HQ) (b : HQ) : HQ :=
  ((HQ.add
          (HQ.add (HQ.add (HQ.mul (HQ.re a) (HQ.re b)) (HQ.mul (HQ.qx a) (HQ.qx b)))
            (HQ.mul (HQ.qy a) (HQ.qy b))) (HQ.mul (HQ.qz a) (HQ.qz b))) : HQ)

def dot4_hq_ast (a : HQExpr) (b : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons a (List.cons b List.nil))
      (HQExpr.add
        (HQExpr.add
          (HQExpr.add (HQExpr.mul (HQExpr.re (HQExpr.lvar 0)) (HQExpr.re (HQExpr.lvar 1)))
            (HQExpr.mul (HQExpr.qx (HQExpr.lvar 0)) (HQExpr.qx (HQExpr.lvar 1))))
          (HQExpr.mul (HQExpr.qy (HQExpr.lvar 0)) (HQExpr.qy (HQExpr.lvar 1))))
        (HQExpr.mul (HQExpr.qz (HQExpr.lvar 0)) (HQExpr.qz (HQExpr.lvar 1))))

def spin_act (q : HQ) (v : HQ) : HQ :=
  ((HQ.mul (HQ.mul q v) (HQ.conj q)) : HQ)

def spin_act_hq_ast (q : HQExpr) (v : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons q (List.cons v List.nil))
      (HQExpr.mul (HQExpr.mul (HQExpr.lvar 0) (HQExpr.lvar 1)) (HQExpr.conj (HQExpr.lvar 0)))

def lyapunov_dV (q : HQ) (dq : HQ) : HQ :=
  ((HQ.mul (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH))) (dot4 q dq)) : HQ)

def lyapunov_dV_hq_ast (q : HQExpr) (dq : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons q (List.cons dq List.nil))
      (HQExpr.mul (HQExpr.constZInt (ZInt.pos (Pos.xO Pos.xH))) (dot4_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1)))

def lyap_fwd (q : HQ) (om : HQ) : HQ :=
  ((lyapunov_dV q
          (HQ.add
            (HQ.mul (HQ.neg (HQ.divPos (HQ.ofZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))) (Pos.xI Pos.xH))) q)
            (HQ.mul om q))) : HQ)

def lyap_fwd_hq_ast (q : HQExpr) (om : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons q (List.cons om List.nil))
      (lyapunov_dV_hq_ast (HQExpr.lvar 0)
        (HQExpr.add
          (HQExpr.mul
            (HQExpr.neg (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))) (Pos.xI Pos.xH)))
            (HQExpr.lvar 0)) (HQExpr.mul (HQExpr.lvar 1) (HQExpr.lvar 0))))

def compass_disc (q : HQ) : HQ :=
  ((HQ.sub (HQ.mul (HQ.ofZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))) (HQ.norm_sq q))
          (HQ.pow (HQ.mul (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH))) (HQ.re q)) 2)) : HQ)

def compass_disc_hq_ast (q : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons q List.nil)
      (HQExpr.sub
        (HQExpr.mul (HQExpr.constZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))) (HQExpr.normSq (HQExpr.lvar 0)))
        (HQExpr.pow (HQExpr.mul (HQExpr.constZInt (ZInt.pos (Pos.xO Pos.xH))) (HQExpr.re (HQExpr.lvar 0))) 2))

def s3_alt (a : HQ) (b : HQ) (c : HQ) : HQ :=
  ((HQ.sub
          (HQ.add
            (HQ.sub (HQ.add (HQ.sub (HQ.mul (HQ.mul a b) c) (HQ.mul (HQ.mul a c) b)) (HQ.mul (HQ.mul b c) a))
              (HQ.mul (HQ.mul b a) c)) (HQ.mul (HQ.mul c a) b)) (HQ.mul (HQ.mul c b) a)) : HQ)

def s3_alt_hq_ast (a : HQExpr) (b : HQExpr) (c : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons a (List.cons b (List.cons c List.nil)))
      (HQExpr.sub
        (HQExpr.add
          (HQExpr.sub
            (HQExpr.add
              (HQExpr.sub (HQExpr.mul (HQExpr.mul (HQExpr.lvar 0) (HQExpr.lvar 1)) (HQExpr.lvar 2))
                (HQExpr.mul (HQExpr.mul (HQExpr.lvar 0) (HQExpr.lvar 2)) (HQExpr.lvar 1)))
              (HQExpr.mul (HQExpr.mul (HQExpr.lvar 1) (HQExpr.lvar 2)) (HQExpr.lvar 0)))
            (HQExpr.mul (HQExpr.mul (HQExpr.lvar 1) (HQExpr.lvar 0)) (HQExpr.lvar 2)))
          (HQExpr.mul (HQExpr.mul (HQExpr.lvar 2) (HQExpr.lvar 0)) (HQExpr.lvar 1)))
        (HQExpr.mul (HQExpr.mul (HQExpr.lvar 2) (HQExpr.lvar 1)) (HQExpr.lvar 0)))

def s4_alt (a : HQ) (b : HQ) (c : HQ) (d : HQ) : HQ :=
  ((HQ.sub (HQ.add (HQ.sub (HQ.mul a (s3_alt b c d)) (HQ.mul b (s3_alt a c d))) (HQ.mul c (s3_alt a b d)))
          (HQ.mul d (s3_alt a b c))) : HQ)

def s4_alt_hq_ast (a : HQExpr) (b : HQExpr) (c : HQExpr) (d : HQExpr) : HQExpr :=
  HQExpr.callDef (List.cons a (List.cons b (List.cons c (List.cons d List.nil))))
      (HQExpr.sub
        (HQExpr.add
          (HQExpr.sub
            (HQExpr.mul (HQExpr.lvar 0) (s3_alt_hq_ast (HQExpr.lvar 1) (HQExpr.lvar 2) (HQExpr.lvar 3)))
            (HQExpr.mul (HQExpr.lvar 1) (s3_alt_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 2) (HQExpr.lvar 3))))
          (HQExpr.mul (HQExpr.lvar 2) (s3_alt_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 3))))
        (HQExpr.mul (HQExpr.lvar 3) (s3_alt_hq_ast (HQExpr.lvar 0) (HQExpr.lvar 1) (HQExpr.lvar 2))))

def k4_1plus3_prime_above_9_4
    (p_w p_x p_y p_z q_w q_x q_y q_z v_x v_y v_z beta f1 f2 f3 f4 vA vB wCut V g : QRat)
    (h_eq_0 : let q : HQ := (HQ.mk q_w q_x q_y q_z); (HQ.Eqv (HQ.norm_sq q) (HQ.ofZInt (ZInt.pos Pos.xH))))
    (h_eq_1 : let f1 : HQ := (HQ.sc f1); let f2 : HQ := (HQ.sc f2); let f3 : HQ := (HQ.sc f3); let f4 : HQ :=
          (HQ.sc f4); (HQ.Eqv (HQ.add (HQ.add (HQ.add f1 f2) f3) f4) (HQ.ofZInt ZInt.zero)))
    (h_eq_2 : let f1 : HQ := (HQ.sc f1); let f2 : HQ := (HQ.sc f2); let f3 : HQ := (HQ.sc f3); let f4 : HQ :=
          (HQ.sc f4);
          (HQ.Eqv (HQ.add (HQ.add (HQ.add (HQ.pow f1 2) (HQ.pow f2 2)) (HQ.pow f3 2)) (HQ.pow f4 2))
            (HQ.ofZInt (ZInt.pos Pos.xH))))
    (h_ge_0 : (QRat.Le QRat.zero vA))
    (h_ge_1 : (QRat.Le QRat.zero vB))
    (h_ge_2 : (QRat.Le QRat.zero wCut))
    (h_ge_3 : (QRat.Le QRat.zero V))
    (h_ge_4 : (QRat.Le QRat.zero g))
    (h_ge_5 : let beta : HQ := (HQ.sc beta);
          (HQ.Ge beta
            (HQ.divPos (HQ.ofZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH))))) (Pos.xO (Pos.xO Pos.xH))))) :
    let beta : HQ := (HQ.sc beta);
    let f1 : HQ := (HQ.sc f1);
    let f2 : HQ := (HQ.sc f2);
    let f3 : HQ := (HQ.sc f3);
    let f4 : HQ := (HQ.sc f4);
    let lap_k4 : HQ :=
        ((HQ.add
            (HQ.add
              (HQ.add
                (HQ.add (HQ.add (HQ.pow (HQ.sub f1 f2) 2) (HQ.pow (HQ.sub f1 f3) 2)) (HQ.pow (HQ.sub f1 f4) 2))
                (HQ.pow (HQ.sub f2 f3) 2)) (HQ.pow (HQ.sub f2 f4) 2)) (HQ.pow (HQ.sub f3 f4) 2)) : HQ);
    (HQ.Ge (HQ.mul beta lap_k4) (HQ.ofZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))) :=
  verify_sos_ge
      (envOf
        (List.cons p_w
          (List.cons p_x
            (List.cons p_y
              (List.cons p_z
                (List.cons q_w
                  (List.cons q_x
                    (List.cons q_y
                      (List.cons q_z
                        (List.cons v_x
                          (List.cons v_y
                            (List.cons v_z
                              (List.cons beta
                              (List.cons f1
                              (List.cons f2
                              (List.cons f3
                              (List.cons f4
                              (List.cons vA
                              (List.cons vB
                              (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
    (HQExpr.letIn
          (HQExpr.add
            (HQExpr.add
              (HQExpr.add
                (HQExpr.add
                  (HQExpr.add (HQExpr.pow (HQExpr.sub (HQExpr.varR 12) (HQExpr.varR 13)) 2)
                    (HQExpr.pow (HQExpr.sub (HQExpr.varR 12) (HQExpr.varR 14)) 2))
                  (HQExpr.pow (HQExpr.sub (HQExpr.varR 12) (HQExpr.varR 15)) 2))
                (HQExpr.pow (HQExpr.sub (HQExpr.varR 13) (HQExpr.varR 14)) 2))
              (HQExpr.pow (HQExpr.sub (HQExpr.varR 13) (HQExpr.varR 15)) 2))
            (HQExpr.pow (HQExpr.sub (HQExpr.varR 14) (HQExpr.varR 15)) 2))
          (HQExpr.mul (HQExpr.varR 11) (HQExpr.lvar 0)))
    (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
    (List.cons
          (Prod.mk (HQExpr.sub (HQExpr.normSq (HQExpr.varHQ 4 5 6 7)) (HQExpr.constZInt (ZInt.pos Pos.xH))) 0)
          (List.cons
            (Prod.mk
              (HQExpr.sub
                (HQExpr.add (HQExpr.add (HQExpr.add (HQExpr.varR 12) (HQExpr.varR 13)) (HQExpr.varR 14))
                  (HQExpr.varR 15)) (HQExpr.constZInt ZInt.zero)) 0)
            (List.cons
              (Prod.mk
                (HQExpr.sub
                  (HQExpr.add
                    (HQExpr.add (HQExpr.add (HQExpr.pow (HQExpr.varR 12) 2) (HQExpr.pow (HQExpr.varR 13) 2))
                      (HQExpr.pow (HQExpr.varR 14) 2)) (HQExpr.pow (HQExpr.varR 15) 2))
                  (HQExpr.constZInt (ZInt.pos Pos.xH))) 0) List.nil)))
    (And.intro
          (@eq_comp_zero
            (envOf
              (List.cons p_w
                (List.cons p_x
                  (List.cons p_y
                    (List.cons p_z
                      (List.cons q_w
                        (List.cons q_x
                          (List.cons q_y
                            (List.cons q_z
                              (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
            (HQExpr.normSq (HQExpr.varHQ 4 5 6 7)) (HQExpr.constZInt (ZInt.pos Pos.xH)) 0 h_eq_0)
          (And.intro
            (@eq_comp_zero
              (envOf
                (List.cons p_w
                  (List.cons p_x
                    (List.cons p_y
                      (List.cons p_z
                        (List.cons q_w
                          (List.cons q_x
                            (List.cons q_y
                              (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
              (HQExpr.add (HQExpr.add (HQExpr.add (HQExpr.varR 12) (HQExpr.varR 13)) (HQExpr.varR 14))
                (HQExpr.varR 15)) (HQExpr.constZInt ZInt.zero) 0 h_eq_1)
            (And.intro
              (@eq_comp_zero
                (envOf
                  (List.cons p_w
                    (List.cons p_x
                      (List.cons p_y
                        (List.cons p_z
                          (List.cons q_w
                            (List.cons q_x
                              (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
                (HQExpr.add
                  (HQExpr.add (HQExpr.add (HQExpr.pow (HQExpr.varR 12) 2) (HQExpr.pow (HQExpr.varR 13) 2))
                    (HQExpr.pow (HQExpr.varR 14) 2)) (HQExpr.pow (HQExpr.varR 15) 2))
                (HQExpr.constZInt (ZInt.pos Pos.xH)) 0 h_eq_2) True.intro)))
    (List.cons (GeAtom.hyp (HQExpr.varR 16))
          (List.cons (GeAtom.hyp (HQExpr.varR 17))
            (List.cons (GeAtom.hyp (HQExpr.varR 18))
              (List.cons (GeAtom.hyp (HQExpr.varR 19))
                (List.cons (GeAtom.hyp (HQExpr.varR 20))
                  (List.cons
                    (GeAtom.hyp
                      (HQExpr.sub (HQExpr.varR 11)
                        (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                          (Pos.xO (Pos.xO Pos.xH)))))
                    (List.cons (GeAtom.prod (HQExpr.varR 16) (HQExpr.varR 16))
                      (List.cons (GeAtom.prod (HQExpr.varR 16) (HQExpr.varR 17))
                        (List.cons (GeAtom.prod (HQExpr.varR 16) (HQExpr.varR 18))
                          (List.cons (GeAtom.prod (HQExpr.varR 16) (HQExpr.varR 19))
                            (List.cons (GeAtom.prod (HQExpr.varR 16) (HQExpr.varR 20))
                              (List.cons
                                (GeAtom.prod (HQExpr.varR 16)
                                (HQExpr.sub (HQExpr.varR 11)
                                (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                                (Pos.xO (Pos.xO Pos.xH)))))
                                (List.cons (GeAtom.prod (HQExpr.varR 17) (HQExpr.varR 17))
                                (List.cons (GeAtom.prod (HQExpr.varR 17) (HQExpr.varR 18))
                                (List.cons (GeAtom.prod (HQExpr.varR 17) (HQExpr.varR 19))
                                (List.cons (GeAtom.prod (HQExpr.varR 17) (HQExpr.varR 20))
                                (List.cons
                                (GeAtom.prod (HQExpr.varR 17)
                                (HQExpr.sub (HQExpr.varR 11)
                                (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                                (Pos.xO (Pos.xO Pos.xH)))))
                                (List.cons (GeAtom.prod (HQExpr.varR 18) (HQExpr.varR 18))
                                (List.cons (GeAtom.prod (HQExpr.varR 18) (HQExpr.varR 19))
                                (List.cons (GeAtom.prod (HQExpr.varR 18) (HQExpr.varR 20))
                                (List.cons
                                (GeAtom.prod (HQExpr.varR 18)
                                (HQExpr.sub (HQExpr.varR 11)
                                (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                                (Pos.xO (Pos.xO Pos.xH)))))
                                (List.cons (GeAtom.prod (HQExpr.varR 19) (HQExpr.varR 19))
                                (List.cons (GeAtom.prod (HQExpr.varR 19) (HQExpr.varR 20))
                                (List.cons
                                (GeAtom.prod (HQExpr.varR 19)
                                (HQExpr.sub (HQExpr.varR 11)
                                (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                                (Pos.xO (Pos.xO Pos.xH))))) List.nil))))))))))))))))))))))))
    (And.intro
          (@ge_from_var_nonneg
            (envOf
              (List.cons p_w
                (List.cons p_x
                  (List.cons p_y
                    (List.cons p_z
                      (List.cons q_w
                        (List.cons q_x
                          (List.cons q_y
                            (List.cons q_z
                              (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 16
            h_ge_0)
          (And.intro
            (@ge_from_var_nonneg
              (envOf
                (List.cons p_w
                  (List.cons p_x
                    (List.cons p_y
                      (List.cons p_z
                        (List.cons q_w
                          (List.cons q_x
                            (List.cons q_y
                              (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 17
              h_ge_1)
            (And.intro
              (@ge_from_var_nonneg
                (envOf
                  (List.cons p_w
                    (List.cons p_x
                      (List.cons p_y
                        (List.cons p_z
                          (List.cons q_w
                            (List.cons q_x
                              (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 18
                h_ge_2)
              (And.intro
                (@ge_from_var_nonneg
                  (envOf
                    (List.cons p_w
                      (List.cons p_x
                        (List.cons p_y
                          (List.cons p_z
                            (List.cons q_w
                              (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 19
                  h_ge_3)
                (And.intro
                  (@ge_from_var_nonneg
                    (envOf
                      (List.cons p_w
                        (List.cons p_x
                          (List.cons p_y
                            (List.cons p_z
                              (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 20
                    h_ge_4)
                  (And.intro
                    (@ge_from_hq_le
                      (envOf
                        (List.cons p_w
                          (List.cons p_x
                            (List.cons p_y
                              (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
                      (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                        (Pos.xO (Pos.xO Pos.xH))) (HQExpr.varR 11) h_ge_5)
                    (And.intro
                      (QRat.mul_nonneg
                        (@ge_from_var_nonneg
                          (envOf
                            (List.cons p_w
                              (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 16
                          h_ge_0)
                        (@ge_from_var_nonneg
                          (envOf
                            (List.cons p_w
                              (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 16
                          h_ge_0))
                      (And.intro
                        (QRat.mul_nonneg
                          (@ge_from_var_nonneg
                            (envOf
                              (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 16
                            h_ge_0)
                          (@ge_from_var_nonneg
                            (envOf
                              (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 17
                            h_ge_1))
                        (And.intro
                          (QRat.mul_nonneg
                            (@ge_from_var_nonneg
                              (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 16
                              h_ge_0)
                            (@ge_from_var_nonneg
                              (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 18
                              h_ge_2))
                          (And.intro
                            (QRat.mul_nonneg
                              (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 16
                                h_ge_0)
                              (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 19
                                h_ge_3))
                            (And.intro
                              (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 16
                                h_ge_0)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 20
                                h_ge_4))
                              (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 16
                                h_ge_0)
                                (@ge_from_hq_le
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
                                (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                                (Pos.xO (Pos.xO Pos.xH))) (HQExpr.varR 11) h_ge_5))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 17
                                h_ge_1)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 17
                                h_ge_1))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 17
                                h_ge_1)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 18
                                h_ge_2))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 17
                                h_ge_1)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 19
                                h_ge_3))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 17
                                h_ge_1)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 20
                                h_ge_4))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 17
                                h_ge_1)
                                (@ge_from_hq_le
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
                                (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                                (Pos.xO (Pos.xO Pos.xH))) (HQExpr.varR 11) h_ge_5))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 18
                                h_ge_2)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 18
                                h_ge_2))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 18
                                h_ge_2)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 19
                                h_ge_3))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 18
                                h_ge_2)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 20
                                h_ge_4))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 18
                                h_ge_2)
                                (@ge_from_hq_le
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
                                (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                                (Pos.xO (Pos.xO Pos.xH))) (HQExpr.varR 11) h_ge_5))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 19
                                h_ge_3)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 19
                                h_ge_3))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 19
                                h_ge_3)
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 20
                                h_ge_4))
                                (And.intro
                                (QRat.mul_nonneg
                                (@ge_from_var_nonneg
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil)))))))))))))))))))))) 19
                                h_ge_3)
                                (@ge_from_hq_le
                                (envOf
                                (List.cons p_w
                                (List.cons p_x
                                (List.cons p_y
                                (List.cons p_z
                                (List.cons q_w
                                (List.cons q_x
                                (List.cons q_y
                                (List.cons q_z
                                (List.cons v_x
                                (List.cons v_y
                                (List.cons v_z
                                (List.cons beta
                                (List.cons f1
                                (List.cons f2
                                (List.cons f3
                                (List.cons f4
                                (List.cons vA
                                (List.cons vB
                                (List.cons wCut (List.cons V (List.cons g List.nil))))))))))))))))))))))
                                (HQExpr.divPos (HQExpr.constZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))
                                (Pos.xO (Pos.xO Pos.xH))) (HQExpr.varR 11) h_ge_5))
                                True.intro))))))))))))))))))))))))
    (List.cons QPoly.zero
          (List.cons
            (QPoly.mk Pos.xH
              (List.cons
                (Prod.mk (List.cons (Prod.mk 11 1) (List.cons (Prod.mk 12 1) List.nil)) (ZInt.neg Pos.xH))
                (List.cons
                  (Prod.mk (List.cons (Prod.mk 11 1) (List.cons (Prod.mk 13 1) List.nil)) (ZInt.neg Pos.xH))
                  (List.cons
                    (Prod.mk (List.cons (Prod.mk 11 1) (List.cons (Prod.mk 14 1) List.nil)) (ZInt.neg Pos.xH))
                    (List.cons
                      (Prod.mk (List.cons (Prod.mk 11 1) (List.cons (Prod.mk 15 1) List.nil))
                        (ZInt.neg Pos.xH)) List.nil)))))
            (List.cons
              (QPoly.mk Pos.xH
                (List.cons
                  (Prod.mk (List.cons (Prod.mk 11 1) List.nil) (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))) List.nil))
              List.nil)))
    List.nil
    (List.cons
          (Prod.mk 5
            (Prod.mk ZInt.zero
              (Prod.mk Pos.xH
                (List.cons
                  (Prod.mk (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))
                    (Prod.mk Pos.xH
                      (QPoly.mk Pos.xH (List.cons (Prod.mk List.nil (ZInt.pos Pos.xH)) List.nil))))
                  List.nil)))) List.nil)
    (Eq.refl Bool.true)

def k4_1plus3_prime_above_9_4_staged : Staged 0
    (forall (_p_w _p_x _p_y _p_z q_w q_x q_y q_z _v_x _v_y _v_z beta f1 f2 f3 f4 vA vB wCut V g : QRat),
      (let q : HQ := (HQ.mk q_w q_x q_y q_z); (HQ.Eqv (HQ.norm_sq q) (HQ.ofZInt (ZInt.pos Pos.xH)))) ->
      (let f1 : HQ := (HQ.sc f1); let f2 : HQ := (HQ.sc f2); let f3 : HQ := (HQ.sc f3); let f4 : HQ :=
        (HQ.sc f4); (HQ.Eqv (HQ.add (HQ.add (HQ.add f1 f2) f3) f4) (HQ.ofZInt ZInt.zero))) ->
      (let f1 : HQ := (HQ.sc f1); let f2 : HQ := (HQ.sc f2); let f3 : HQ := (HQ.sc f3); let f4 : HQ :=
        (HQ.sc f4);
        (HQ.Eqv (HQ.add (HQ.add (HQ.add (HQ.pow f1 2) (HQ.pow f2 2)) (HQ.pow f3 2)) (HQ.pow f4 2))
          (HQ.ofZInt (ZInt.pos Pos.xH)))) -> ((QRat.Le QRat.zero vA)) -> ((QRat.Le QRat.zero vB)) ->
      ((QRat.Le QRat.zero wCut)) -> ((QRat.Le QRat.zero V)) -> ((QRat.Le QRat.zero g)) ->
      (let beta : HQ := (HQ.sc beta);
        (HQ.Ge beta
          (HQ.divPos (HQ.ofZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH))))) (Pos.xO (Pos.xO Pos.xH))))) ->
      (let beta : HQ := (HQ.sc beta); let f1 : HQ := (HQ.sc f1); let f2 : HQ := (HQ.sc f2); let f3 : HQ :=
        (HQ.sc f3); let f4 : HQ := (HQ.sc f4); let lap_k4 : HQ :=
        ((HQ.add
            (HQ.add
              (HQ.add
                (HQ.add (HQ.add (HQ.pow (HQ.sub f1 f2) 2) (HQ.pow (HQ.sub f1 f3) 2)) (HQ.pow (HQ.sub f1 f4) 2))
                (HQ.pow (HQ.sub f2 f3) 2)) (HQ.pow (HQ.sub f2 f4) 2)) (HQ.pow (HQ.sub f3 f4) 2)) : HQ);
        (HQ.Ge (HQ.mul beta lap_k4) (HQ.ofZInt (ZInt.pos (Pos.xI (Pos.xO (Pos.xO Pos.xH)))))))) :=
  Staged.mk k4_1plus3_prime_above_9_4

def prime_norm_multiplicative
    (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z v_x v_y v_z : QRat) :
    let a : HQ := (HQ.mk a_w a_x a_y a_z);
    let b : HQ := (HQ.mk b_w b_x b_y b_z);
    (HQ.Eqv (HQ.norm_sq (HQ.mul a b)) (HQ.mul (HQ.norm_sq a) (HQ.norm_sq b))) :=
  verify_refl_hq
      (envOf
        (List.cons a_w
          (List.cons a_x
            (List.cons a_y
              (List.cons a_z
                (List.cons b_w
                  (List.cons b_x
                    (List.cons b_y
                      (List.cons b_z
                        (List.cons c_w
                          (List.cons c_x
                            (List.cons c_y
                              (List.cons c_z
                              (List.cons v_x (List.cons v_y (List.cons v_z List.nil))))))))))))))))
    (HQExpr.normSq (HQExpr.mul (HQExpr.varHQ 0 1 2 3) (HQExpr.varHQ 4 5 6 7)))
    (HQExpr.mul (HQExpr.normSq (HQExpr.varHQ 0 1 2 3)) (HQExpr.normSq (HQExpr.varHQ 4 5 6 7)))
    (Eq.refl Bool.true)

def prime_norm_multiplicative_staged : Staged 0
    (forall (a_w a_x a_y a_z b_w b_x b_y b_z _c_w _c_x _c_y _c_z _v_x _v_y _v_z : QRat),
      (let a : HQ := (HQ.mk a_w a_x a_y a_z); let b : HQ := (HQ.mk b_w b_x b_y b_z);
        (HQ.Eqv (HQ.norm_sq (HQ.mul a b)) (HQ.mul (HQ.norm_sq a) (HQ.norm_sq b))))) :=
  Staged.mk prime_norm_multiplicative

def ascending_worm_beats_swapped_compass_by_16
    (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z v_x v_y v_z : QRat) :
    let P3 : HQ :=
        ((HQ.quat (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt (ZInt.pos Pos.xH))
            (HQ.ofZInt ZInt.zero)) : HQ);
    let P5 : HQ :=
        ((HQ.quat (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH))) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
            (HQ.ofZInt ZInt.zero)) : HQ);
    let P7 : HQ :=
        ((HQ.quat (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH))) (HQ.ofZInt (ZInt.pos Pos.xH))
            (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt (ZInt.pos Pos.xH))) : HQ);
    let W_asc : HQ := ((HQ.mul (HQ.mul P3 P5) P7) : HQ);
    let W_swp : HQ := ((HQ.mul (HQ.mul P5 P3) P7) : HQ);
    (HQ.Eqv (HQ.sub (HQ.compass_eig W_swp) (HQ.compass_eig W_asc))
          (HQ.ofZInt (ZInt.pos (Pos.xO (Pos.xO (Pos.xO (Pos.xO Pos.xH))))))) :=
  verify_refl_hq
      (envOf
        (List.cons a_w
          (List.cons a_x
            (List.cons a_y
              (List.cons a_z
                (List.cons b_w
                  (List.cons b_x
                    (List.cons b_y
                      (List.cons b_z
                        (List.cons c_w
                          (List.cons c_x
                            (List.cons c_y
                              (List.cons c_z
                              (List.cons v_x (List.cons v_y (List.cons v_z List.nil))))))))))))))))
    (HQExpr.letIn
          (HQExpr.quat (HQExpr.constZInt (ZInt.pos Pos.xH)) (HQExpr.constZInt (ZInt.pos Pos.xH))
            (HQExpr.constZInt (ZInt.pos Pos.xH)) (HQExpr.constZInt ZInt.zero))
          (HQExpr.letIn
            (HQExpr.quat (HQExpr.constZInt (ZInt.pos (Pos.xO Pos.xH))) (HQExpr.constZInt (ZInt.pos Pos.xH))
              (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero))
            (HQExpr.letIn
              (HQExpr.quat (HQExpr.constZInt (ZInt.pos (Pos.xO Pos.xH))) (HQExpr.constZInt (ZInt.pos Pos.xH))
                (HQExpr.constZInt (ZInt.pos Pos.xH)) (HQExpr.constZInt (ZInt.pos Pos.xH)))
              (HQExpr.letIn (HQExpr.mul (HQExpr.mul (HQExpr.lvar 2) (HQExpr.lvar 1)) (HQExpr.lvar 0))
                (HQExpr.letIn (HQExpr.mul (HQExpr.mul (HQExpr.lvar 2) (HQExpr.lvar 3)) (HQExpr.lvar 1))
                  (HQExpr.sub (HQExpr.compassEig (HQExpr.lvar 0)) (HQExpr.compassEig (HQExpr.lvar 1))))))))
    (HQExpr.constZInt (ZInt.pos (Pos.xO (Pos.xO (Pos.xO (Pos.xO Pos.xH))))))
    (Eq.refl Bool.true)

def ascending_worm_beats_swapped_compass_by_16_staged : Staged 0
    (forall (_a_w _a_x _a_y _a_z _b_w _b_x _b_y _b_z _c_w _c_x _c_y _c_z _v_x _v_y _v_z : QRat),
      (let P3 : HQ :=
        ((HQ.quat (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt (ZInt.pos Pos.xH))
            (HQ.ofZInt ZInt.zero)) : HQ); let P5 : HQ :=
        ((HQ.quat (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH))) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
            (HQ.ofZInt ZInt.zero)) : HQ); let P7 : HQ :=
        ((HQ.quat (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH))) (HQ.ofZInt (ZInt.pos Pos.xH))
            (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt (ZInt.pos Pos.xH))) : HQ); let W_asc : HQ :=
        ((HQ.mul (HQ.mul P3 P5) P7) : HQ); let W_swp : HQ := ((HQ.mul (HQ.mul P5 P3) P7) : HQ);
        (HQ.Eqv (HQ.sub (HQ.compass_eig W_swp) (HQ.compass_eig W_asc))
          (HQ.ofZInt (ZInt.pos (Pos.xO (Pos.xO (Pos.xO (Pos.xO Pos.xH))))))))) :=
  Staged.mk ascending_worm_beats_swapped_compass_by_16

def pinch_16d_norm_explode
    (q_w q_x q_y q_z omega_x omega_y omega_z gamma z1_r z1_i z2_r z2_i z3_r z3_i r8_w r8_x r8_y r8_z r mu x y :
          QRat)
    (_h_ge_0 : (QRat.Le QRat.zero gamma))
    (_h_ge_1 : (QRat.Le QRat.zero mu)) :
    let z0 : HQ :=
        ((HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)) :
          HQ);
    (HQ.Eqv
          (sed_norm_diff
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)
              (HQ.ofZInt (ZInt.pos Pos.xH))) z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH))
              (HQ.ofZInt ZInt.zero)) z0 z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH))
              (HQ.ofZInt ZInt.zero)) z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)
              (HQ.neg (HQ.ofZInt (ZInt.pos Pos.xH)))))
          (HQ.neg (HQ.ofZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))))) :=
  verify_refl_hq
      (envOf
        (List.cons q_w
          (List.cons q_x
            (List.cons q_y
              (List.cons q_z
                (List.cons omega_x
                  (List.cons omega_y
                    (List.cons omega_z
                      (List.cons gamma
                        (List.cons z1_r
                          (List.cons z1_i
                            (List.cons z2_r
                              (List.cons z2_i
                              (List.cons z3_r
                              (List.cons z3_i
                              (List.cons r8_w
                              (List.cons r8_x
                              (List.cons r8_y
                              (List.cons r8_z
                              (List.cons r
                              (List.cons mu (List.cons x (List.cons y List.nil)))))))))))))))))))))))
    (HQExpr.letIn
          (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
            (HQExpr.constZInt ZInt.zero))
          (sed_norm_diff_hq_ast
            (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
              (HQExpr.constZInt (ZInt.pos Pos.xH))) (HQExpr.lvar 0)
            (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
              (HQExpr.constZInt (ZInt.pos Pos.xH)) (HQExpr.constZInt ZInt.zero)) (HQExpr.lvar 0)
            (HQExpr.lvar 0)
            (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
              (HQExpr.constZInt (ZInt.pos Pos.xH)) (HQExpr.constZInt ZInt.zero)) (HQExpr.lvar 0)
            (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
              (HQExpr.neg (HQExpr.constZInt (ZInt.pos Pos.xH))))))
    (HQExpr.neg (HQExpr.constZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))))
    (Eq.refl Bool.true)

def pinch_16d_norm_explode_staged : Staged 0
    (forall
      (_q_w _q_x _q_y _q_z _omega_x _omega_y _omega_z gamma _z1_r _z1_i _z2_r _z2_i _z3_r _z3_i _r8_w _r8_x _r8_y _r8_z _r mu _x _y
        : QRat), ((QRat.Le QRat.zero gamma)) -> ((QRat.Le QRat.zero mu)) ->
      (let z0 : HQ :=
        ((HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)) :
          HQ);
        (HQ.Eqv
          (sed_norm_diff
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)
              (HQ.ofZInt (ZInt.pos Pos.xH))) z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH))
              (HQ.ofZInt ZInt.zero)) z0 z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH))
              (HQ.ofZInt ZInt.zero)) z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)
              (HQ.neg (HQ.ofZInt (ZInt.pos Pos.xH)))))
          (HQ.neg (HQ.ofZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))))))) :=
  Staged.mk pinch_16d_norm_explode

def pinch_8d_assoc_explode
    (q_w q_x q_y q_z omega_x omega_y omega_z gamma z1_r z1_i z2_r z2_i z3_r z3_i r8_w r8_x r8_y r8_z r mu x y :
          QRat)
    (_h_ge_0 : (QRat.Le QRat.zero gamma))
    (_h_ge_1 : (QRat.Le QRat.zero mu)) :
    let r8 : HQ := (HQ.mk r8_w r8_x r8_y r8_z);
    let z0 : HQ :=
        ((HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)) :
          HQ);
    let ocL : HQ :=
        ((oct_assoc_l
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
              (HQ.ofZInt ZInt.zero)) z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH))
              (HQ.ofZInt ZInt.zero)) z0 z0 r8) : HQ);
    let ocR : HQ :=
        ((oct_assoc_r
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
              (HQ.ofZInt ZInt.zero)) z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH))
              (HQ.ofZInt ZInt.zero)) z0 z0 r8) : HQ);
    (HQ.Eqv (HQ.add (HQ.norm_sq ocL) (HQ.norm_sq ocR))
          (HQ.mul (HQ.ofZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))) (HQ.norm_sq r8))) :=
  verify_refl_hq
      (envOf
        (List.cons q_w
          (List.cons q_x
            (List.cons q_y
              (List.cons q_z
                (List.cons omega_x
                  (List.cons omega_y
                    (List.cons omega_z
                      (List.cons gamma
                        (List.cons z1_r
                          (List.cons z1_i
                            (List.cons z2_r
                              (List.cons z2_i
                              (List.cons z3_r
                              (List.cons z3_i
                              (List.cons r8_w
                              (List.cons r8_x
                              (List.cons r8_y
                              (List.cons r8_z
                              (List.cons r
                              (List.cons mu (List.cons x (List.cons y List.nil)))))))))))))))))))))))
    (HQExpr.letIn
          (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
            (HQExpr.constZInt ZInt.zero))
          (HQExpr.letIn
            (oct_assoc_l_hq_ast
              (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt (ZInt.pos Pos.xH))
                (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)) (HQExpr.lvar 0)
              (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
                (HQExpr.constZInt (ZInt.pos Pos.xH)) (HQExpr.constZInt ZInt.zero)) (HQExpr.lvar 0)
              (HQExpr.lvar 0) (HQExpr.varHQ 14 15 16 17))
            (HQExpr.letIn
              (oct_assoc_r_hq_ast
                (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt (ZInt.pos Pos.xH))
                  (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)) (HQExpr.lvar 1)
                (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
                  (HQExpr.constZInt (ZInt.pos Pos.xH)) (HQExpr.constZInt ZInt.zero)) (HQExpr.lvar 1)
                (HQExpr.lvar 1) (HQExpr.varHQ 14 15 16 17))
              (HQExpr.add (HQExpr.normSq (HQExpr.lvar 1)) (HQExpr.normSq (HQExpr.lvar 0))))))
    (HQExpr.mul (HQExpr.constZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH))))
          (HQExpr.normSq (HQExpr.varHQ 14 15 16 17)))
    (Eq.refl Bool.true)

def pinch_8d_assoc_explode_staged : Staged 0
    (forall
      (_q_w _q_x _q_y _q_z _omega_x _omega_y _omega_z gamma _z1_r _z1_i _z2_r _z2_i _z3_r _z3_i r8_w r8_x r8_y r8_z _r mu _x _y
        : QRat), ((QRat.Le QRat.zero gamma)) -> ((QRat.Le QRat.zero mu)) ->
      (let r8 : HQ := (HQ.mk r8_w r8_x r8_y r8_z); let z0 : HQ :=
        ((HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)) :
          HQ); let ocL : HQ :=
        ((oct_assoc_l
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
              (HQ.ofZInt ZInt.zero)) z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH))
              (HQ.ofZInt ZInt.zero)) z0 z0 r8) : HQ); let ocR : HQ :=
        ((oct_assoc_r
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
              (HQ.ofZInt ZInt.zero)) z0
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH))
              (HQ.ofZInt ZInt.zero)) z0 z0 r8) : HQ);
        (HQ.Eqv (HQ.add (HQ.norm_sq ocL) (HQ.norm_sq ocR))
          (HQ.mul (HQ.ofZInt (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))) (HQ.norm_sq r8))))) :=
  Staged.mk pinch_8d_assoc_explode

def lyapunov_4d_exact_split
    (q_w q_x q_y q_z omega_x omega_y omega_z gamma z1_r z1_i z2_r z2_i z3_r z3_i r8_w r8_x r8_y r8_z r mu x y :
          QRat)
    (_h_ge_0 : (QRat.Le QRat.zero gamma))
    (_h_ge_1 : (QRat.Le QRat.zero mu)) :
    let q : HQ := (HQ.mk q_w q_x q_y q_z);
    let omega : HQ := (HQ.mk QRat.zero omega_x omega_y omega_z);
    let gamma : HQ := (HQ.sc gamma);
    let dq : HQ := ((HQ.add (HQ.mul (HQ.neg gamma) q) (HQ.mul omega q)) : HQ);
    let dV : HQ :=
        ((HQ.mul (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH)))
            (HQ.add
              (HQ.add (HQ.add (HQ.mul (HQ.re q) (HQ.re dq)) (HQ.mul (HQ.qx q) (HQ.qx dq)))
                (HQ.mul (HQ.qy q) (HQ.qy dq))) (HQ.mul (HQ.qz q) (HQ.qz dq)))) : HQ);
    (HQ.Eqv dV (HQ.mul (HQ.mul (HQ.neg (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH)))) gamma) (HQ.norm_sq q))) :=
  verify_refl_hq
      (envOf
        (List.cons q_w
          (List.cons q_x
            (List.cons q_y
              (List.cons q_z
                (List.cons omega_x
                  (List.cons omega_y
                    (List.cons omega_z
                      (List.cons gamma
                        (List.cons z1_r
                          (List.cons z1_i
                            (List.cons z2_r
                              (List.cons z2_i
                              (List.cons z3_r
                              (List.cons z3_i
                              (List.cons r8_w
                              (List.cons r8_x
                              (List.cons r8_y
                              (List.cons r8_z
                              (List.cons r
                              (List.cons mu (List.cons x (List.cons y List.nil)))))))))))))))))))))))
    (HQExpr.letIn
          (HQExpr.add (HQExpr.mul (HQExpr.neg (HQExpr.varR 7)) (HQExpr.varHQ 0 1 2 3))
            (HQExpr.mul (HQExpr.varPure 4 5 6) (HQExpr.varHQ 0 1 2 3)))
          (HQExpr.letIn
            (HQExpr.mul (HQExpr.constZInt (ZInt.pos (Pos.xO Pos.xH)))
              (HQExpr.add
                (HQExpr.add
                  (HQExpr.add (HQExpr.mul (HQExpr.re (HQExpr.varHQ 0 1 2 3)) (HQExpr.re (HQExpr.lvar 0)))
                    (HQExpr.mul (HQExpr.qx (HQExpr.varHQ 0 1 2 3)) (HQExpr.qx (HQExpr.lvar 0))))
                  (HQExpr.mul (HQExpr.qy (HQExpr.varHQ 0 1 2 3)) (HQExpr.qy (HQExpr.lvar 0))))
                (HQExpr.mul (HQExpr.qz (HQExpr.varHQ 0 1 2 3)) (HQExpr.qz (HQExpr.lvar 0))))) (HQExpr.lvar 0)))
    (HQExpr.mul (HQExpr.mul (HQExpr.neg (HQExpr.constZInt (ZInt.pos (Pos.xO Pos.xH)))) (HQExpr.varR 7))
          (HQExpr.normSq (HQExpr.varHQ 0 1 2 3)))
    (Eq.refl Bool.true)

def lyapunov_4d_exact_split_staged : Staged 0
    (forall
      (q_w q_x q_y q_z omega_x omega_y omega_z gamma _z1_r _z1_i _z2_r _z2_i _z3_r _z3_i _r8_w _r8_x _r8_y _r8_z _r mu _x _y
        : QRat), ((QRat.Le QRat.zero gamma)) -> ((QRat.Le QRat.zero mu)) ->
      (let q : HQ := (HQ.mk q_w q_x q_y q_z); let omega : HQ :=
        (HQ.mk QRat.zero omega_x omega_y omega_z); let gamma : HQ := (HQ.sc gamma); let dq : HQ :=
        ((HQ.add (HQ.mul (HQ.neg gamma) q) (HQ.mul omega q)) : HQ); let dV : HQ :=
        ((HQ.mul (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH)))
            (HQ.add
              (HQ.add (HQ.add (HQ.mul (HQ.re q) (HQ.re dq)) (HQ.mul (HQ.qx q) (HQ.qx dq)))
                (HQ.mul (HQ.qy q) (HQ.qy dq))) (HQ.mul (HQ.qz q) (HQ.qz dq)))) : HQ);
        (HQ.Eqv dV (HQ.mul (HQ.mul (HQ.neg (HQ.ofZInt (ZInt.pos (Pos.xO Pos.xH)))) gamma) (HQ.norm_sq q))))) :=
  Staged.mk lyapunov_4d_exact_split

def ftn2_compass_sos
    (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z d_w d_x d_y d_z q_w q_x q_y q_z p_w p_x p_y p_z om_x om_y
          om_z : QRat) :
    let q : HQ := (HQ.mk q_w q_x q_y q_z);
    (HQ.Ge (compass_disc q) (HQ.ofZInt ZInt.zero)) :=
  verify_sos_ge
      (envOf
        (List.cons a_w
          (List.cons a_x
            (List.cons a_y
              (List.cons a_z
                (List.cons b_w
                  (List.cons b_x
                    (List.cons b_y
                      (List.cons b_z
                        (List.cons c_w
                          (List.cons c_x
                            (List.cons c_y
                              (List.cons c_z
                              (List.cons d_w
                              (List.cons d_x
                              (List.cons d_y
                              (List.cons d_z
                              (List.cons q_w
                              (List.cons q_x
                              (List.cons q_y
                              (List.cons q_z
                              (List.cons p_w
                              (List.cons p_x
                              (List.cons p_y
                              (List.cons p_z
                              (List.cons om_x
                              (List.cons om_y (List.cons om_z List.nil))))))))))))))))))))))))))))
    (compass_disc_hq_ast (HQExpr.varHQ 16 17 18 19))
    (HQExpr.constZInt ZInt.zero)
    List.nil
    True.intro
    List.nil
    True.intro
    List.nil
    (List.cons
          (Prod.mk (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))
            (Prod.mk Pos.xH
              (QPoly.mk Pos.xH
                (List.cons (Prod.mk (List.cons (Prod.mk 17 1) List.nil) (ZInt.pos Pos.xH)) List.nil))))
          (List.cons
            (Prod.mk (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))
              (Prod.mk Pos.xH
                (QPoly.mk Pos.xH
                  (List.cons (Prod.mk (List.cons (Prod.mk 18 1) List.nil) (ZInt.pos Pos.xH)) List.nil))))
            (List.cons
              (Prod.mk (ZInt.pos (Pos.xO (Pos.xO Pos.xH)))
                (Prod.mk Pos.xH
                  (QPoly.mk Pos.xH
                    (List.cons (Prod.mk (List.cons (Prod.mk 19 1) List.nil) (ZInt.pos Pos.xH)) List.nil))))
              List.nil)))
    List.nil
    (Eq.refl Bool.true)

def ftn2_compass_sos_staged : Staged 5
    (forall
      (_a_w _a_x _a_y _a_z _b_w _b_x _b_y _b_z _c_w _c_x _c_y _c_z _d_w _d_x _d_y _d_z q_w q_x q_y q_z _p_w _p_x _p_y _p_z _om_x
        _om_y _om_z : QRat),
      (let q : HQ := (HQ.mk q_w q_x q_y q_z); (HQ.Ge (compass_disc q) (HQ.ofZInt ZInt.zero)))) :=
  Staged.mk ftn2_compass_sos

def ftn2_s4_refolds
    (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z d_w d_x d_y d_z q_w q_x q_y q_z p_w p_x p_y p_z om_x om_y
          om_z : QRat) :
    let a : HQ := (HQ.mk a_w a_x a_y a_z);
    let b : HQ := (HQ.mk b_w b_x b_y b_z);
    let c : HQ := (HQ.mk c_w c_x c_y c_z);
    let d : HQ := (HQ.mk d_w d_x d_y d_z);
    (HQ.Eqv (s4_alt a b c d)
          (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero))) :=
  verify_refl_hq
      (envOf
        (List.cons a_w
          (List.cons a_x
            (List.cons a_y
              (List.cons a_z
                (List.cons b_w
                  (List.cons b_x
                    (List.cons b_y
                      (List.cons b_z
                        (List.cons c_w
                          (List.cons c_x
                            (List.cons c_y
                              (List.cons c_z
                              (List.cons d_w
                              (List.cons d_x
                              (List.cons d_y
                              (List.cons d_z
                              (List.cons q_w
                              (List.cons q_x
                              (List.cons q_y
                              (List.cons q_z
                              (List.cons p_w
                              (List.cons p_x
                              (List.cons p_y
                              (List.cons p_z
                              (List.cons om_x
                              (List.cons om_y (List.cons om_z List.nil))))))))))))))))))))))))))))
    (s4_alt_hq_ast (HQExpr.varHQ 0 1 2 3) (HQExpr.varHQ 4 5 6 7) (HQExpr.varHQ 8 9 10 11)
          (HQExpr.varHQ 12 13 14 15))
    (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)
          (HQExpr.constZInt ZInt.zero))
    (Eq.refl Bool.true)

def ftn2_s4_refolds_staged : Staged 5
    (forall
      (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z d_w d_x d_y d_z _q_w _q_x _q_y _q_z _p_w _p_x _p_y _p_z _om_x
        _om_y _om_z : QRat),
      (let a : HQ := (HQ.mk a_w a_x a_y a_z); let b : HQ := (HQ.mk b_w b_x b_y b_z); let c : HQ :=
        (HQ.mk c_w c_x c_y c_z); let d : HQ := (HQ.mk d_w d_x d_y d_z);
        (HQ.Eqv (s4_alt a b c d)
          (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)))))
    :=
  Staged.mk ftn2_s4_refolds

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
def ftn2_laver_self_dist
    (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z d_w d_x d_y d_z q_w q_x q_y q_z p_w p_x p_y p_z om_x om_y
          om_z : QRat) :
    let a : HQ := (HQ.mk a_w a_x a_y a_z);
    let b : HQ := (HQ.mk b_w b_x b_y b_z);
    let c : HQ := (HQ.mk c_w c_x c_y c_z);
    (HQ.Eqv (spin_act (spin_act a b) (spin_act a c))
          (HQ.mul (HQ.mul (HQ.norm_sq a) (HQ.norm_sq a)) (spin_act a (spin_act b c)))) :=
  verify_refl_hq
      (envOf
        (List.cons a_w
          (List.cons a_x
            (List.cons a_y
              (List.cons a_z
                (List.cons b_w
                  (List.cons b_x
                    (List.cons b_y
                      (List.cons b_z
                        (List.cons c_w
                          (List.cons c_x
                            (List.cons c_y
                              (List.cons c_z
                              (List.cons d_w
                              (List.cons d_x
                              (List.cons d_y
                              (List.cons d_z
                              (List.cons q_w
                              (List.cons q_x
                              (List.cons q_y
                              (List.cons q_z
                              (List.cons p_w
                              (List.cons p_x
                              (List.cons p_y
                              (List.cons p_z
                              (List.cons om_x
                              (List.cons om_y (List.cons om_z List.nil))))))))))))))))))))))))))))
    (spin_act_hq_ast (spin_act_hq_ast (HQExpr.varHQ 0 1 2 3) (HQExpr.varHQ 4 5 6 7))
          (spin_act_hq_ast (HQExpr.varHQ 0 1 2 3) (HQExpr.varHQ 8 9 10 11)))
    (HQExpr.mul (HQExpr.mul (HQExpr.normSq (HQExpr.varHQ 0 1 2 3)) (HQExpr.normSq (HQExpr.varHQ 0 1 2 3)))
          (spin_act_hq_ast (HQExpr.varHQ 0 1 2 3)
            (spin_act_hq_ast (HQExpr.varHQ 4 5 6 7) (HQExpr.varHQ 8 9 10 11))))
    (Eq.refl Bool.true)

def ftn2_laver_self_dist_staged : Staged 5
    (forall
      (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z _d_w _d_x _d_y _d_z _q_w _q_x _q_y _q_z _p_w _p_x _p_y _p_z _om_x
        _om_y _om_z : QRat),
      (let a : HQ := (HQ.mk a_w a_x a_y a_z); let b : HQ := (HQ.mk b_w b_x b_y b_z); let c : HQ :=
        (HQ.mk c_w c_x c_y c_z);
        (HQ.Eqv (spin_act (spin_act a b) (spin_act a c))
          (HQ.mul (HQ.mul (HQ.norm_sq a) (HQ.norm_sq a)) (spin_act a (spin_act b c)))))) :=
  Staged.mk ftn2_laver_self_dist

def ftn2_hopf_s1_fiber
    (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z d_w d_x d_y d_z q_w q_x q_y q_z p_w p_x p_y p_z om_x om_y
          om_z : QRat) :
    let q : HQ := (HQ.mk q_w q_x q_y q_z);
    let p : HQ := (HQ.mk p_w p_x p_y p_z);
    let u_ph : HQ := ((HQ.quat (HQ.re p) (HQ.qx p) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)) : HQ);
    (HQ.Eqv
          (spin_act (HQ.mul q u_ph)
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
              (HQ.ofZInt ZInt.zero)))
          (HQ.mul (HQ.norm_sq u_ph)
            (spin_act q
              (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
                (HQ.ofZInt ZInt.zero))))) :=
  verify_refl_hq
      (envOf
        (List.cons a_w
          (List.cons a_x
            (List.cons a_y
              (List.cons a_z
                (List.cons b_w
                  (List.cons b_x
                    (List.cons b_y
                      (List.cons b_z
                        (List.cons c_w
                          (List.cons c_x
                            (List.cons c_y
                              (List.cons c_z
                              (List.cons d_w
                              (List.cons d_x
                              (List.cons d_y
                              (List.cons d_z
                              (List.cons q_w
                              (List.cons q_x
                              (List.cons q_y
                              (List.cons q_z
                              (List.cons p_w
                              (List.cons p_x
                              (List.cons p_y
                              (List.cons p_z
                              (List.cons om_x
                              (List.cons om_y (List.cons om_z List.nil))))))))))))))))))))))))))))
    (HQExpr.letIn
          (HQExpr.quat (HQExpr.re (HQExpr.varHQ 20 21 22 23)) (HQExpr.qx (HQExpr.varHQ 20 21 22 23))
            (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero))
          (spin_act_hq_ast (HQExpr.mul (HQExpr.varHQ 16 17 18 19) (HQExpr.lvar 0))
            (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt (ZInt.pos Pos.xH))
              (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero))))
    (HQExpr.letIn
          (HQExpr.quat (HQExpr.re (HQExpr.varHQ 20 21 22 23)) (HQExpr.qx (HQExpr.varHQ 20 21 22 23))
            (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero))
          (HQExpr.mul (HQExpr.normSq (HQExpr.lvar 0))
            (spin_act_hq_ast (HQExpr.varHQ 16 17 18 19)
              (HQExpr.quat (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt (ZInt.pos Pos.xH))
                (HQExpr.constZInt ZInt.zero) (HQExpr.constZInt ZInt.zero)))))
    (Eq.refl Bool.true)

def ftn2_hopf_s1_fiber_staged : Staged 5
    (forall
      (_a_w _a_x _a_y _a_z _b_w _b_x _b_y _b_z _c_w _c_x _c_y _c_z _d_w _d_x _d_y _d_z q_w q_x q_y q_z p_w p_x p_y p_z _om_x
        _om_y _om_z : QRat),
      (let q : HQ := (HQ.mk q_w q_x q_y q_z); let p : HQ := (HQ.mk p_w p_x p_y p_z); let u_ph : HQ :=
        ((HQ.quat (HQ.re p) (HQ.qx p) (HQ.ofZInt ZInt.zero) (HQ.ofZInt ZInt.zero)) : HQ);
        (HQ.Eqv
          (spin_act (HQ.mul q u_ph)
            (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
              (HQ.ofZInt ZInt.zero)))
          (HQ.mul (HQ.norm_sq u_ph)
            (spin_act q
              (HQ.quat (HQ.ofZInt ZInt.zero) (HQ.ofZInt (ZInt.pos Pos.xH)) (HQ.ofZInt ZInt.zero)
                (HQ.ofZInt ZInt.zero))))))) :=
  Staged.mk ftn2_hopf_s1_fiber

def ftn2_lyap_sink_sos
    (a_w a_x a_y a_z b_w b_x b_y b_z c_w c_x c_y c_z d_w d_x d_y d_z q_w q_x q_y q_z p_w p_x p_y p_z om_x om_y
          om_z : QRat) :
    let q : HQ := (HQ.mk q_w q_x q_y q_z);
    let om : HQ := (HQ.mk QRat.zero om_x om_y om_z);
    (HQ.Ge (HQ.neg (lyap_fwd q om)) (HQ.ofZInt ZInt.zero)) :=
  verify_sos_ge
      (envOf
        (List.cons a_w
          (List.cons a_x
            (List.cons a_y
              (List.cons a_z
                (List.cons b_w
                  (List.cons b_x
                    (List.cons b_y
                      (List.cons b_z
                        (List.cons c_w
                          (List.cons c_x
                            (List.cons c_y
                              (List.cons c_z
                              (List.cons d_w
                              (List.cons d_x
                              (List.cons d_y
                              (List.cons d_z
                              (List.cons q_w
                              (List.cons q_x
                              (List.cons q_y
                              (List.cons q_z
                              (List.cons p_w
                              (List.cons p_x
                              (List.cons p_y
                              (List.cons p_z
                              (List.cons om_x
                              (List.cons om_y (List.cons om_z List.nil))))))))))))))))))))))))))))
    (HQExpr.neg (lyap_fwd_hq_ast (HQExpr.varHQ 16 17 18 19) (HQExpr.varPure 24 25 26)))
    (HQExpr.constZInt ZInt.zero)
    List.nil
    True.intro
    List.nil
    True.intro
    List.nil
    (List.cons
          (Prod.mk (ZInt.pos (Pos.xO (Pos.xO (Pos.xO Pos.xH))))
            (Prod.mk (Pos.xI Pos.xH)
              (QPoly.mk Pos.xH
                (List.cons (Prod.mk (List.cons (Prod.mk 16 1) List.nil) (ZInt.pos Pos.xH)) List.nil))))
          (List.cons
            (Prod.mk (ZInt.pos (Pos.xO (Pos.xO (Pos.xO Pos.xH))))
              (Prod.mk (Pos.xI Pos.xH)
                (QPoly.mk Pos.xH
                  (List.cons (Prod.mk (List.cons (Prod.mk 17 1) List.nil) (ZInt.pos Pos.xH)) List.nil))))
            (List.cons
              (Prod.mk (ZInt.pos (Pos.xO (Pos.xO (Pos.xO Pos.xH))))
                (Prod.mk (Pos.xI Pos.xH)
                  (QPoly.mk Pos.xH
                    (List.cons (Prod.mk (List.cons (Prod.mk 18 1) List.nil) (ZInt.pos Pos.xH)) List.nil))))
              (List.cons
                (Prod.mk (ZInt.pos (Pos.xO (Pos.xO (Pos.xO Pos.xH))))
                  (Prod.mk (Pos.xI Pos.xH)
                    (QPoly.mk Pos.xH
                      (List.cons (Prod.mk (List.cons (Prod.mk 19 1) List.nil) (ZInt.pos Pos.xH)) List.nil))))
                List.nil))))
    List.nil
    (Eq.refl Bool.true)

def ftn2_lyap_sink_sos_staged : Staged 5
    (forall
      (_a_w _a_x _a_y _a_z _b_w _b_x _b_y _b_z _c_w _c_x _c_y _c_z _d_w _d_x _d_y _d_z q_w q_x q_y q_z _p_w _p_x _p_y _p_z om_x
        om_y om_z : QRat),
      (let q : HQ := (HQ.mk q_w q_x q_y q_z); let om : HQ := (HQ.mk QRat.zero om_x om_y om_z);
        (HQ.Ge (HQ.neg (lyap_fwd q om)) (HQ.ofZInt ZInt.zero)))) :=
  Staged.mk ftn2_lyap_sink_sos

def polarized_dn_completeness : (P : Type 0) -> Not0
    (Not0 (N1.Sum P (Not0 P))) :=
  fun P h =>
    h (@N1.Sum.inr P (Not0 P) (fun (p : P) => h (@N1.Sum.inl P (Not0 P) p)))

def CompassPinch_U0 : Type 0 :=
  N1.Pair (N1.PropLift.{0} prime_norm_multiplicative_staged.prop)
      (N1.Pair
        (N1.PropLift.{0} ascending_worm_beats_swapped_compass_by_16_staged.prop)
        (N1.Pair (N1.PropLift.{0} pinch_16d_norm_explode_staged.prop)
          (N1.Pair (N1.PropLift.{0} pinch_8d_assoc_explode_staged.prop)
            (N1.PropLift.{0} lyapunov_4d_exact_split_staged.prop))))

def compass_pinch_witness : CompassPinch_U0 :=
  ⟨N1.PropLift.mk prime_norm_multiplicative_staged.proof,
    ⟨N1.PropLift.mk ascending_worm_beats_swapped_compass_by_16_staged.proof,
      ⟨N1.PropLift.mk pinch_16d_norm_explode_staged.proof,
        ⟨N1.PropLift.mk pinch_8d_assoc_explode_staged.proof,
          N1.PropLift.mk lyapunov_4d_exact_split_staged.proof⟩⟩⟩⟩

def RussianDollStack_U4 : Type 5 :=
  N1.Pair (Type 4) (N1.Pair (Type 3) (N1.Pair (Type 2) (Type 1)))

def ftn_russian_doll_u4 : RussianDollStack_U4 :=
  ⟨Type 3, ⟨Type 2, ⟨Type 1, Type 0⟩⟩⟩

def ftn_theorem :
    N1.Pair CompassPinch_U0
        (N1.Pair
          ((P : Type 0) -> Not0 (Not0 (N1.Sum P (Not0 P))))
          RussianDollStack_U4) :=
  ⟨compass_pinch_witness,
    ⟨polarized_dn_completeness, ftn_russian_doll_u4⟩⟩

def ftn_theorem_staged := N1.atStage 4 ftn_theorem

def NPos.{nu_u} : Polar.{nu_u} -> Type nu_u :=
  fun X => N1.fst X

def NNeg.{nu_u} : Polar.{nu_u} -> Type nu_u :=
  fun X => N1.fst (N1.snd X)

def NClash.{nu_u} :
    (X : Polar.{nu_u}) ->
    NPos.{nu_u} X ->
    NNeg.{nu_u} X ->
    N1.Empty :=
  fun X => N1.snd (N1.snd X)

def Morphism.{nu_u} : Polar.{nu_u} -> Polar.{nu_u} -> Type nu_u :=
  fun X Y =>
    N1.Sig (NPos.{nu_u} X -> NPos.{nu_u} Y)
        (fun (f : NPos.{nu_u} X -> NPos.{nu_u} Y) => N1.Sig
          (NNeg.{nu_u} Y -> NNeg.{nu_u} X)
          (fun (b : NNeg.{nu_u} Y -> NNeg.{nu_u} X) =>
            (p : NPos.{nu_u} X) ->
            (r : NNeg.{nu_u} Y) -> N1.Eq N1.Empty
            (NClash.{nu_u} Y (f p) r) (NClash.{nu_u} X p (b r))))

def DN.{nu_u} : Type nu_u -> Type nu_u :=
  fun P => Refutation.{nu_u} (Refutation.{nu_u} P)

-- 6 Irreducible Primitives {𝒩⊤, 𝒩⊥, 𝒩⊗, 𝒩∘, 𝒩↑, 𝒩▸}:
def NTop : Polar.{0} :=
  ⟨N1.Unit, ⟨N1.Empty, fun (_ : N1.Unit) e => e⟩⟩

def NDual.{nu_u} :
    Polar.{nu_u} ->
    Polar.{nu_u} :=
  fun X =>
    ⟨NNeg.{nu_u} X,
      ⟨NPos.{nu_u} X,
        fun r p => NClash.{nu_u} X p r⟩⟩

def NTensor.{nu_u} :
    Polar.{nu_u} ->
    Polar.{nu_u} ->
    Polar.{nu_u} :=
  fun X Y =>
    ⟨N1.Pair (NPos.{nu_u} X)
        (NPos.{nu_u} Y),
      ⟨N1.Sum (NNeg.{nu_u} X)
          (NNeg.{nu_u} Y),
        fun p s =>
          @N1.sum_ind (NNeg.{nu_u} X)
              (NNeg.{nu_u} Y)
              (fun
                (_ : N1.Sum (NNeg.{nu_u} X)
                  (NNeg.{nu_u} Y)) => N1.Empty) s
              (fun
                (nx : NNeg.{nu_u} X) =>
                NClash.{nu_u} X (N1.fst p) nx)
              (fun
                (ny : NNeg.{nu_u} Y) =>
                NClash.{nu_u} Y (N1.snd p) ny)⟩⟩

-- [PROVED | CertMLTT | U(u + 1)] 𝒩Id
def NId.{nu_u} :
    (X : Polar.{nu_u}) ->
    Morphism.{nu_u} X X :=
  fun X =>
    ⟨fun p => p,
      ⟨fun r => r,
        fun p r =>
          @N1.Eq.refl N1.Empty
              (NClash.{nu_u} X
                ((fun (p1 : NPos.{nu_u} X) => p1) p) r)⟩⟩

def NId_staged.{nu_u} := N1.atStage 6 NId.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] 𝒩∘
def NComp.{nu_u} :
    (X : Polar.{nu_u}) ->
    (Y : Polar.{nu_u}) ->
    (Z : Polar.{nu_u}) ->
    Morphism.{nu_u} X Y ->
    Morphism.{nu_u} Y Z ->
    Morphism.{nu_u} X Z :=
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
          N1.eq_ind N1.Empty (NClash.{nu_u} Y (f1 p) (b2 s))
              (fun (e : N1.Empty)
                (_ : N1.Eq N1.Empty
                  (NClash.{nu_u} Y (f1 p) (b2 s)) e) => N1.Eq
                N1.Empty (NClash.{nu_u} Z (f2 (f1 p)) s) e)
              (c2 (f1 p) s) (NClash.{nu_u} X p (b1 (b2 s)))
              (c1 p (b2 s))⟩⟩

def NComp_staged.{nu_u} := N1.atStage 6 NComp.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] 𝒩⊥→
def NDualMap.{nu_u} :
    (X : Polar.{nu_u}) ->
    (Y : Polar.{nu_u}) ->
    Morphism.{nu_u} X Y ->
    Morphism.{nu_u}
        (NDual.{nu_u} Y)
        (NDual.{nu_u} X) :=
  fun X Y m =>
    let f := (N1.fst m);
    let b := (N1.fst (N1.snd m));
    let c := (N1.snd (N1.snd m));
    ⟨b,
      ⟨f,
        fun r p =>
          N1.eq_ind N1.Empty (NClash.{nu_u} Y (f p) r)
              (fun (e : N1.Empty)
                (_ : N1.Eq N1.Empty
                  (NClash.{nu_u} Y (f p) r) e) => N1.Eq
                N1.Empty e (NClash.{nu_u} Y (f p) r))
              (@N1.Eq.refl N1.Empty (NClash.{nu_u} Y (f p) r))
              (NClash.{nu_u} X p (b r)) (c p r)⟩⟩

def NDualMap_staged.{nu_u} := N1.atStage 6
    NDualMap.{nu_u}

-- Cross-universe elevator `𝒩↑.{u} : 𝒩.{u} -> 𝒩.{u + 1}`:
def Lift.{nu_u} :
    Polar.{nu_u} ->
    Polar.{max 1 (nu_u + 1)} :=
  fun X =>
    ⟨N1.Pair (Type nu_u) (NPos.{nu_u} X),
      ⟨N1.Pair (Type nu_u) (NNeg.{nu_u} X),
        fun p r => NClash.{nu_u} X (N1.snd p) (N1.snd r)⟩⟩

-- Strict forward stage reflection `𝒩▸.{u}` (`s < t`, excluding circular `s < s`):
def StageAdd : Nat -> Nat -> Nat :=
  fun a b =>
    N1.nat_ind (fun (_ : Nat) => Nat) a b (fun (nk : Nat) (ih : (fun (_ : Nat) => Nat) nk) => Nat.succ ih)

def StageLT : Nat -> Nat -> Type 0 :=
  fun s t => N1.Sig Nat (fun (g : Nat) => N1.Eq Nat (Nat.succ (StageAdd g s)) t)

def StageGuard.{nu_u} :
    Nat ->
    Nat ->
    Polar.{nu_u} ->
    Polar.{nu_u} :=
  fun s t X =>
    ⟨N1.Pair (StageLT s t)
        (NPos.{nu_u} X),
      ⟨N1.Sum (Refutation.{0} (StageLT s t))
          (NNeg.{nu_u} X),
        fun p r =>
          @N1.sum_ind (Refutation.{0} (StageLT s t))
              (NNeg.{nu_u} X)
              (fun
                (_ : N1.Sum (Refutation.{0} (StageLT s t))
                  (NNeg.{nu_u} X)) => N1.Empty) r
              (fun (nlt : Refutation.{0} (StageLT s t)) => nlt (N1.fst p))
              (fun
                (nx : NNeg.{nu_u} X) =>
                NClash.{nu_u} X (N1.snd p) nx)⟩⟩

def stage_add_succ_r :
    (a : Nat) ->
    (b : Nat) ->
    N1.Eq Nat (StageAdd a (Nat.succ b)) (Nat.succ (StageAdd a b)) :=
  fun a b =>
    N1.nat_ind
        (fun (x : Nat) => N1.Eq Nat (StageAdd x (Nat.succ b))
          (Nat.succ (StageAdd x b))) a
        (@N1.Eq.refl Nat (StageAdd 0 (Nat.succ b)))
        (fun (x : Nat)
          (ih :
            (fun (x1 : Nat) => N1.Eq Nat (StageAdd x1 (Nat.succ b))
              (Nat.succ (StageAdd x1 b))) x) => N1.eq_ind Nat
          (StageAdd x (Nat.succ b))
          (fun (y : Nat) (_ : N1.Eq Nat (StageAdd x (Nat.succ b)) y) => N1.Eq Nat
            (Nat.succ (StageAdd x (Nat.succ b))) (Nat.succ y))
          (@N1.Eq.refl Nat (Nat.succ (StageAdd x (Nat.succ b))))
          (Nat.succ (StageAdd x b)) ih)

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
        (fun (k : Nat) (_ : N1.Eq Nat (Nat.succ a) k) => N1.Eq Nat a (stage_pred k))
        (@N1.Eq.refl Nat a) (Nat.succ b) h

def stage_lt_unshift :
    (s : Nat) ->
    (t : Nat) ->
    StageLT (Nat.succ s) (Nat.succ t) ->
    StageLT s t :=
  fun s t h =>
    let g := (N1.fst h);
    let e1 := (stage_succ_inj (StageAdd g (Nat.succ s)) t (N1.snd h));
    ⟨g,
      N1.eq_ind Nat (StageAdd g (Nat.succ s))
          (fun (y : Nat) (_ : N1.Eq Nat (StageAdd g (Nat.succ s)) y) => N1.Eq Nat y t) e1
          (Nat.succ (StageAdd g s)) (stage_add_succ_r g s)⟩

-- [PROVED | CertMLTT | U(0)] 𝒩▸_irreflexive
def StageGuard_irreflexive :
    (s : Nat) -> StageLT s s -> N1.Empty :=
  fun s =>
    N1.nat_ind (fun (n : Nat) => StageLT n n -> N1.Empty) s
        (fun (h : StageLT 0 0) => stage_zero_ne_succ
          (StageAdd (N1.fst h) 0) (N1.snd h))
        (fun (n : Nat) (ih : (fun (n1 : Nat) => StageLT n1 n1 -> N1.Empty) n)
          (h : StageLT (Nat.succ n) (Nat.succ n)) => ih
          (stage_lt_unshift n n h))

def StageGuard_irreflexive_staged := N1.atStage 6
    StageGuard_irreflexive

-- Derived core (`𝒩₀`, `𝒩⊕`, elevator-dual commutation, `𝒩Build`, `𝒩Kill`):
def NZero : Polar.{0} :=
  NDual.{0}
      NTop

def NPlus.{nu_u} :
    Polar.{nu_u} ->
    Polar.{nu_u} ->
    Polar.{nu_u} :=
  fun X Y =>
    NDual.{nu_u}
        (NTensor.{nu_u}
          (NDual.{nu_u} X)
          (NDual.{nu_u} Y))

-- [PROVED | CertMLTT | U(u + 2)] 𝒩↑_commutes_dual
def Lift_commutes_dual.{nu_u} :
    (X : Polar.{nu_u}) ->
    N1.Pair
        (N1.Eq (Type (max 1 (nu_u + 1)))
          (NPos.{max 1 (nu_u + 1)}
            (Lift.{nu_u}
              (NDual.{nu_u} X)))
          (NPos.{max 1 (nu_u + 1)}
            (NDual.{max 1 (nu_u + 1)}
              (Lift.{nu_u} X))))
        (N1.Eq (Type (max 1 (nu_u + 1)))
          (NNeg.{max 1 (nu_u + 1)}
            (Lift.{nu_u}
              (NDual.{nu_u} X)))
          (NNeg.{max 1 (nu_u + 1)}
            (NDual.{max 1 (nu_u + 1)}
              (Lift.{nu_u} X)))) :=
  fun X =>
    ⟨@N1.Eq.refl (Type (max 1 (nu_u + 1)))
        (NPos.{max 1 (nu_u + 1)}
          (Lift.{nu_u}
            (NDual.{nu_u} X))),
      @N1.Eq.refl (Type (max 1 (nu_u + 1)))
          (NNeg.{max 1 (nu_u + 1)}
            (Lift.{nu_u}
              (NDual.{nu_u} X)))⟩

def Lift_commutes_dual_staged.{nu_u} := N1.atStage 6
    Lift_commutes_dual.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] 𝒩Build
def NBuild.{nu_u} :
    (X : Polar.{nu_u}) ->
    (Y : Polar.{nu_u}) ->
    Morphism.{nu_u} X Y ->
    (DN.{nu_u}
          (NPos.{nu_u} Y) ->
          NPos.{nu_u} Y) ->
    DN.{nu_u} (NPos.{nu_u} X) ->
    NPos.{nu_u} Y :=
  fun X Y m stab nn_px =>
    stab
        (fun
          (npy : Refutation.{nu_u}
            (NPos.{nu_u} Y)) => nn_px
          (fun (px : NPos.{nu_u} X) => npy ((N1.fst m) px)))

def NBuild_staged.{nu_u} := N1.atStage 6 NBuild.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] 𝒩Kill
def NKill.{nu_u} :
    (X : Polar.{nu_u}) ->
    (Y : Polar.{nu_u}) ->
    Morphism.{nu_u} X Y ->
    DN.{nu_u} (NPos.{nu_u} X) ->
    Refutation.{nu_u} (NNeg.{nu_u} Y) :=
  fun X Y m nn_px ny =>
    nn_px
        (fun
          (px : NPos.{nu_u} X) =>
          NClash.{nu_u} Y ((N1.fst m) px) ny)

def NKill_staged.{nu_u} := N1.atStage 6 NKill.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] unrefutable_u0_proves_pi01
-- Unrefutable `U(0)` classifier decides `Pi^0_1`:
def unrefutable_u0_proves_pi01.{nu_u} :
    (check : Nat -> N1.Bool) ->
    (Prov0_Neg : Type nu_u) ->
    (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (check n) N1.Bool.bfalse) -> Prov0_Neg) ->
    Refutation.{nu_u} Prov0_Neg ->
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
def IsEmptyObj.{nu_u} : Polar.{nu_u} -> Type nu_u :=
  fun X =>
    N1.Pair (Refutation.{nu_u} (NPos.{nu_u} X))
        (Refutation.{nu_u} (NNeg.{nu_u} X))

def IsPosOnly.{nu_u} : Polar.{nu_u} -> Type nu_u :=
  fun X =>
    Refutation.{nu_u} (NNeg.{nu_u} X)

def IsSubSing.{nu_u} : Polar.{nu_u} -> Type nu_u :=
  fun X =>
    N1.Pair
        ((a : NPos.{nu_u} X) ->
          (b : NPos.{nu_u} X) -> N1.Eq
          (NPos.{nu_u} X) a b)
        ((a : NNeg.{nu_u} X) ->
          (b : NNeg.{nu_u} X) -> N1.Eq
          (NNeg.{nu_u} X) a b)

def Nswap2 :
    Morphism.{0}
        (NPlus.{0}
          NTop
          NTop)
        (NPlus.{0}
          NTop
          NTop) :=
  ⟨fun s =>
      @N1.sum_ind
          (NNeg.{0}
            (NDual.{0}
              NTop))
          (NNeg.{0}
            (NDual.{0}
              NTop))
          (fun
            (_ : N1.Sum
              (NNeg.{0}
                (NDual.{0}
                  NTop))
              (NNeg.{0}
                (NDual.{0}
                  NTop))) => N1.Sum N1.Unit N1.Unit) s
          (fun
            (xl : NNeg.{0}
              (NDual.{0}
                NTop)) => @N1.Sum.inr N1.Unit N1.Unit
            N1.Unit.tt)
          (fun
            (xr : NNeg.{0}
              (NDual.{0}
                NTop)) => @N1.Sum.inl N1.Unit N1.Unit
            N1.Unit.tt),
    ⟨fun r => r,
      fun p r =>
        N1.empty_elim
            (N1.Eq N1.Empty
              (NClash.{0}
                (NPlus.{0}
                  NTop
                  NTop)
                ((fun
                    (s : NPos.{0}
                      (NPlus.{0}
                        NTop
                        NTop)) => @N1.sum_ind
                    (NNeg.{0}
                      (NDual.{0}
                        NTop))
                    (NNeg.{0}
                      (NDual.{0}
                        NTop))
                    (fun
                      (_ : N1.Sum
                        (NNeg.{0}
                          (NDual.{0}
                            NTop))
                        (NNeg.{0}
                          (NDual.{0}
                            NTop))) => N1.Sum N1.Unit
                      N1.Unit) s
                    (fun
                      (xl : NNeg.{0}
                        (NDual.{0}
                          NTop)) => @N1.Sum.inr N1.Unit
                      N1.Unit N1.Unit.tt)
                    (fun
                      (xr : NNeg.{0}
                        (NDual.{0}
                          NTop)) => @N1.Sum.inl N1.Unit
                      N1.Unit N1.Unit.tt)) p) r)
              (NClash.{0}
                (NPlus.{0}
                  NTop
                  NTop) p
                ((fun
                    (r1 : NNeg.{0}
                      (NPlus.{0}
                        NTop
                        NTop)) => r1) r))) (N1.fst r)⟩⟩

-- [PROVED | CertMLTT | U(1)] 𝒩_generators_irreducible
def N_generators_irreducible :
    N1.Pair
        (Refutation.{0}
          (IsEmptyObj.{0} NTop))
        (N1.Pair
          (Refutation.{0}
            (IsPosOnly.{0} NZero))
          (N1.Pair
            (Refutation.{0}
              (IsSubSing.{0}
                (NPlus.{0}
                  NTop
                  NTop)))
            (N1.Pair
              (N1.Pair
                (Refutation.{0}
                  (N1.Eq (N1.Sum N1.Unit N1.Unit)
                    ((N1.fst Nswap2)
                      (@N1.Sum.inl
                        (NNeg.{0}
                          (NDual.{0}
                            NTop))
                        (NNeg.{0}
                          (NDual.{0}
                            NTop)) N1.Unit.tt))
                    (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
                (N1.Eq (N1.Sum N1.Unit N1.Unit)
                  ((N1.fst
                      (NComp.{0}
                        (NPlus.{0}
                          NTop
                          NTop)
                        (NPlus.{0}
                          NTop
                          NTop)
                        (NPlus.{0}
                          NTop
                          NTop)
                        Nswap2
                        Nswap2))
                    (@N1.Sum.inl
                      (NNeg.{0}
                        (NDual.{0}
                          NTop))
                      (NNeg.{0}
                        (NDual.{0}
                          NTop)) N1.Unit.tt))
                  (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
              (N1.Pair
                (Refutation.{1}
                  (IsSubSing.{1}
                    (Lift.{0}
                      NTop)))
                ((s : Nat) -> N1.Pair
                  (Refutation.{0}
                    (IsEmptyObj.{0}
                      (StageGuard.{0} s
                        (Nat.succ s) NTop)))
                  (Refutation.{0}
                    (Morphism.{0}
                      (StageGuard.{0} s
                        (Nat.succ s) NTop)
                      (StageGuard.{0} s s
                        NTop)))))))) :=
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
                  (NNeg.{0}
                    (NDual.{0}
                      NTop))
                  (NNeg.{0}
                    (NDual.{0}
                      NTop)) N1.Unit.tt)
                (@N1.Sum.inr
                  (NNeg.{0}
                    (NDual.{0}
                      NTop))
                  (NNeg.{0}
                    (NDual.{0}
                      NTop)) N1.Unit.tt)),
        ⟨⟨fun e =>
              N1.eq_ind (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inr N1.Unit N1.Unit N1.Unit.tt)
                  (fun (s : N1.Sum N1.Unit N1.Unit)
                    (_ : N1.Eq (N1.Sum N1.Unit N1.Unit) (@N1.Sum.inr N1.Unit N1.Unit N1.Unit.tt) s) =>
                    @N1.sum_ind N1.Unit N1.Unit (fun (_ : N1.Sum N1.Unit N1.Unit) => Type 0) s
                    (fun (xl : N1.Unit) => N1.Empty) (fun (xr : N1.Unit) => N1.Unit)) N1.Unit.tt
                  (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt) e,
            @N1.Eq.refl (N1.Sum N1.Unit N1.Unit)
                ((N1.fst
                    (NComp.{0}
                      (NPlus.{0}
                        NTop
                        NTop)
                      (NPlus.{0}
                        NTop
                        NTop)
                      (NPlus.{0}
                        NTop
                        NTop)
                      Nswap2
                      Nswap2))
                  (@N1.Sum.inl
                    (NNeg.{0}
                      (NDual.{0}
                        NTop))
                    (NNeg.{0}
                      (NDual.{0}
                        NTop)) N1.Unit.tt))⟩,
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
                        (_ : Type 0) => NPos.{0}
                        NTop) N1.Unit N1.Unit.tt)
                    (@N1.Sig.mk (Type 0)
                      (fun
                        (_ : Type 0) => NPos.{0}
                        NTop) N1.Empty N1.Unit.tt)),
            fun s =>
              ⟨fun h =>
                  (N1.fst h)
                      (@N1.Sig.mk (StageLT s (Nat.succ s))
                        (fun
                          (_ : StageLT s (Nat.succ s)) =>
                          NPos.{0}
                          NTop)
                        (@N1.Sig.mk Nat
                          (fun (g : Nat) => N1.Eq Nat (Nat.succ (StageAdd g s))
                            (Nat.succ s)) 0 (@N1.Eq.refl Nat (Nat.succ (StageAdd 0 s))))
                        N1.Unit.tt),
                fun m =>
                  StageGuard_irreflexive s
                      (N1.fst
                        ((N1.fst m)
                          (@N1.Sig.mk (StageLT s (Nat.succ s))
                            (fun
                              (_ : StageLT s (Nat.succ s)) =>
                              NPos.{0}
                              NTop)
                            (@N1.Sig.mk Nat
                              (fun (g : Nat) => N1.Eq Nat (Nat.succ (StageAdd g s))
                                (Nat.succ s)) 0
                              (@N1.Eq.refl Nat (Nat.succ (StageAdd 0 s))))
                            N1.Unit.tt)))⟩⟩⟩⟩⟩⟩

def N_generators_irreducible_staged := N1.atStage 6
    N_generators_irreducible

def N_U.{nu_u} : Polar.{max 1 (nu_u + 1)} :=
  ⟨Type nu_u, ⟨Refutation.{max 1 (nu_u + 1)} (Type nu_u), fun A nA => nA A⟩⟩

def travel (s : Nat) : (n : Nat) → N1.NatLt s (Nat.succ (StageAdd n s)) :=
  Nat.rec (N1.NatLe.refl (Nat.succ s))
    (fun n h => N1.NatLe.step _ (Nat.succ (StageAdd n s)) h)

def asLater {s t : Nat} (d : StageLT s t) : N1.NatLt s t :=
  N1.eq_ind Nat (Nat.succ (StageAdd (N1.fst d) s)) (fun n _ => N1.NatLt s n)
    (travel s (N1.fst d)) t (N1.snd d)

def testify.{i} {s t : Nat} {P : Type i} (gap : StageLT s t) (p : N1.Staged s P) :
    N1.Pair (StageLT s t) (N1.Staged t P) :=
  ⟨gap,N1.Staged.reflect (asLater gap) p⟩

-- --- STAGE 6 (ALL UNIVERSES `u`): 6-Primitive Polarized Chu & Stage-Modal Algebra ---

-- [PROVED | CertReflected] ftn1_root from ftn_theorem (Stage 4 -> Stage 6)
def ftn1_root_staged : N1.Staged 6
    (N1.Pair CompassPinch_U0
      (N1.Pair
        ((P : Type 0) -> Not0 (Not0 (N1.Sum P (Not0 P))))
        RussianDollStack_U4)) :=
  N1.Staged.reflect (N1.NatLe.step 5 5 (N1.NatLe.refl 5)) ftn_theorem_staged

def ftn1_root : N1.Pair CompassPinch_U0
    (N1.Pair
      ((P : Type 0) -> Not0 (Not0 (N1.Sum P (Not0 P))))
      RussianDollStack_U4) :=
  N1.Staged.proof ftn1_root_staged

-- [PROVED | CertReflected] hq_compass from ftn2_compass_sos (Stage 5 -> Stage 6)
def hq_compass_staged : N1.Staged 6 (N1.PropLift.{0} ftn2_compass_sos_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk ftn2_compass_sos_staged.proof))

def hq_compass : N1.PropLift.{0} ftn2_compass_sos_staged.prop :=
  N1.Staged.proof hq_compass_staged

-- [PROVED | CertReflected] hq_s4 from ftn2_s4_refolds (Stage 5 -> Stage 6)
def hq_s4_staged : N1.Staged 6 (N1.PropLift.{0} ftn2_s4_refolds_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk ftn2_s4_refolds_staged.proof))

def hq_s4 : N1.PropLift.{0} ftn2_s4_refolds_staged.prop :=
  N1.Staged.proof hq_s4_staged

-- [PROVED | CertReflected] hq_laver from ftn2_laver_self_dist (Stage 5 -> Stage 6)
def hq_laver_staged : N1.Staged 6 (N1.PropLift.{0} ftn2_laver_self_dist_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk ftn2_laver_self_dist_staged.proof))

def hq_laver : N1.PropLift.{0} ftn2_laver_self_dist_staged.prop :=
  N1.Staged.proof hq_laver_staged

-- [PROVED | CertReflected] hq_hopf from ftn2_hopf_s1_fiber (Stage 5 -> Stage 6)
def hq_hopf_staged : N1.Staged 6 (N1.PropLift.{0} ftn2_hopf_s1_fiber_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk ftn2_hopf_s1_fiber_staged.proof))

def hq_hopf : N1.PropLift.{0} ftn2_hopf_s1_fiber_staged.prop :=
  N1.Staged.proof hq_hopf_staged

-- [PROVED | CertReflected] hq_sink from ftn2_lyap_sink_sos (Stage 5 -> Stage 6)
def hq_sink_staged : N1.Staged 6 (N1.PropLift.{0} ftn2_lyap_sink_sos_staged.prop) :=
  N1.Staged.reflect (N1.NatLe.refl 6)
      (N1.Staged.mk (N1.PropLift.mk ftn2_lyap_sink_sos_staged.proof))

def hq_sink : N1.PropLift.{0} ftn2_lyap_sink_sos_staged.prop :=
  N1.Staged.proof hq_sink_staged

-- Stage-6 Unified Core Record (FTN1 `ftn_theorem` + 4D HQ Spine + `𝒩_U.{0}`):
def HQ_V2_Bundle : Type 0 :=
  N1.Pair (N1.PropLift.{0} k4_1plus3_prime_above_9_4_staged.prop)
      (N1.Pair (N1.PropLift.{0} ftn2_compass_sos_staged.prop)
        (N1.Pair (N1.PropLift.{0} ftn2_s4_refolds_staged.prop)
          (N1.Pair (N1.PropLift.{0} ftn2_laver_self_dist_staged.prop)
            (N1.Pair (N1.PropLift.{0} ftn2_hopf_s1_fiber_staged.prop)
              (N1.PropLift.{0} ftn2_lyap_sink_sos_staged.prop)))))

-- [PROVED | CertMLTT | U(2)] ftn_v2_stage6_core
def ftn_v2_stage6_core :
    N1.Pair (N1.PropWitness.{_, 0} ftn_theorem)
        (N1.Pair HQ_V2_Bundle Polar.{1}) :=
  ⟨@N1.PropWitness.witness.{_, 0} _ ftn_theorem,
    ⟨⟨N1.PropLift.mk k4_1plus3_prime_above_9_4_staged.proof,
        ⟨N1.PropLift.mk ftn2_compass_sos_staged.proof,
          ⟨N1.PropLift.mk ftn2_s4_refolds_staged.proof,
            ⟨N1.PropLift.mk ftn2_laver_self_dist_staged.proof,
              ⟨N1.PropLift.mk ftn2_hopf_s1_fiber_staged.proof,
                N1.PropLift.mk ftn2_lyap_sink_sos_staged.proof⟩⟩⟩⟩⟩,
      N_U.{0}⟩⟩

def ftn_v2_stage6_core_staged := N1.atStage 6 ftn_v2_stage6_core

-- [PARADOX PROBE BLOCKED] 𝒩_girard_all_u : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PARADOX PROBE BLOCKED] 𝒩_cannot_drop : Type mismatch: inferred type is not convertible/subtype of expected type

-- [LOB ARROW-OF-TIME GUARD BLOCKED] 𝒩_lob_stage6 : stage 6 cannot reflect stage 6 (requires s < t)

-- --- STAGE 7: Culminating Synthesis (`ftn_v2_theorem`) ---

-- [PROVED | CertReflected] ref_stage6 from ftn_v2_stage6_core (Stage 6 -> Stage 7)
def ref_stage6_staged : N1.Staged 7
    (N1.Pair (N1.PropWitness.{_, 0} ftn_theorem)
      (N1.Pair HQ_V2_Bundle Polar.{1})) :=
  N1.Staged.reflect (N1.NatLe.refl 7) ftn_v2_stage6_core_staged

def ref_stage6 : N1.Pair (N1.PropWitness.{_, 0} ftn_theorem)
    (N1.Pair HQ_V2_Bundle Polar.{1}) :=
  N1.Staged.proof ref_stage6_staged

-- [PROVED | CertMLTT | U(0)] ftn_v2_consistent
def ftn_v2_consistent :
    Refutation.{0}
        (Morphism.{0}
          NTop NZero) :=
  fun m => (N1.fst m) N1.Unit.tt

def ftn_v2_consistent_staged := N1.atStage 7 ftn_v2_consistent

-- [PROVED | CertMLTT | U(0)] ftn_v2_explosion
def ftn_v2_explosion :
    Morphism.{0} NZero
        NTop :=
  ⟨fun e =>
      N1.empty_elim
          (NPos.{0}
            NTop) e,
    ⟨fun e =>
        N1.empty_elim
            (NNeg.{0}
              NZero) e,
      fun e r =>
        N1.empty_elim
            (N1.Eq N1.Empty
              (NClash.{0}
                NTop
                ((fun
                    (e1 : NPos.{0}
                      NZero) => N1.empty_elim
                    (NPos.{0}
                      NTop) e1) e) r)
              (NClash.{0}
                NZero e
                ((fun
                    (e1 : NNeg.{0}
                      NTop) => N1.empty_elim
                    (NNeg.{0}
                      NZero) e1) r))) e⟩⟩

def ftn_v2_explosion_staged := N1.atStage 7 ftn_v2_explosion

-- [PROVED | CertMLTT | U(0)] ftn_v2_theorem
def ftn_v2_theorem :
    N1.Pair (N1.PropWitness.{_, 0} ftn_v2_stage6_core)
        (N1.Pair
          (Refutation.{0}
            (Morphism.{0}
              NTop
              NZero))
          (Morphism.{0}
            NZero NTop))
        :=
  ⟨@N1.PropWitness.witness.{_, 0} _ ftn_v2_stage6_core,
    ⟨ftn_v2_consistent, ftn_v2_explosion⟩⟩

def ftn_v2_theorem_staged := N1.atStage 7 ftn_v2_theorem

-- [PARADOX PROBE BLOCKED] ftn_v2_girard_blocked : Type mismatch: inferred type is not convertible/subtype of expected type

-- [LOB ARROW-OF-TIME GUARD BLOCKED] ftn_v2_lob_blocked : stage 7 cannot reflect stage 7 (requires s < t)

-- [PROVED | CertReflected] irreducible from 𝒩_generators_irreducible (Stage 6 -> Stage 8)
def irreducible_staged : N1.Staged 8
    (N1.Pair
      (Refutation.{0}
        (IsEmptyObj.{0} NTop))
      (N1.Pair
        (Refutation.{0}
          (IsPosOnly.{0} NZero))
        (N1.Pair
          (Refutation.{0}
            (IsSubSing.{0}
              (NPlus.{0}
                NTop
                NTop)))
          (N1.Pair
            (N1.Pair
              (Refutation.{0}
                (N1.Eq (N1.Sum N1.Unit N1.Unit)
                  ((N1.fst Nswap2)
                    (@N1.Sum.inl
                      (NNeg.{0}
                        (NDual.{0}
                          NTop))
                      (NNeg.{0}
                        (NDual.{0}
                          NTop)) N1.Unit.tt))
                  (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
              (N1.Eq (N1.Sum N1.Unit N1.Unit)
                ((N1.fst
                    (NComp.{0}
                      (NPlus.{0}
                        NTop
                        NTop)
                      (NPlus.{0}
                        NTop
                        NTop)
                      (NPlus.{0}
                        NTop
                        NTop)
                      Nswap2
                      Nswap2))
                  (@N1.Sum.inl
                    (NNeg.{0}
                      (NDual.{0}
                        NTop))
                    (NNeg.{0}
                      (NDual.{0}
                        NTop)) N1.Unit.tt))
                (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
            (N1.Pair
              (Refutation.{1}
                (IsSubSing.{1}
                  (Lift.{0}
                    NTop)))
              ((s : Nat) -> N1.Pair
                (Refutation.{0}
                  (IsEmptyObj.{0}
                    (StageGuard.{0} s
                      (Nat.succ s) NTop)))
                (Refutation.{0}
                  (Morphism.{0}
                    (StageGuard.{0} s
                      (Nat.succ s) NTop)
                    (StageGuard.{0} s s
                      NTop))))))))) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7))
      N_generators_irreducible_staged

def irreducible : N1.Pair
    (Refutation.{0}
      (IsEmptyObj.{0} NTop))
    (N1.Pair
      (Refutation.{0}
        (IsPosOnly.{0} NZero))
      (N1.Pair
        (Refutation.{0}
          (IsSubSing.{0}
            (NPlus.{0}
              NTop
              NTop)))
        (N1.Pair
          (N1.Pair
            (Refutation.{0}
              (N1.Eq (N1.Sum N1.Unit N1.Unit)
                ((N1.fst Nswap2)
                  (@N1.Sum.inl
                    (NNeg.{0}
                      (NDual.{0}
                        NTop))
                    (NNeg.{0}
                      (NDual.{0}
                        NTop)) N1.Unit.tt))
                (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
            (N1.Eq (N1.Sum N1.Unit N1.Unit)
              ((N1.fst
                  (NComp.{0}
                    (NPlus.{0}
                      NTop
                      NTop)
                    (NPlus.{0}
                      NTop
                      NTop)
                    (NPlus.{0}
                      NTop
                      NTop)
                    Nswap2
                    Nswap2))
                (@N1.Sum.inl
                  (NNeg.{0}
                    (NDual.{0}
                      NTop))
                  (NNeg.{0}
                    (NDual.{0}
                      NTop)) N1.Unit.tt))
              (@N1.Sum.inl N1.Unit N1.Unit N1.Unit.tt)))
          (N1.Pair
            (Refutation.{1}
              (IsSubSing.{1}
                (Lift.{0}
                  NTop)))
            ((s : Nat) -> N1.Pair
              (Refutation.{0}
                (IsEmptyObj.{0}
                  (StageGuard.{0} s
                    (Nat.succ s) NTop)))
              (Refutation.{0}
                (Morphism.{0}
                  (StageGuard.{0} s
                    (Nat.succ s) NTop)
                  (StageGuard.{0} s s
                    NTop)))))))) :=
  N1.Staged.proof irreducible_staged

-- [PROVED | CertReflected] closure from ftn_v2_theorem (Stage 7 -> Stage 8)
def closure_staged : N1.Staged 8
    (N1.Pair (N1.PropWitness.{_, 0} ftn_v2_stage6_core)
      (N1.Pair
        (Refutation.{0}
          (Morphism.{0}
            NTop NZero))
        (Morphism.{0} NZero
          NTop))) :=
  N1.Staged.reflect (N1.NatLe.refl 8) ftn_v2_theorem_staged

def closure : N1.Pair (N1.PropWitness.{_, 0} ftn_v2_stage6_core)
    (N1.Pair
      (Refutation.{0}
        (Morphism.{0}
          NTop NZero))
      (Morphism.{0} NZero
        NTop)) :=
  N1.Staged.proof closure_staged

-- [PROVED | CertReflected] elevator from 𝒩↑_commutes_dual (Stage 6 -> Stage 8)
def elevator_staged.{nu_u} : N1.Staged 8
    ((X : Polar.{nu_u}) -> N1.Pair
      (N1.Eq (Type (max 1 (nu_u + 1)))
        (NPos.{max 1 (nu_u + 1)}
          (Lift.{nu_u}
            (NDual.{nu_u} X)))
        (NPos.{max 1 (nu_u + 1)}
          (NDual.{max 1 (nu_u + 1)}
            (Lift.{nu_u} X))))
      (N1.Eq (Type (max 1 (nu_u + 1)))
        (NNeg.{max 1 (nu_u + 1)}
          (Lift.{nu_u}
            (NDual.{nu_u} X)))
        (NNeg.{max 1 (nu_u + 1)}
          (NDual.{max 1 (nu_u + 1)}
            (Lift.{nu_u} X))))) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7))
      Lift_commutes_dual_staged.{nu_u}

def elevator.{nu_u} : (X : Polar.{nu_u}) -> N1.Pair
    (N1.Eq (Type (max 1 (nu_u + 1)))
      (NPos.{max 1 (nu_u + 1)}
        (Lift.{nu_u}
          (NDual.{nu_u} X)))
      (NPos.{max 1 (nu_u + 1)}
        (NDual.{max 1 (nu_u + 1)}
          (Lift.{nu_u} X))))
    (N1.Eq (Type (max 1 (nu_u + 1)))
      (NNeg.{max 1 (nu_u + 1)}
        (Lift.{nu_u}
          (NDual.{nu_u} X)))
      (NNeg.{max 1 (nu_u + 1)}
        (NDual.{max 1 (nu_u + 1)}
          (Lift.{nu_u} X)))) :=
  N1.Staged.proof elevator_staged.{nu_u}

-- [PROVED | CertReflected] pi01 from unrefutable_u0_proves_pi01 (Stage 6 -> Stage 8)
def pi01_staged.{nu_u} : N1.Staged 8
    ((check : Nat -> N1.Bool) -> (Prov0_Neg : Type nu_u) ->
      (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (check n) N1.Bool.bfalse) -> Prov0_Neg) ->
      Refutation.{nu_u} Prov0_Neg -> (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue) :=
  N1.Staged.reflect
      (N1.NatLe.step 7 7 (N1.NatLe.refl 7)) unrefutable_u0_proves_pi01_staged.{nu_u}

def pi01.{nu_u} : (check : Nat -> N1.Bool) -> (Prov0_Neg : Type nu_u) ->
    (N1.Sig Nat (fun (n : Nat) => N1.Eq N1.Bool (check n) N1.Bool.bfalse) -> Prov0_Neg) ->
    Refutation.{nu_u} Prov0_Neg -> (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue :=
  N1.Staged.proof pi01_staged.{nu_u}

-- [PROVED | CertMLTT | U(0)] scaffold_witnesses
def scaffold_witnesses :
    N1.Pair (N1.PropWitness.{_, 0} N_generators_irreducible)
        (N1.Pair (N1.PropWitness.{_, 0} ftn_v2_theorem)
          (N1.Pair
            (N1.PropWitness.{_, 0} Lift_commutes_dual)
            (N1.PropWitness.{_, 0} unrefutable_u0_proves_pi01))) :=
  ⟨@N1.PropWitness.witness.{_, 0} _ N_generators_irreducible,
    ⟨@N1.PropWitness.witness.{_, 0} _ ftn_v2_theorem,
      ⟨@N1.PropWitness.witness.{_, 0} _ Lift_commutes_dual,
        @N1.PropWitness.witness.{_, 0} _ unrefutable_u0_proves_pi01⟩⟩⟩

def scaffold_witnesses_staged := N1.atStage 8 scaffold_witnesses

-- [PROVED | CertMLTT | U(u + 1)] downward_refutation_collapse
def downward_refutation_collapse.{nu_u} :
    (X : Polar.{nu_u}) ->
    Refutation.{max 1 (nu_u + 1)} (N1.fst (N1.snd (Lift.{nu_u} X))) ->
    Refutation.{nu_u} (N1.fst (N1.snd X)) :=
  fun X deny r =>
    deny (@N1.Sig.mk (Type nu_u) (fun (_ : Type nu_u) => N1.fst (N1.snd X)) (N1.fst X) r)

def downward_refutation_collapse_staged.{nu_u} := N1.atStage 8 downward_refutation_collapse.{nu_u}

-- [PROVED | CertMLTT | U(u)] downward_pi01_collapse
def downward_pi01_collapse.{nu_u} :
    (b : N1.Bool) ->
    Refutation.{nu_u}
        (Refutation.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool b N1.Bool.btrue))) ->
    N1.Eq N1.Bool b N1.Bool.btrue :=
  fun b nn_eq =>
    (N1.bool_ind
          (fun (x : N1.Bool) => Refutation.{nu_u}
            (Refutation.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool x N1.Bool.btrue))) -> N1.Eq
            N1.Bool x N1.Bool.btrue) b
          (fun
            (_ : Refutation.{nu_u}
              (Refutation.{nu_u}
                (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.btrue N1.Bool.btrue)))) => @N1.Eq.refl N1.Bool
            N1.Bool.btrue)
          (fun
            (nn_ft : Refutation.{nu_u}
              (Refutation.{nu_u}
                (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)))) => N1.empty_elim
            (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)
            (nn_ft
              (fun
                (h : @N1.ULift.{0, nu_u} (N1.Eq N1.Bool N1.Bool.bfalse N1.Bool.btrue)) => N1.eq_ind N1.Bool
                N1.Bool.bfalse
                (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.bfalse y) => N1.bool_ind
                  (fun (_ : N1.Bool) => Type 0) y N1.Empty N1.Unit) N1.Unit.tt N1.Bool.btrue
                (N1.ULift.rec (motive := fun _ => _) (fun value => value) h))))) nn_eq

def downward_pi01_collapse_staged.{nu_u} := N1.atStage 8 downward_pi01_collapse.{nu_u}

def bnot_sym : N1.Bool -> N1.Bool :=
  fun b => N1.bool_ind (fun (_ : N1.Bool) => N1.Bool) b N1.Bool.bfalse N1.Bool.btrue

-- [PROVED | CertMLTT | U(0)] bnot_sym_no_fix
def bnot_sym_no_fix : (b : N1.Bool) -> N1.Eq N1.Bool b (bnot_sym b) -> N1.Empty :=
  fun b h =>
    (N1.bool_ind (fun (x : N1.Bool) => N1.Eq N1.Bool x (bnot_sym x) -> N1.Empty) b
          (fun
            (ht : N1.Eq N1.Bool N1.Bool.btrue (bnot_sym N1.Bool.btrue)) => N1.eq_ind
            N1.Bool N1.Bool.btrue
            (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.btrue y) => N1.bool_ind
              (fun (_ : N1.Bool) => Type 0) y N1.Unit N1.Empty) N1.Unit.tt N1.Bool.bfalse ht)
          (fun
            (hf : N1.Eq N1.Bool N1.Bool.bfalse (bnot_sym N1.Bool.bfalse)) => N1.eq_ind
            N1.Bool N1.Bool.bfalse
            (fun (y : N1.Bool) (_ : N1.Eq N1.Bool N1.Bool.bfalse y) => N1.bool_ind
              (fun (_ : N1.Bool) => Type 0) y N1.Empty N1.Unit) N1.Unit.tt N1.Bool.btrue hf)) h

def bnot_sym_no_fix_staged := N1.atStage 8 bnot_sym_no_fix

-- [PROVED | CertMLTT | U(u + 1)] asymmetry_cantor_escape
def asymmetry_cantor_escape.{nu_u} :
    (A : Type nu_u) ->
    (f : A -> A -> N1.Bool) ->
    Refutation.{nu_u}
        ((g : A -> N1.Bool) -> N1.Sig A (fun (a : A) => (x : A) -> N1.Eq N1.Bool (f a x) (g x))) :=
  fun A f surj =>
    let diag : (A -> N1.Bool) := ((fun (x : A) => bnot_sym (f x x)));
    let hit := (surj diag);
    let a := (N1.fst hit);
    bnot_sym_no_fix (f a a) ((N1.snd hit) a)

def asymmetry_cantor_escape_staged.{nu_u} := N1.atStage 8 asymmetry_cantor_escape.{nu_u}

def Truth.{nu_u}   : Polar.{nu_u} := ofPolarity .positive
def ZeroObj.{nu_u} : Polar.{nu_u} := ofPolarity .negative

def Closure.{nu_u} : Type nu_u :=
  N1.Pair (Refutation (Morphism.{nu_u} Truth ZeroObj)) (Morphism.{nu_u} ZeroObj Truth)

def all_universe_closure.{nu_u} : Closure.{nu_u} :=
  let neutral := ofPolarity.{nu_u} .neutral
  let unit := N1.ULift.up.{0, nu_u} N1.Unit.tt
  let toNeutral : Morphism ZeroObj neutral :=
    ⟨fun p => p, ⟨fun _ => unit, fun _ _ => N1.Eq.refl⟩⟩
  let toTruth : Morphism neutral Truth :=
    ⟨fun _ => unit, ⟨fun r => r, fun p r => N1.empty_elim _ (NClash neutral p r)⟩⟩
  ⟨fun m => NClash ZeroObj (N1.fst m unit) unit,
    NComp ZeroObj neutral Truth toNeutral toTruth⟩

def all_universe_closure_staged.{nu_u} := N1.atStage 8 all_universe_closure.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] zero_ne_truth
def zero_ne_truth.{nu_u} :
    N1.Eq Polar.{nu_u} ZeroObj.{nu_u} Truth.{nu_u}
        ->
    N1.Empty :=
  fun h =>
    (N1.eq_ind Polar.{nu_u} ZeroObj.{nu_u}
          (fun (X : Polar.{nu_u})
            (_ : N1.Eq Polar.{nu_u} ZeroObj.{nu_u} X) => N1.fst X ->
            N1.Empty)
          (fun (e : N1.fst ZeroObj.{nu_u}) => N1.ULift.rec (motive := fun _ => _)
            (fun value => value) e) Truth.{nu_u} h) (N1.ULift.up N1.Unit.tt)

def zero_ne_truth_staged.{nu_u} := N1.atStage 8 zero_ne_truth.{nu_u}

def LiftMap.{nu_u} : Type (max 1 (nu_u + 1)) :=
  (X : Polar.{nu_u}) -> N1.Pair (N1.fst X -> N1.fst (Lift.{nu_u} X))
      (N1.fst (N1.snd X) -> N1.fst (N1.snd (Lift.{nu_u} X)))

-- [PROVED | CertMLTT | U(u + 1)] lift_witnesses
def lift_witnesses.{nu_u} : LiftMap.{nu_u} :=
  fun X => ⟨fun p => ⟨N1.fst X, p⟩, fun r => ⟨N1.fst X, r⟩⟩

def lift_witnesses_staged.{nu_u} := N1.atStage 8 lift_witnesses.{nu_u}

def Collapse.{nu_u} : Type (max 1 (nu_u + 1)) :=
  @N1.ULift.{nu_u, max 1 (nu_u + 1)}
      ((check : Nat -> N1.Bool) -> Refutation.{nu_u}
        (Refutation.{nu_u}
          (@N1.ULift.{0, nu_u} ((n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue))) ->
        (n : Nat) -> N1.Eq N1.Bool (check n) N1.Bool.btrue)

-- [PROVED | CertMLTT | U(u + 1)] pi01_collapse
def pi01_collapse.{nu_u} : Collapse.{nu_u} :=
  N1.ULift.up (fun check h n =>
    downward_pi01_collapse.{nu_u} (check n)
        (fun
          (deny : Refutation.{nu_u} (@N1.ULift.{0, nu_u} (N1.Eq N1.Bool (check n) N1.Bool.btrue)))
          => h
          (fun (all : @N1.ULift.{0, nu_u} ((n1 : Nat) -> N1.Eq N1.Bool (check n1) N1.Bool.btrue)) => deny
            (N1.ULift.up ((N1.ULift.rec (motive := fun _ => _) (fun value => value) all) n)))))

def pi01_collapse_staged.{nu_u} := N1.atStage 8 pi01_collapse.{nu_u}

-- [PROVED | CertMLTT | U(0)] strict_stage_irreflexive
def strict_stage_irreflexive : (s : Nat) -> LT s s -> N1.Empty :=
  fun s =>
    N1.nat_ind (fun (n : Nat) => LT n n -> N1.Empty) s (lt_zero 0)
        (fun (n : Nat) (ih : (fun (n1 : Nat) => LT n1 n1 -> N1.Empty) n)
          (h : LT (Nat.succ n) (Nat.succ n)) => ih (lt_unshift n n h))

def strict_stage_irreflexive_staged := N1.atStage 8 strict_stage_irreflexive

def Irreducibility : Type 0 :=
  N1.Pair (N1.PropWitness.{_, 0} N_generators_irreducible)
      (N1.Pair ((s : Nat) -> LT s s -> N1.Empty)
        ((p : Nat) -> PrimeWitness p -> N1.Pair
          (Not0 (E p 0))
          (Not0 (E p one_nat))))

-- [PROVED | CertMLTT | U(0)] Irreducibility_witness
def Irreducibility_witness : Irreducibility :=
  ⟨@N1.PropWitness.witness.{_, 0} _ N_generators_irreducible,
    ⟨strict_stage_irreflexive, prime_non_degeneracy⟩⟩

def Irreducibility_witness_staged := N1.atStage 8 Irreducibility_witness

def Decomposition.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Pair PrimeArithmetic
      (N1.Pair PolynomialReflection
        (N1.Pair (N1.PropWitness.{_, 0} ftn_v2_theorem)
          (N1.Pair
            (N1.Eq Polar.{nu_u} ZeroObj.{nu_u}
              Truth.{nu_u} -> N1.Empty) Closure.{nu_u})))

-- [PROVED | CertMLTT | U(u + 1)] Decomposition_witness
def Decomposition_witness.{nu_u} : Decomposition.{nu_u} :=
  ⟨PrimeArithmetic_witness,
    ⟨PolynomialReflection_witness,
      ⟨@N1.PropWitness.witness.{_, 0} _ ftn_v2_theorem,
        ⟨zero_ne_truth.{nu_u}, all_universe_closure.{nu_u}⟩⟩⟩⟩

def Decomposition_witness_staged.{nu_u} := N1.atStage 8 Decomposition_witness.{nu_u}

def PhaseDichotomy : Type 1 :=
  N1.Pair ((n : Nat) -> Refutation.{0} (N1.Eq Nat (Nat.succ n) n))
      (N1.Pair
        ((c : Nat) -> (a : Nat) -> (b : Nat) -> E (add c a)
          (add c b) -> E a b)
        (N1.Pair (Iso.{0} (N1.Sum N1.Unit Nat) Nat)
          (Refutation.{1}
            ((X : Type 0) -> Refutation.{0} (Iso.{0} (N1.Sum N1.Unit X) X)))))

-- [PROVED | CertMLTT | U(1)] PhaseDichotomy_witness
def PhaseDichotomy_witness : PhaseDichotomy :=
  ⟨finite_no_self_succ,
    ⟨add_cancel_l,
      ⟨hilbert_hotel_iso, disprove_cardinal_cancellation⟩⟩⟩

def PhaseDichotomy_witness_staged := N1.atStage 8 PhaseDichotomy_witness

def VerticalFrontier.{nu_u} : Type (max 1 (nu_u + 1)) :=
  N1.Pair LiftMap.{nu_u}
      (N1.Pair Collapse.{nu_u}
        (N1.Pair
          ((X : Polar.{nu_u}) -> Refutation.{max 1 (nu_u + 1)}
            (N1.fst (N1.snd (Lift.{nu_u} X))) -> Refutation.{nu_u}
            (N1.fst (N1.snd X)))
          (N1.Pair
            ((A : Type nu_u) -> (f : A -> A -> N1.Bool) -> Refutation.{nu_u}
              ((g : A -> N1.Bool) -> N1.Sig A (fun (a : A) => (x : A) -> N1.Eq N1.Bool (f a x) (g x))))
            ((s : Nat) -> LT s s -> N1.Empty))))

-- [PROVED | CertMLTT | U(u + 1)] VerticalFrontier_witness
def VerticalFrontier_witness.{nu_u} : VerticalFrontier.{nu_u} :=
  ⟨lift_witnesses.{nu_u},
    ⟨pi01_collapse.{nu_u},
      ⟨downward_refutation_collapse.{nu_u},
        ⟨asymmetry_cantor_escape.{nu_u},
          strict_stage_irreflexive⟩⟩⟩⟩

def VerticalFrontier_witness_staged.{nu_u} := N1.atStage 8 VerticalFrontier_witness.{nu_u}

-- [PROVED | CertMLTT | U(u + 1)] ftn_v2_4pillar_theorem
def ftn_v2_4pillar_theorem.{nu_u} :
    N1.Pair Irreducibility
        (N1.Pair Decomposition.{nu_u}
          (N1.Pair PhaseDichotomy VerticalFrontier.{nu_u})) :=
  ⟨Irreducibility_witness,
    ⟨Decomposition_witness.{nu_u},
      ⟨PhaseDichotomy_witness,
        VerticalFrontier_witness.{nu_u}⟩⟩⟩

def ftn_v2_4pillar_theorem_staged.{nu_u} := N1.atStage 8 ftn_v2_4pillar_theorem.{nu_u}

-- [PARADOX PROBE BLOCKED] girard_frontier : Type mismatch: inferred type is not convertible/subtype of expected type

-- [PARADOX PROBE BLOCKED] cantor_diagonal_fixed : Type mismatch: refl requires convertible lhs and rhs

-- [LOB ARROW-OF-TIME GUARD BLOCKED] strict_stage_frontier : stage 8 cannot reflect stage 8 (requires s < t)

def laterPillars.{i} (t : Nat) (gap : StageLT 8 t) :=
  testify gap ftn_v2_4pillar_theorem_staged.{i}

def recoverPillars.{i} (t : Nat) (gap : StageLT 8 t) :
    Eq (N1.Staged.proof (N1.snd (laterPillars.{i} t gap))) ftn_v2_4pillar_theorem.{i} :=
  Eq.refl _

/-! ## Axiom Audit (`#print axioms` -- Literal Zero Axioms) -/
#print axioms ftn1_root
#print axioms hq_compass
#print axioms hq_s4
#print axioms hq_laver
#print axioms hq_hopf
#print axioms hq_sink
#print axioms ftn_v2_stage6_core
#print axioms ref_stage6
#print axioms ftn_v2_explosion
#print axioms ftn_v2_theorem
#print axioms irreducible
#print axioms closure
#print axioms elevator
#print axioms pi01
#print axioms scaffold_witnesses
#print axioms downward_refutation_collapse
#print axioms downward_pi01_collapse
#print axioms bnot_sym_no_fix
#print axioms asymmetry_cantor_escape
#print axioms all_universe_closure
#print axioms zero_ne_truth
#print axioms lift_witnesses
#print axioms pi01_collapse
#print axioms strict_stage_irreflexive
#print axioms Irreducibility_witness
#print axioms Decomposition_witness
#print axioms PhaseDichotomy_witness
#print axioms VerticalFrontier_witness
#print axioms ftn_v2_4pillar_theorem

#print axioms recoverPillars

def foundation.{u} := ftn_v2_4pillar_theorem.{u}

#print axioms foundation

end N
