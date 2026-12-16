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

def bySign.{u} {A : Type u} (p : θ) (neg zero pos : A) : A :=
  match p with
  | .negative => neg
  | .neutral => zero
  | .positive => pos

def PNat.cmp : PNat -> PNat -> θ
  | PNat.zero, PNat.zero => Polarity.neutral
  | PNat.zero, PNat.succ _ => Polarity.negative
  | PNat.succ _, PNat.zero => Polarity.positive
  | PNat.succ a, PNat.succ b => PNat.cmp a b

def isNeutral (p : θ) := bySign p false true false

def PNat.beq (a b : PNat) := isNeutral (PNat.cmp a b)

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

def ord_lt_ne_eq (h : Eq Polarity.negative Polarity.neutral) : False :=
  bool_false_ne_true (congrArg isNeutral h)

def ord_gt_ne_eq (h : Eq Polarity.positive Polarity.neutral) : False :=
  bool_false_ne_true (congrArg isNeutral h)

def nat_cmp_eq : forall (a b : PNat), Eq (PNat.cmp a b) Polarity.neutral -> Eq a b
  | PNat.zero, PNat.zero, _ => Eq.refl PNat.zero
  | PNat.zero, PNat.succ _, h => False.elim (ord_lt_ne_eq h)
  | PNat.succ _, PNat.zero, h => False.elim (ord_gt_ne_eq h)
  | PNat.succ a, PNat.succ b, h => congrArg PNat.succ (nat_cmp_eq a b h)

def neutral_of_true : (p : θ) → Eq (isNeutral p) true → Eq p .neutral
  | .neutral, _ => Eq.refl _
  | .positive, h => False.elim (bool_false_ne_true h)
  | .negative, h => False.elim (bool_false_ne_true h)

def nat_beq_eq (a b : PNat) (h : Eq (PNat.beq a b) true) : Eq a b :=
  nat_cmp_eq a b (neutral_of_true (PNat.cmp a b) h)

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

def ZInt.signed (s : θ) (p : Pos) : ZInt :=
  bySign s (neg p) zero (pos p)

def ZInt.mapSigned (s : θ) (f : Pos → Pos) : ZInt → ZInt
  | zero => zero
  | pos p => signed s (f p)
  | neg p => signed (ε s) (f p)

def ZInt.negOp := mapSigned Polarity.negative id

def ZInt.double := mapSigned Polarity.positive Pos.xO

def ZInt.doublePred : ZInt -> ZInt
  | ZInt.zero => ZInt.neg Pos.xH
  | ZInt.pos p => ZInt.pos (Pos.predDouble p)
  | ZInt.neg p => ZInt.neg (Pos.xI p)

def ZInt.doubleSucc (z : ZInt) : ZInt := negOp (doublePred (negOp z))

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

def ZInt.mul : ZInt → ZInt → ZInt
  | zero, _ => zero
  | pos p, b => mapSigned Polarity.positive (Pos.mul p) b
  | neg p, b => negOp (mapSigned Polarity.positive (Pos.mul p) b)

def ZInt.beq : ZInt -> ZInt -> Bool
  | ZInt.zero, ZInt.zero => Bool.true
  | ZInt.pos p, ZInt.pos q => Pos.beq p q
  | ZInt.neg p, ZInt.neg q => Pos.beq p q
  | _, _ => Bool.false

def ZInt.sign : ZInt → θ
  | zero => .neutral
  | pos _ => .positive
  | neg _ => .negative

def ZInt.isPosBool (z : ZInt) := bySign (sign z) false false true
def ZInt.isNonNegBool (z : ZInt) := bySign (sign z) false true true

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

def ZInt.pairEq_swap {a b : Prod PNat PNat} (h : pairEq a b) :
    pairEq (Prod.mk a.snd a.fst) (Prod.mk b.snd b.fst) :=
  Eq.trans (nat_add_comm a.snd b.fst) (Eq.trans (Eq.symm h) (nat_add_comm a.fst b.snd))

def ZInt.neg_pair_of_pair : (z : ZInt) → (p q : PNat) →
    pairEq (toPair z) (Prod.mk p q) → pairEq (toPair (negOp z)) (Prod.mk q p)
  | zero, p, q, h => pairEq_swap (a := toPair zero) (b := Prod.mk p q) h
  | pos r, p, q, h => pairEq_swap (a := toPair (pos r)) (b := Prod.mk p q) h
  | neg r, p, q, h => pairEq_swap (a := toPair (neg r)) (b := Prod.mk p q) h

def ZInt.doubleSucc_pair (z : ZInt) (p q : PNat) (h : pairEq (toPair z) (Prod.mk p q)) :
    pairEq (toPair (doubleSucc z)) (Prod.mk (PNat.succ (PNat.add p p)) (PNat.add q q)) :=
  neg_pair_of_pair (doublePred (negOp z)) _ _ (doublePred_pair (negOp z) q p (neg_pair_of_pair z p q h))

def ZInt.subPos_pair : forall (p q : Pos),
    ZInt.pairEq (ZInt.toPair (ZInt.subPos p q)) (Prod.mk (Pos.toNat p) (Pos.toNat q))
  | Pos.xH, Pos.xH => Eq.refl _
  | Pos.xH, Pos.xO q =>
    neg_pair_of_pair (pos (Pos.predDouble q)) (Pos.toNat (Pos.xO q)) (Pos.toNat Pos.xH) (Pos.toNat_predDouble q)
  | Pos.xH, Pos.xI q =>
    neg_pair_of_pair (pos (Pos.xO q)) (Pos.toNat (Pos.xI q)) (Pos.toNat Pos.xH) (Eq.refl _)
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
  | ZInt.neg _, ZInt.zero => Eq.refl _
  | ZInt.pos p, ZInt.pos q => Pos.toNat_add p q
  | ZInt.neg p, ZInt.neg q =>
    neg_pair_of_pair (pos (Pos.add p q)) (PNat.add (Pos.toNat p) (Pos.toNat q)) PNat.zero (Pos.toNat_add p q)
  | ZInt.pos p, ZInt.neg q =>
    Eq.trans (congrArg (PNat.add (ZInt.toPair (ZInt.subPos p q)).fst) (nat_zero_add (Pos.toNat q)))
      (ZInt.subPos_pair p q)
  | ZInt.neg p, ZInt.pos q =>
    Eq.trans (ZInt.subPos_pair q p)
      (congrArg (fun t => PNat.add t (ZInt.toPair (ZInt.subPos q p)).snd) (Eq.symm (nat_zero_add (Pos.toNat q))))

def ZInt.neg_pair (a : ZInt) :
    pairEq (toPair (negOp a)) (Prod.mk (toPair a).snd (toPair a).fst) :=
  neg_pair_of_pair a _ _ (Eq.refl _)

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

def ZInt.neg_mul : (a b : ZInt) → Eq (mul (negOp a) b) (negOp (mul a b))
  | zero, _ => Eq.refl _
  | pos _, _ => Eq.refl _
  | neg p, b => Eq.symm (neg_neg (mul (pos p) b))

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

def N1.reverse.{u} {A : Type u} {x y : A} (h : N1.Eq A x y) : N1.Eq A y x :=
  N1.eq_ind A x (fun z _ => N1.Eq A z x) N1.Eq.refl y h

def N1.mapEq.{u, v} {A : Type u} {B : Type v} (f : A → B) {x y : A} (h : N1.Eq A x y) : N1.Eq B (f x) (f y) :=
  N1.eq_ind A x (fun z _ => N1.Eq B (f x) (f z)) N1.Eq.refl y h

def N1.chain.{u} {A : Type u} {x y z : A} (h : N1.Eq A x y) (k : N1.Eq A y z) : N1.Eq A x z :=
  N1.eq_ind A y (fun t _ => N1.Eq A x t) h z k

/-! ## 4. Sparse Multivariate Binary-Integer Polynomials (`IntPoly`) & `QPoly` -/

def PowerProduct := List (Prod PNat PNat)

def firstSign (p q : θ) := bySign p p q p

def firstSign_neutral : {x y : θ} → Eq (firstSign x y) .neutral →
    And (Eq x .neutral) (Eq y .neutral)
  | .neutral, _, h => ⟨Eq.refl _, h⟩
  | .positive, _, h => False.elim (ord_gt_ne_eq h)
  | .negative, _, h => False.elim (ord_lt_ne_eq h)

def monoLexCmp : PowerProduct → PowerProduct → θ
  | List.nil, List.nil => .neutral
  | List.cons _ _, List.nil => .positive
  | List.nil, List.cons _ _ => .negative
  | List.cons (Prod.mk v1 e1) r1, List.cons (Prod.mk v2 e2) r2 =>
    firstSign (PNat.cmp v2 v1) (firstSign (PNat.cmp e1 e2) (monoLexCmp r1 r2))

def monoLexCmp_eq : (a b : PowerProduct) → Eq (monoLexCmp a b) .neutral → Eq a b
  | List.nil, List.nil, _ => Eq.refl _
  | List.cons _ _, List.nil, h => False.elim (ord_gt_ne_eq h)
  | List.nil, List.cons _ _, h => False.elim (ord_lt_ne_eq h)
  | List.cons (Prod.mk v1 e1) r1, List.cons (Prod.mk v2 e2) r2, h =>
    let a := firstSign_neutral h
    let b := firstSign_neutral a.right
    let hv := Eq.symm (nat_cmp_eq v2 v1 a.left)
    let he := nat_cmp_eq e1 e2 b.left
    congrArg2 List.cons (congrArg2 Prod.mk hv he) (monoLexCmp_eq r1 r2 b.right)

def monoBeq (a b : PowerProduct) := isNeutral (monoLexCmp a b)

def monoBeq_eq (a b : PowerProduct) (h : Eq (monoBeq a b) true) : Eq a b :=
  monoLexCmp_eq a b (neutral_of_true (monoLexCmp a b) h)

def evalMono (vars : PNat -> QRat) : PowerProduct -> QRat
  | List.nil => QRat.one
  | List.cons (Prod.mk v e) rest => QRat.mul (QRat.pow (vars v) e) (evalMono vars rest)

def bySign_sound {A : Type} (P : A → Prop) {neg zero pos : A} :
    (p : θ) → P neg → (Eq p .neutral → P zero) → P pos → P (bySign p neg zero pos)
  | .negative, h, _, _ => h
  | .neutral, _, h, _ => h (Eq.refl _)
  | .positive, _, _, h => h

def QRat.mul_left_comm (a b c : QRat) :
    Eqv (mul a (mul b c)) (mul b (mul a c)) :=
  eqv_trans (eqv_symm (mul_assoc a b c))
    (eqv_trans (mul_congr (mul_comm a b) (eqv_refl c)) (mul_assoc b a c))

def QRat.mul_interchange (a b c d : QRat) :
    Eqv (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)) :=
  eqv_trans (mul_assoc a b _)
    (eqv_trans (mul_congr (eqv_refl a) (mul_left_comm b c d)) (eqv_symm (mul_assoc a c _)))

def QRat.add_left_comm (a b c : QRat) :
    Eqv (add a (add b c)) (add b (add a c)) :=
  eqv_trans (eqv_symm (add_assoc a b c))
    (eqv_trans (add_congr (add_comm a b) (eqv_refl c)) (add_assoc b a c))

def QRat.add_interchange (a b c d : QRat) :
    Eqv (add (add a b) (add c d)) (add (add a c) (add b d)) :=
  eqv_trans (add_assoc a b _)
    (eqv_trans (add_congr (eqv_refl a) (add_left_comm b c d)) (eqv_symm (add_assoc a c _)))

def monoMulStep (v1 e1 : PNat) (r1 : PowerProduct) (recR1 : PowerProduct → PowerProduct) : PowerProduct → PowerProduct
  | List.nil => List.cons (Prod.mk v1 e1) r1
  | List.cons (Prod.mk v2 e2) r2 =>
    bySign (PNat.cmp v1 v2)
      (List.cons (Prod.mk v1 e1) (recR1 (List.cons (Prod.mk v2 e2) r2)))
      (List.cons (Prod.mk v1 (PNat.add e1 e2)) (recR1 r2))
      (List.cons (Prod.mk v2 e2) (monoMulStep v1 e1 r1 recR1 r2))

def monoMul : PowerProduct -> PowerProduct -> PowerProduct
  | List.nil, m2 => m2
  | List.cons (Prod.mk v1 e1) r1, m2 => monoMulStep v1 e1 r1 (monoMul r1) m2

def monoMul_sound (vars : PNat -> QRat) :
    forall (m1 m2 : PowerProduct), QRat.Eqv (evalMono vars (monoMul m1 m2)) (QRat.mul (evalMono vars m1) (evalMono vars m2))
  | List.nil, m2 => QRat.eqv_symm (QRat.one_mul (evalMono vars m2))
  | List.cons (Prod.mk v1 e1) r1, m2 =>
    let lhs := evalMono vars (List.cons (Prod.mk v1 e1) r1)
    List.rec
      (QRat.eqv_symm (QRat.mul_one lhs))
      (fun hd2 r2 ih2 =>
        match hd2 with
        | Prod.mk v2 e2 =>
          let rhs := fun v => List.cons (Prod.mk v e2) r2
          bySign_sound (fun m => QRat.Eqv (evalMono vars m) (QRat.mul lhs (evalMono vars (rhs v2))))
            (PNat.cmp v1 v2)
            (QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl _) (monoMul_sound vars r1 (rhs v2)))
              (QRat.eqv_symm (QRat.mul_assoc _ _ _)))
            (fun h =>
              match nat_cmp_eq v1 v2 h with
              | Eq.refl _ =>
                QRat.eqv_trans (QRat.mul_congr (QRat.pow_add (vars v1) e1 e2) (monoMul_sound vars r1 r2))
                  (QRat.mul_interchange _ _ _ _))
            (QRat.eqv_trans (QRat.mul_congr (QRat.eqv_refl _) ih2) (QRat.mul_left_comm _ _ _)))
      m2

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

def ipCons (m : PowerProduct) (c : ZInt) (r : IntPoly) : IntPoly :=
  match c with
  | ZInt.zero => r
  | s => List.cons (Prod.mk m s) r

def ipCons_sound (vars : PNat → QRat) (m : PowerProduct) (r : IntPoly) :
    (c : ZInt) → QRat.Eqv (evalIntPoly vars (ipCons m c r))
      (QRat.add (evalTerm vars (Prod.mk m c)) (evalIntPoly vars r))
  | ZInt.zero => QRat.eqv_symm (QRat.eqv_trans
      (QRat.add_congr (QRat.zero_mul (evalMono vars m)) (QRat.eqv_refl _)) (QRat.zero_add _))
  | ZInt.pos _ => QRat.eqv_refl _
  | ZInt.neg _ => QRat.eqv_refl _

def ipAddStep (m1 : PowerProduct) (c1 : ZInt) (r1 : IntPoly) (recR1 : IntPoly → IntPoly) : IntPoly → IntPoly
  | List.nil => List.cons (Prod.mk m1 c1) r1
  | List.cons (Prod.mk m2 c2) r2 =>
    bySign (monoLexCmp m1 m2)
      (List.cons (Prod.mk m2 c2) (ipAddStep m1 c1 r1 recR1 r2))
      (ipCons m1 (ZInt.add c1 c2) (recR1 r2))
      (List.cons (Prod.mk m1 c1) (recR1 (List.cons (Prod.mk m2 c2) r2)))

def ipAdd : IntPoly -> IntPoly -> IntPoly
  | List.nil, pn2 => pn2
  | List.cons (Prod.mk m1 c1) r1, pn2 => ipAddStep m1 c1 r1 (ipAdd r1) pn2

def ipAdd_sound (vars : PNat -> QRat) :
    forall (pn1 pn2 : IntPoly), QRat.Eqv (evalIntPoly vars (ipAdd pn1 pn2)) (QRat.add (evalIntPoly vars pn1) (evalIntPoly vars pn2))
  | List.nil, pn2 => QRat.eqv_symm (QRat.zero_add (evalIntPoly vars pn2))
  | List.cons (Prod.mk m1 c1) r1, pn2 =>
    let lhs := evalIntPoly vars (List.cons (Prod.mk m1 c1) r1)
    List.rec
      (QRat.eqv_symm (QRat.add_zero lhs))
      (fun hd2 r2 ih2 =>
        match hd2 with
        | Prod.mk m2 c2 =>
          let rhs := fun m => List.cons (Prod.mk m c2) r2
          bySign_sound (fun p => QRat.Eqv (evalIntPoly vars p) (QRat.add lhs (evalIntPoly vars (rhs m2))))
            (monoLexCmp m1 m2)
            (QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) ih2) (QRat.add_left_comm _ _ _))
            (fun h =>
              have comb := QRat.eqv_trans
                (QRat.mul_congr (QRat.ofZInt_add c1 c2) (QRat.eqv_refl (evalMono vars m1)))
                (QRat.add_mul _ _ _)
              match monoLexCmp_eq m1 m2 h with
              | Eq.refl _ =>
                QRat.eqv_trans (ipCons_sound vars m1 (ipAdd r1 r2) (ZInt.add c1 c2))
                  (QRat.eqv_trans (QRat.add_congr comb (ipAdd_sound vars r1 r2))
                    (QRat.add_interchange _ _ _ _)))
            (QRat.eqv_trans (QRat.add_congr (QRat.eqv_refl _) (ipAdd_sound vars r1 (rhs m2)))
              (QRat.eqv_symm (QRat.add_assoc _ _ _))))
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

def compassCycle {A B : Type} (add : B → B → B) (term : A → A → A → B) (s : B) (x y z : A) : B :=
  add (add (add s (term x y z)) (term y z x)) (term z x y)

def compassSum {A B : Type} (add : B → B → B) (zero : B) (term : A → A → A → B)
    (neg : A → A) (x y z : A) : B :=
  let signed := fun p a => bySign p (neg a) a a
  let cycle := fun s (p r : θ) =>
    compassCycle add term s (signed p x) (signed r y) (signed (bySign p (ε r) r r) z)
  cycle (cycle (cycle (cycle zero .positive .positive) .positive .negative)
    .negative .positive) .negative .negative

def compassSum_rel {A B : Type} (R : A → QRat → Prop) (S : B → HQ → Prop)
    (add : B → B → B) (zero : B) (term : A → A → A → B) (target : QRat → QRat → QRat → HQ)
    (neg : A → A) {x y z : A} {u v w : QRat}
    (hz : S zero HQ.zero)
    (step : forall {a b c d}, S a c → S b d → S (add a b) (HQ.add c d))
    (ht : forall {a b c i j k}, R a i → R b j → R c k → S (term a b c) (target i j k))
    (hn : forall {a i}, R a i → R (neg a) (QRat.neg i))
    (hx : R x u) (hy : R y v) (hw : R z w) :
    S (compassSum add zero term neg x y z) (compassSum HQ.add HQ.zero target QRat.neg u v w) :=
  have cycle : forall {s t a b c i j k}, S s t → R a i → R b j → R c k →
      S (compassCycle add term s a b c) (compassCycle HQ.add target t i j k) :=
    fun hs ha hb hc => step (step (step hs (ht ha hb hc)) (ht hb hc ha)) (ht hc ha hb)
  cycle (cycle (cycle (cycle hz hx hy hw) hx (hn hy) (hn hw))
    (hn hx) hy (hn hw)) (hn hx) (hn hy) hw

def HQ.compass (q v : HQ) : HQ :=
  HQ.divPos (compassSum HQ.add HQ.zero (fun a b c => HQ.compassTerm q.w a b c v)
    QRat.neg q.x q.y q.z) HQ.pos12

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
  QPoly4.divPos (compassSum QPoly4.add QPoly4.zero (fun a b c => QPoly4.compassTerm q.w a b c v)
    QPoly.neg q.x q.y q.z) HQ.pos12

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
  HQ.eqv_trans (QPoly4.divPos_sound vars _ HQ.pos12)
    (HQ.divPos_congr HQ.pos12
      (compassSum_rel (fun a b => QRat.Eqv (QPoly.eval vars a) b)
        (fun a b => HQ.Eqv (QPoly4.eval vars a) b) QPoly4.add QPoly4.zero
        (fun a b c => QPoly4.compassTerm q.w a b c v)
        (fun a b c => HQ.compassTerm (QPoly.eval vars q.w) a b c (QPoly4.eval vars v))
        QPoly.neg (HQ.eqv_refl _)
        (fun hs ht => HQ.eqv_trans (QPoly4.add_sound vars _ _) (HQ.add_congr hs ht))
        (fun ha hb hc =>
          have hg := And.intro (QRat.eqv_refl (QPoly.eval vars q.w)) (And.intro ha (And.intro hb hc))
          HQ.eqv_trans (QPoly4.compassTerm_sound vars q.w _ _ _ v)
            (HQ.mul_congr (HQ.mul_congr hg (HQ.eqv_refl _)) (HQ.conj_congr hg)))
        (fun h => QRat.eqv_trans (QPoly.neg_sound vars _) (QRat.neg_congr h))
        (QRat.eqv_refl (QPoly.eval vars q.x)) (QRat.eqv_refl (QPoly.eval vars q.y))
        (QRat.eqv_refl (QPoly.eval vars q.z))))

def HQ.compass_congr {q r v w : HQ} (h : HQ.Eqv q r) (hv : HQ.Eqv v w) :
    HQ.Eqv (HQ.compass q v) (HQ.compass r w) :=
  HQ.divPos_congr HQ.pos12
    (compassSum_rel QRat.Eqv HQ.Eqv HQ.add HQ.zero
      (fun a b c => HQ.compassTerm q.w a b c v) (fun a b c => HQ.compassTerm r.w a b c w)
      QRat.neg (HQ.eqv_refl _) HQ.add_congr
      (fun ha hb hc =>
        have hg := And.intro h.left (And.intro ha (And.intro hb hc))
        HQ.mul_congr (HQ.mul_congr hg hv) (HQ.conj_congr hg))
      QRat.neg_congr h.right.left h.right.right.left h.right.right.right)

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
    HQ.eqv_trans (QPoly4.compass_sound vars _ _) (HQ.compass_congr ha hb)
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
        (fun _ ih => N1.mapEq Nat.succ ih)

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
        (fun _ ih => N1.mapEq Nat.succ ih)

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
        (fun _ ih => N1.mapEq Nat.succ ih)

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
        (fun _ ih => N1.mapEq Nat.succ ih)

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
        (fun x ih =>
          N1.chain (N1.mapEq (add c) ih) (N1.reverse (add_assoc c (mul x c) (mul b c))))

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
        (fun x ih =>
          N1.chain (mul_dist_l b (mul x b) c) (N1.mapEq (add (mul b c)) ih))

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
  fun a _ _ hab hbc =>
    let q1 := N1.fst hab
    let q2 := N1.fst hbc
    ⟨mul q2 q1, N1.chain (mul_assoc q2 q1 a)
      (N1.chain (N1.mapEq (mul q2) (N1.snd hab)) (N1.snd hbc))⟩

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
  fun _ _ h => N1.mapEq pred_nat h

def succ_inj_sym_staged := N1.atStage 8 succ_inj_sym

-- [PROVED | CertMLTT | U(0)] finite_no_self_succ
def finite_no_self_succ : (n : Nat) -> Refutation.{0} (N1.Eq Nat (Nat.succ n) n) :=
  fun n =>
    N1.nat_ind (fun (k : Nat) => Refutation.{0} (N1.Eq Nat (Nat.succ k) k)) n
        (fun (h0 : N1.Eq Nat 1 0) => N1.eq_ind Nat 0
          (fun (y : Nat) (_ : N1.Eq Nat 0 y) => is_zero y) N1.Unit.tt 1
          (N1.reverse h0))
        (fun (k : Nat) (ih : (fun (k1 : Nat) => Refutation.{0} (N1.Eq Nat (Nat.succ k1) k1)) k)
          (hsk : N1.Eq Nat (Nat.succ (Nat.succ k)) (Nat.succ k)) => ih
          (succ_inj_sym (Nat.succ k) k hsk))

def finite_no_self_succ_staged := N1.atStage 8 finite_no_self_succ

def E : Nat -> Nat -> Type 0 :=
  fun a b => N1.Eq Nat a b

def sym : (a : Nat) -> (b : Nat) -> E a b -> E b a :=
  fun _ _ h => N1.reverse h

def trans :
    (a : Nat) ->
    (b : Nat) ->
    (c : Nat) ->
    E a b ->
    E b c ->
    E a c :=
  fun _ _ _ h k => N1.chain h k

def cong :
    (f : Nat -> Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    E a b ->
    E (f a) (f b) :=
  fun f _ _ h => N1.mapEq f h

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
        (N1.reverse (add_zero_r b))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => E (add k1 b)
              (add b k1)) k) => N1.chain
          (N1.mapEq Nat.succ ih) (N1.reverse (add_succ_r b k)))

def add_comm_staged := N1.atStage 8 add_comm

-- [PROVED | CertMLTT | U(0)] prime_non_degeneracy
def prime_non_degeneracy :
    (p : Nat) ->
    PrimeWitness p ->
    N1.Pair (Not0 (E p 0))
        (Not0 (E p one_nat)) :=
  fun _ prime =>
    let k := (N1.fst (N1.fst prime));
    let h :=
        (N1.chain (N1.reverse (N1.snd (N1.fst prime))) (add_comm k two_nat));
    ⟨fun e =>
        zero_ne_succ (Nat.succ k)
            (N1.chain (N1.reverse e) h),
      fun e =>
        zero_ne_succ k
            (succ_inj_sym 0 (Nat.succ k)
              (N1.chain (N1.reverse e) h))⟩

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
    N1.chain (N1.reverse (add_assoc a b c))
        (N1.chain (N1.mapEq (fun (x : Nat) => add x c) (add_comm a b)) (add_assoc b a c))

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
              (add k1 (mul k1 b))) k) => N1.mapEq Nat.succ
          (N1.chain (N1.mapEq (add b) ih) (add_swap b k (mul k b))))

def mul_succ_r_staged := N1.atStage 8 mul_succ_r

-- [PROVED | CertMLTT | U(0)] mul_comm
def mul_comm :
    (a : Nat) ->
    (b : Nat) ->
    E (mul a b) (mul b a) :=
  fun a b =>
    N1.nat_ind
        (fun (k : Nat) => E (mul k b) (mul b k)) a
        (N1.reverse (mul_zero_r b))
        (fun (k : Nat)
          (ih :
            (fun (k1 : Nat) => E (mul k1 b)
              (mul b k1)) k) => N1.chain
          (N1.mapEq (add b) ih) (N1.reverse (mul_succ_r b k)))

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
              (N1.reverse h)))
          (fun (j : Nat)
            (_ :
              (fun (j1 : Nat) => E (mul (Nat.succ k) (Nat.succ c))
                (mul j1 (Nat.succ c)) -> E (Nat.succ k) j1) j)
            (h : E (mul (Nat.succ k) (Nat.succ c))
              (mul (Nat.succ j) (Nat.succ c))) => N1.mapEq Nat.succ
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
        (N1.chain (mul_comm a (Nat.succ c))
          (N1.chain h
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
    N1.chain (N1.reverse (add_zero_r a))
        (N1.chain (h 0)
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
    N1.chain (N1.reverse (mul_one_r a))
        (N1.chain (h one_nat)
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
          (N1.chain (N1.reverse (add_zero_r r))
            bound); let ar :=
          (N1.chain h
            (N1.chain (add_comm m r)
              (N1.mapEq (fun (t : Nat) => add t m) rd))); @N1.Sig.mk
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
                (N1.chain (N1.mapEq Nat.succ ar)
                  (N1.reverse (add_zero_r (mul (Nat.succ q) (Nat.succ d)))))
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
                (N1.chain (N1.mapEq Nat.succ h) (N1.reverse (add_succ_r m r)))
                (N1.chain (N1.reverse (add_succ_r r k)) bound)))))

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

def split_le (i n : Nat) : LE i n → N1.Sum (E i n) (LT i n)
  | ⟨.zero, h⟩ => .inl h
  | ⟨.succ g, h⟩ => .inr ⟨g, h⟩

def lt_succ_le (i n : Nat) : LT i (Nat.succ n) → LE i n
  | ⟨g, h⟩ => ⟨g, succ_inj_sym (add g i) n h⟩

def le_step (i n : Nat) : LE i n → LE i (Nat.succ n)
  | ⟨g, h⟩ => ⟨Nat.succ g, N1.mapEq Nat.succ h⟩

def le_refl (i : Nat) : LE i i := ⟨0, N1.Eq.refl⟩

def lt_zero (i : Nat) : LT i 0 → N1.Empty
  | ⟨g, h⟩ => zero_ne_succ (add g i) (N1.reverse h)

-- step(n) can query previously built values at every strictly smaller argument.
def strong_ind (P : Nat → Type)
    (step : (n : Nat) → ((i : Nat) → LT i n → P i) → P n) (n : Nat) : P n :=
  step n (N1.nat_ind (fun k => (i : Nat) → LT i k → P i) n
    (fun i h => N1.empty_elim _ (lt_zero i h))
    (fun k ih i h =>
      match split_le i k (lt_succ_le i k h) with
      | .inl e => N1.eq_ind Nat k (fun t _ => P t) (step k ih) i (N1.reverse e)
      | .inr l => ih i l))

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
def bounded_minimum (P : Nat → Type) (dec : (i : Nat) → Dec (P i)) (n : Nat) : Scan P n :=
  let visit (k : Nat) (prev : (i : Nat) → LT i k → Not0 (P i)) : Scan P k :=
    match dec k with
    | .inl p => .inl ⟨k, le_refl k, p, prev⟩
    | .inr np => .inr fun i h p =>
      match split_le i k h with
      | .inl e => np (N1.eq_ind Nat i (fun t _ => P t) p k e)
      | .inr l => prev i l p
  N1.nat_ind (Scan P) n (visit 0 (fun i l _ => lt_zero i l))
    (fun k ih => match ih with
      | .inl ⟨i, h, rest⟩ => .inl ⟨i, le_step i k h, rest⟩
      | .inr miss => visit (Nat.succ k) (fun i l => miss i (lt_succ_le i k l)))

def bounded_minimum_staged := N1.atStage 8 bounded_minimum

def lt_succ {a b : Nat} : LT a b → LT (Nat.succ a) (Nat.succ b)
  | ⟨g, h⟩ => ⟨g, N1.mapEq Nat.succ (N1.chain (add_succ_r g a) h)⟩

def lt_ne {a b : Nat} : LT a b → Not0 (E a b)
  | ⟨g, h⟩ => fun e => zero_ne_succ g (add_cancel_l a 0 (Nat.succ g)
      (N1.chain (add_zero_r a) (N1.chain e (N1.chain (N1.reverse h) (add_comm (Nat.succ g) a)))))

def NatComparison (a b : Nat) := N1.Sig θ (fun s => bySign s (LT a b) (E a b) (LT b a))

def compare_succ (a b : Nat) : (s : θ) → bySign s (LT a b) (E a b) (LT b a) →
    bySign s (LT (Nat.succ a) (Nat.succ b)) (E (Nat.succ a) (Nat.succ b)) (LT (Nat.succ b) (Nat.succ a))
  | .negative, h => lt_succ h
  | .neutral, h => N1.mapEq Nat.succ h
  | .positive, h => lt_succ h

def natCompare (a : Nat) : (b : Nat) → NatComparison a b :=
  N1.nat_ind (fun k => (b : Nat) → NatComparison k b) a
    (fun | .zero => ⟨.neutral, N1.Eq.refl⟩
         | .succ b => ⟨.negative, b, N1.mapEq Nat.succ (add_zero_r b)⟩)
    (fun k ih b => match b with
      | .zero => ⟨.positive, k, N1.mapEq Nat.succ (add_zero_r k)⟩
      | .succ j =>
        let c := ih j
        ⟨N1.fst c, compare_succ k j (N1.fst c) (N1.snd c)⟩)

def natSign (a b : Nat) : θ := N1.fst (natCompare a b)

def natSign_reverse (a : Nat) : (b : Nat) → N1.Eq θ (natSign b a) (ε (natSign a b)) :=
  N1.nat_ind (fun i => (j : Nat) → N1.Eq θ (natSign j i) (ε (natSign i j))) a
    (fun | .zero => N1.Eq.refl | .succ _ => N1.Eq.refl)
    (fun _ ih => fun | .zero => N1.Eq.refl | .succ j => ih j)

def nat_dec (a b : Nat) : Dec (E a b) :=
  match natCompare a b with
  | ⟨.negative, h⟩ => .inr (lt_ne h)
  | ⟨.neutral, h⟩ => .inl h
  | ⟨.positive, h⟩ => .inr fun e => lt_ne h (N1.reverse e)

def nat_dec_staged := N1.atStage 8 nat_dec

def quotient_bound :
    (d : Nat) ->
    (n : Nat) ->
    (q : Nat) ->
    E (mul q (Nat.succ d)) n ->
    LE q n :=
  fun d _ q h =>
    ⟨mul q d,
      N1.chain (add_comm (mul q d) q)
          (N1.chain (N1.reverse (mul_succ_r q d))
            h)⟩

-- [PROVED | CertMLTT | U(0)] dec_divides
def dec_divides (d n : Nat) : Dec (Divides d n) :=
  match d with
  | .zero => match nat_dec 0 n with
    | .inl e => .inl ⟨0, e⟩
    | .inr ne => .inr fun ⟨q, h⟩ => ne (N1.chain (N1.reverse (mul_zero_r q)) h)
  | .succ k =>
    match bounded_minimum (fun q => E (mul q (Nat.succ k)) n)
        (fun q => nat_dec (mul q (Nat.succ k)) n) n with
    | .inl ⟨q, _, h, _⟩ => .inl ⟨q, h⟩
    | .inr miss => .inr fun ⟨q, h⟩ => miss q (quotient_bound k n q h) h

def dec_divides_staged := N1.atStage 8 dec_divides

def two_more : Nat -> Nat :=
  fun k => Nat.succ (Nat.succ k)

def divisor_bound (d k : Nat) : Divides d (Nat.succ k) → LE d (Nat.succ k)
  | ⟨.zero, h⟩ => N1.empty_elim _ (zero_ne_succ k h)
  | ⟨.succ q, h⟩ => ⟨mul q d, N1.chain (add_comm (mul q d) d) h⟩

def lt_unshift (i j : Nat) : LT (Nat.succ i) (Nat.succ j) → LT i j
  | ⟨g, h⟩ => ⟨g, N1.chain (N1.reverse (add_succ_r g i))
      (succ_inj_sym (add g (Nat.succ i)) j h)⟩

def around_one (P : Nat → Type) (n : Nat)
    (below : P 0) (atOne : P 1) (above : (w : Nat) → P (two_more w)) : P n :=
  match n with
  | .zero => below
  | .succ .zero => atOne
  | .succ (.succ w) => above w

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
    let p := two_more i
    let result := fun d => N1.Sum (E d one_nat) (E d p)
    ⟨⟨i, add_comm i two_nat⟩, fun d =>
      around_one (fun t => Divides t p → result t) d
        (fun h => N1.empty_elim _ (zero_ne_succ (Nat.succ i)
          (N1.chain (N1.reverse (mul_zero_r (N1.fst h))) (N1.snd h))))
        (fun _ => N1.Sum.inl (N1.Eq.refl))
        (fun j h =>
          N1.sum_ind (fun _ => result (two_more j))
            (split_le _ p (divisor_bound (two_more j) (Nat.succ i) h))
            N1.Sum.inr
            (fun smaller => N1.empty_elim _ (earlier j
              (lt_unshift j i (lt_unshift (Nat.succ j) (Nat.succ i) smaller))
              (div_trans (two_more j) p (two_more k) h hit))))⟩

-- [PROVED | CertMLTT | U(0)] exists_prime_divisor
def exists_prime_divisor (k : Nat) :
    N1.Sig Nat (fun p => N1.Pair (PrimeWitness p) (Divides p (two_more k))) :=
  let n := two_more k
  match bounded_minimum (fun i => Divides (two_more i) n)
      (fun i => dec_divides (two_more i) n) k with
  | .inl ⟨i, _, hit, earlier⟩ => ⟨two_more i, least_prime k i hit earlier, hit⟩
  | .inr miss => N1.empty_elim _ (miss k (le_refl k) (div_refl n))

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
  fun _ h =>
    let w := (N1.fst h);
    ⟨w,
      N1.chain (N1.reverse (N1.snd h))
          (add_comm w two_nat)⟩

def quotient_strict :
    (u : Nat) ->
    (w : Nat) ->
    (n : Nat) ->
    E (mul (Nat.succ u) (two_more w)) n ->
    LT (Nat.succ u) n :=
  fun u w _ h =>
    let q := (Nat.succ u);
    let m := (mul q (Nat.succ w));
    ⟨add w (mul u (Nat.succ w)),
      N1.chain (add_comm m q)
          (N1.chain (N1.reverse (mul_succ_r q (Nat.succ w))) h)⟩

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
              (N1.reverse e))); let l := (N1.fst f); let v :=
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
              (N1.chain (N1.mapEq (fun (t : Nat) => mul t p) (N1.snd cert)) h))))

-- [PROVED | CertMLTT | U(0)] factor_nonzero
def factor_nonzero : (n : Nat) -> nonzero n -> Factorization n :=
  let P := fun n => nonzero n → Factorization n
  strong_ind P (fun n =>
    around_one (fun t => ((i : Nat) → LT i t → P i) → P t) n
      (fun _ nz => N1.empty_elim _ (nz (N1.Eq.refl)))
      (fun _ _ => ⟨0, N1.Unit.tt, N1.Unit.tt, N1.Eq.refl⟩)
      (fun j smaller _ =>
        let pd := exists_prime_divisor j
        let divides := N1.snd (N1.snd pd)
        reduce_factor j (N1.fst pd) (N1.fst divides)
          (N1.fst (N1.snd pd)) (N1.snd divides) smaller))

def factor_nonzero_staged := N1.atStage 8 factor_nonzero

-- [PROVED | CertMLTT | U(0)] fta_existence
def fta_existence : (k : Nat) -> Factorization (Nat.succ k) :=
  fun k =>
    factor_nonzero (Nat.succ k)
        (fun (e : E (Nat.succ k) 0) => zero_ne_succ k
          (N1.reverse e))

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
            (N1.reverse h)))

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
              (N1.reverse h)); @N1.Sig.mk Nat
            (fun (q1 : Nat) => N1.Eq Nat (mul q1 d) g) 0 (N1.reverse gz))
          (fun (k : Nat)
            (_ :
              (fun (k1 : Nat) => E (mul k1 d)
                (add (mul (Nat.succ j) d) g) ->
                Divides d g) k)
            (h : E (mul (Nat.succ k) d)
              (add (mul (Nat.succ j) d) g)) => ih k
            (add_cancel_l d (mul k d)
              (add (mul j d) g)
              (N1.chain h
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
  fun d _ _ g dx dy h =>
    let q := (N1.fst dx);
    let v := (N1.fst dy);
    cancel_blocks d g v q
        (N1.chain (N1.snd dx)
          (N1.chain h
            (N1.mapEq (fun (t : Nat) => add t g) (N1.reverse (N1.snd dy)))))

def div_sum :
    (d : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    Divides d x ->
    Divides d y ->
    Divides d (add x y) :=
  fun d x _ dx dy =>
    let q := (N1.fst dx);
    let v := (N1.fst dy);
    ⟨add q v,
      N1.chain (mul_dist_l q v d)
          (N1.chain (N1.mapEq (fun (t : Nat) => add t (mul v d)) (N1.snd dx))
            (N1.mapEq (add x) (N1.snd dy)))⟩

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
  fun _ _ _ e h =>
    ⟨N1.fst h, N1.chain (N1.snd h) e⟩

-- [PROVED | CertMLTT | U(0)] mul_dist_r
def mul_dist_r :
    (c : Nat) ->
    (x : Nat) ->
    (y : Nat) ->
    E (mul c (add x y))
        (add (mul c x) (mul c y)) :=
  fun c x y =>
    N1.chain (mul_comm c (add x y))
        (N1.chain (mul_dist_l x y c)
          (N1.chain (N1.mapEq (fun (t : Nat) => add t (mul y c)) (mul_comm x c))
            (N1.mapEq (fun (t : Nat) => add (mul c x) t) (mul_comm y c))))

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
    let ⟨u, ⟨v, gap⟩⟩ := bez
    let x := mul u a
    let y := mul v b
    let dx := div_scale d a u (N1.fst h)
    let dy := div_scale d b v (N1.snd h)
    match gap with
    | .inl e => div_difference d x y g dx dy e
    | .inr e => div_difference d y x g dy dx e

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
  fun c _ y _ _ g hx hy h =>
    N1.chain hx
        (N1.chain (N1.mapEq (add c) h)
          (N1.chain (N1.reverse (add_assoc c y g))
            (N1.mapEq (fun (t : Nat) => add t g) (N1.reverse hy))))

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
    let ⟨u, ⟨v, gap⟩⟩ := bez
    let coef := (add (mul v q) u);
    let c := (mul (mul v q) b);
    let x := (mul u b);
    let y := (mul v r);
    let X := (mul coef b);
    let Y := (mul v a);
    let hx := (mul_dist_l (mul v q) u b);
    let hy :=
        (N1.chain (N1.mapEq (mul v) h) (N1.chain (mul_dist_r v (mul q b) r)
            (N1.mapEq (fun (t : Nat) => add t y)
              (N1.reverse (mul_assoc v q b)))));
    ⟨v, ⟨coef, match gap with
      | .inl e => .inr (translate_difference c x y X Y g hx hy e)
      | .inr e => .inl (translate_difference c y x Y X g hy hx e)⟩⟩

def gcd_step :
    (a : Nat) ->
    (d : Nat) ->
    ((r : Nat) -> LT r (Nat.succ d) -> (t : Nat) -> GCD t r) ->
    GCD a (Nat.succ d) :=
  fun a d v_rec =>
    let b := Nat.succ d
    let ⟨q, ⟨r, ⟨gap, ⟨h, bound⟩⟩⟩⟩ := euclid_div a d
    let l := N1.chain (add_comm gap r) bound
    let ⟨g, ⟨⟨gb, gr⟩, ⟨_, sub⟩⟩⟩ :=
      v_rec r ⟨gap, N1.mapEq Nat.succ l⟩ b
    let bez := bezout_lift a b q r g h sub
    ⟨g,
      ⟨⟨div_rewrite g (add (mul q b) r) a
          (N1.reverse h)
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
          (fun _ t =>
            ⟨t, ⟨⟨div_refl t, div_zero t⟩,
              ⟨(fun _ common => N1.fst common),
                ⟨one_nat, ⟨0, N1.Sum.inl (mul_one_l t)⟩⟩⟩⟩⟩)
          (fun j _ v_rec t => gcd_step t j v_rec)) b a

def euclid_gcd_bezout_staged := N1.atStage 8 euclid_gcd_bezout

def scaled_difference :
    (x : Nat) ->
    (y : Nat) ->
    (g : Nat) ->
    (b : Nat) ->
    E x (add y g) ->
    E (mul x b)
        (add (mul y b) (mul g b)) :=
  fun _ y g b h =>
    N1.chain (N1.mapEq (fun (t : Nat) => mul t b) h) (mul_dist_l y g b)

def product_swap :
    (u : Nat) ->
    (p : Nat) ->
    (b : Nat) ->
    E (mul (mul u p) b)
        (mul (mul u b) p) :=
  fun u p b =>
    N1.chain (mul_assoc u p b)
        (N1.chain (N1.mapEq (mul u) (mul_comm p b)) (N1.reverse (mul_assoc u b p)))

def coprime_product :
    (p : Nat) ->
    (a : Nat) ->
    (b : Nat) ->
    Bezout p a one_nat ->
    Divides p (mul a b) ->
    Divides p b :=
  fun p a b bez hab =>
    let ⟨u, ⟨v, gap⟩⟩ := bez
    let x := (mul u p);
    let y := (mul v a);
    let X := (mul x b);
    let Y := (mul y b);
    let B := (mul one_nat b);
    let dx := div_rewrite p (mul (mul u b) p) X
      (N1.reverse (product_swap u p b))
      ⟨mul u b, N1.Eq.refl⟩
    let dy :=
        (div_rewrite p (mul v (mul a b)) Y
          (N1.reverse (mul_assoc v a b))
          (div_scale p (mul a b) v hab));
    div_rewrite p B b (mul_one_l b)
      (match gap with
       | .inl e => div_difference p X Y B dx dy (scaled_difference x y one_nat b e)
       | .inr e => div_difference p Y X B dy dx (scaled_difference y x one_nat b e))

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

def indicator (t p : Nat) : Nat :=
  cond (isNeutral (natSign t p)) one_nat 0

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
        (N1.chain (N1.reverse (add_succ_r g (Nat.succ i))) e);
    let h2 :=
        (N1.chain (N1.reverse (add_succ_r g i))
          (succ_inj_sym (add g (Nat.succ i)) 0 h1));
    zero_ne_succ (add g i)
        (N1.reverse h2)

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
        (N1.reverse e)

def remove_tail :
    (p : Nat) ->
    (l : Nat) ->
    (v : Vec (Nat.succ l)) ->
    PrimeWitness (N1.fst v) ->
    Removed p l (N1.snd v) ->
    Removed p (Nat.succ l) v :=
  fun p _ v prime removed =>
    let h := (N1.fst v);
    let k := (N1.fst removed);
    let w := (N1.fst (N1.snd removed));
    let cert := (N1.snd (N1.snd removed));
    let prod := (partial_prod k w);
    ⟨Nat.succ k,
      ⟨⟨h, w⟩,
        ⟨⟨prime, N1.fst cert⟩,
          ⟨N1.chain (N1.mapEq (fun (x : Nat) => mul x h) (N1.fst (N1.snd cert)))
              (product_swap prod p h),
            fun t =>
              let H := (indicator t h);
              let P := (indicator t p);
              let c := (count t k w);
              N1.chain (N1.mapEq (add H)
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
  fun l v _ _ all h ih removed =>
    let p := (N1.fst v);
    let tail := (N1.snd v);
    let k := (N1.fst removed);
    let z := (N1.fst (N1.snd removed));
    let cert := (N1.snd (N1.snd removed));
    let x := (partial_prod l tail);
    let y := (partial_prod k z);
    let eq :=
        (prime_cancel p x y (N1.fst all)
          (N1.chain h (N1.fst (N1.snd cert))));
    let counts := (ih k z (N1.fst cert) eq);
    fun t =>
      let i := (indicator t p);
      N1.chain (N1.mapEq (add i) (counts t)) (N1.reverse ((N1.snd (N1.snd cert)) t))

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
                (N1.reverse h)))))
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

def nonpositive : θ → N1.Bool
  | .positive => .bfalse
  | _ => .btrue

def nat_le_bool (a b : Nat) : N1.Bool := nonpositive (natSign a b)

def Mono : Type 0 :=
  v_List Nat

def Poly : Type 0 :=
  v_List Mono

def monoSign : Mono → Mono → θ :=
  list_rec Nat (Mono → θ)
    (list_rec Nat θ .neutral (fun _ _ _ => .negative))
    (fun a _ compare => list_rec Nat θ .positive
      (fun b tail _ => firstSign (natSign a b) (compare tail)))

def mono_le_bool (a b : Mono) : N1.Bool := nonpositive (monoSign a b)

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
          (N1.chain (N1.mapEq (op (value y)) ih)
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
        (fun (_u : N1.Unit) => N1.reverse (left_id (ev ys)))
        (fun (k : Nat) (v : Seq A (Nat.succ k))
          (ih :
            (fun (z : v_List A) => E
              (ev (merge A le z ys)) (op (ev z) (ev ys)))
            (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) k (N1.snd v))) => let x :=
          (N1.fst v); let tail : (v_List A) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => Seq A n) k (N1.snd v)); let merged :=
          (merge A le tail ys); let a := (value x); let b := (ev tail); let c :=
          (ev ys); N1.chain (insert_sound A le unit op value swap x merged)
          (N1.chain
            (N1.mapEq (op a) ih) (N1.reverse (assoc a b c)))) (N1.fst xs) (N1.snd xs)

def mul_swap : SwapLaw mul :=
  fun x y z =>
    N1.chain (N1.reverse (mul_assoc x y z))
        (N1.chain (N1.mapEq (fun (t : Nat) => mul t z) (mul_comm x y)) (mul_assoc y x z))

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
        (fun (_u : N1.Unit) => N1.reverse (mul_zero_r a))
        (fun (k : Nat) (v : Seq Mono (Nat.succ k))
          (ih :
            (fun (z : v_List Mono) => E
              (ev (times_mono m z)) (mul a (ev z)))
            (@N1.Sig.mk Nat (fun (n : Nat) => Seq Mono n) k
              (N1.snd v))) => let x := (N1.fst v); let tail : (Poly) :=
          (@N1.Sig.mk Nat (fun (n : Nat) => Seq Mono n) k (N1.snd v));
          let acc := (times_mono m tail); let prod :=
          (mono_mul m x); let b := (val x); let c := (ev tail); N1.chain
          (insert_sound Mono mono_le_bool 0
            add val add_swap prod acc)
          (N1.chain (N1.mapEq (fun (t : Nat) => add t (ev acc)) (mono_mul_sound rho m x))
            (N1.chain (N1.mapEq (fun (t : Nat) => add (mul a b) t) ih)
              (N1.reverse (mul_dist_r a b c))))) (N1.fst q) (N1.snd q)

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
          (times_mono m q); let a := (val m); let b := (ev tail); N1.chain
          (poly_add_sound rho row acc)
          (N1.chain
            (N1.mapEq (fun (t : Nat) => add t (ev acc)) (times_mono_sound rho m q))
            (N1.chain (N1.mapEq (fun (t : Nat) => add (mul a c) t) ih)
              (N1.reverse (mul_dist_l a b c))))) (N1.fst p) (N1.snd p)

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
        (fun (i : Nat) => N1.chain (add_zero_r (mul (rho i) one_nat))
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
  fun rho _ f sound p q x _ h k =>
    let ev := (poly_eval rho);
    N1.chain (sound p q)
        (N1.chain (N1.mapEq (fun (t : Nat) => f t (ev q)) h) (N1.mapEq (f x) k))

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
    N1.chain (N1.reverse (norm_sound rho i e))
      (N1.chain (N1.mapEq (poly_eval rho) h) (norm_sound rho j f))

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

def Equivalent.{u,v} (A : Type u) (B : Type v) := N1.Pair (A → B) (B → A)

def nno_rec.{u} (X : Type u) (z : X) (step : X → X) (n : Nat) : X :=
  N1.nat_ind (fun _ => X) n z (fun _ x => step x)

def nno_universal.{u} (X : Type u) (z : X) (step : X → X) :
    N1.Sig (Nat → X) fun f => N1.Pair (N1.Eq X (f 0) z)
      (N1.Pair ((n : Nat) → N1.Eq X (f (Nat.succ n)) (step (f n)))
        ((g : Nat → X) → N1.Eq X (g 0) z → ((n : Nat) → N1.Eq X (g (Nat.succ n)) (step (g n))) →
          (n : Nat) → N1.Eq X (g n) (f n))) :=
  let f := nno_rec X z step
  ⟨f, ⟨N1.Eq.refl, ⟨fun _ => N1.Eq.refl, fun g start next n =>
    N1.nat_ind (fun k => N1.Eq X (g k) (f k)) n start
      (fun k ih => N1.chain (next k) (N1.mapEq step ih))⟩⟩⟩

def epsilon_twice : (s : θ) → N1.Eq θ (ε (ε s)) s
  | .positive => N1.Eq.refl
  | .neutral => N1.Eq.refl
  | .negative => N1.Eq.refl

def position_period (s : θ) (n : Nat) :
    N1.Eq θ (nno_rec θ s ε (Nat.succ (Nat.succ n))) (nno_rec θ s ε n) :=
  epsilon_twice (nno_rec θ s ε n)

def polarity_basis.{u} (P : θ → Type u) (closed : (s : θ) → P s → P (ε s)) :
    Equivalent ((s : θ) → P s) (N1.Pair (P .positive) (P .neutral)) :=
  ⟨fun all => ⟨all .positive, all .neutral⟩, fun seeds =>
    fun | .positive => N1.fst seeds
        | .neutral => N1.snd seeds
        | .negative => closed .positive (N1.fst seeds)⟩

def Rooms (n : Nat) : Type :=
  N1.nat_ind (fun _ => Type) n N1.Empty (fun _ A => N1.Sum N1.Unit A)

def Rooms.head {A : Type} : N1.Sum N1.Unit A := N1.Sum.inl N1.Unit.tt

def Rooms.tail {A : Type} (a : A) : N1.Sum N1.Unit A := N1.Sum.inr a

def Rooms.cases.{u} {A : Type} (P : N1.Sum N1.Unit A → Type u) (x : N1.Sum N1.Unit A)
    (h : P Rooms.head) (t : (a : A) → P (Rooms.tail a)) : P x :=
  N1.sum_ind P x (fun w => N1.unit_ind (fun v => P (N1.Sum.inl v)) w h) t

def Rooms.delete {A : Type} (r x : N1.Sum N1.Unit A) : Not0 (N1.Eq _ x r) → A :=
  Rooms.cases (fun y => Not0 (N1.Eq _ y r) → A) x
    (Rooms.cases (fun z => Not0 (N1.Eq _ Rooms.head z) → A) r
      (fun h => N1.empty_elim A (h N1.Eq.refl)) (fun a _ => a))
    (fun a _ => a)

def Rooms.delete_injective {A : Type} (r x y : N1.Sum N1.Unit A)
    (hx : Not0 (N1.Eq _ x r)) (hy : Not0 (N1.Eq _ y r))
    (h : N1.Eq A (Rooms.delete r x hx) (Rooms.delete r y hy)) : N1.Eq _ x y :=
  let P := fun (a b : N1.Sum N1.Unit A) =>
    (ha : Not0 (N1.Eq _ a r)) → (hb : Not0 (N1.Eq _ b r)) →
    N1.Eq A (Rooms.delete r a ha) (Rooms.delete r b hb) → N1.Eq _ a b
  let mixed : (a : A) → (ha : Not0 (N1.Eq _ Rooms.head r)) → Not0 (N1.Eq _ (Rooms.tail a) r) →
      N1.Eq A a (Rooms.delete r Rooms.head ha) → N1.Empty :=
    fun a => Rooms.cases (fun z => (ha : Not0 (N1.Eq _ Rooms.head z)) → Not0 (N1.Eq _ (Rooms.tail a) z) →
        N1.Eq A a (Rooms.delete z Rooms.head ha) → N1.Empty) r
      (fun ha _ _ => ha N1.Eq.refl) (fun _ _ hb e => hb (N1.mapEq Rooms.tail e))
  Rooms.cases (fun a => P a y) x
    (Rooms.cases (P Rooms.head) y (fun _ _ _ => N1.Eq.refl)
      (fun b ha hb e => N1.empty_elim _ (mixed b ha hb (N1.reverse e))))
    (fun a => Rooms.cases (P (Rooms.tail a)) y
      (fun ha hb e => N1.empty_elim _ (mixed a hb ha e))
      (fun _ _ _ e => N1.mapEq Rooms.tail e)) hx hy h

def finite_no_embedding (n : Nat) (f : N1.Sum N1.Unit (Rooms n) → Rooms n)
    (inj : (x y : N1.Sum N1.Unit (Rooms n)) → N1.Eq _ (f x) (f y) → N1.Eq _ x y) : N1.Empty :=
  let P := fun (A : Type) => (g : N1.Sum N1.Unit A → A) →
    ((x y : N1.Sum N1.Unit A) → N1.Eq A (g x) (g y) → N1.Eq _ x y) → N1.Empty
  N1.nat_ind (fun k => P (Rooms k)) n (fun g _ => g Rooms.head)
    (fun k ih g i =>
      let A := Rooms (Nat.succ k)
      let decode := fun (x : A) (y : N1.Sum N1.Unit A) =>
        Rooms.cases (fun _ => Type) y N1.Empty (fun z => N1.Eq A x z)
      let reflect := fun (x : A) (y : N1.Sum N1.Unit A) (e : N1.Eq _ (g (Rooms.tail x)) (g y)) =>
        N1.eq_ind _ (Rooms.tail x) (fun z _ => decode x z) N1.Eq.refl y (i (Rooms.tail x) y e)
      let away := fun x => reflect x Rooms.head
      ih (fun x => Rooms.delete (g Rooms.head) (g (Rooms.tail x)) (away x))
        (fun x y e => reflect x (Rooms.tail y)
          (Rooms.delete_injective (g Rooms.head) (g (Rooms.tail x)) (g (Rooms.tail y)) (away x) (away y) e))) f inj

def finite_no_hotel (n : Nat) (e : Iso (N1.Sum N1.Unit (Rooms n)) (Rooms n)) : N1.Empty :=
  let f := N1.fst e
  let g := N1.fst (N1.snd e)
  let left := N1.fst (N1.snd (N1.snd e))
  finite_no_embedding n f (fun x y h =>
    N1.chain (N1.reverse (left x)) (N1.chain (N1.mapEq g h) (left y)))

-- 5. In INFINITE N-theory cardinal arithmetic (`NOmega = Nat`),
--    `1 + NOmega ~= NOmega` (Hilbert's Hotel — EXACT constructive bijection!):
def hh_to : N1.Sum N1.Unit Nat → Nat
  | .inl _ => 0
  | .inr n => Nat.succ n

def hh_from : Nat → N1.Sum N1.Unit Nat
  | .zero => Rooms.head
  | .succ n => Rooms.tail n

def hilbert_hotel_iso : Iso (N1.Sum N1.Unit Nat) Nat :=
  ⟨hh_to, ⟨hh_from,
    ⟨fun | .inl .tt => N1.Eq.refl | .inr _ => N1.Eq.refl,
     fun | .zero => N1.Eq.refl | .succ _ => N1.Eq.refl⟩⟩⟩

def hilbert_hotel_iso_staged := N1.atStage 8 hilbert_hotel_iso

-- [PROVED | CertMLTT | U(1)] disprove_cardinal_cancellation
def disprove_cardinal_cancellation :
    Refutation.{1}
        ((X : Type 0) -> Refutation.{0} (Iso.{0} (N1.Sum N1.Unit X) X)) :=
  fun cancel_all => cancel_all Nat hilbert_hotel_iso

def disprove_cardinal_cancellation_staged := N1.atStage 8 disprove_cardinal_cancellation

def HQ.positivePhase : HQ :=
  let h := QRat.rat ZInt.one (Pos.xO Pos.xH)
  HQ.mk (QRat.neg h) h h h

def HQ.phase : θ → HQ
  | .positive => HQ.positivePhase
  | .neutral => HQ.one
  | .negative => HQ.conj HQ.positivePhase

def HQ.phase_conjugate : (s : θ) → Eq (HQ.phase (ε s)) (HQ.conj (HQ.phase s))
  | .positive => Eq.refl _
  | .neutral => Eq.refl _
  | .negative => Eq.refl _

def HQ.phase_square : (s : θ) → HQ.Eqv (HQ.mul (HQ.phase s) (HQ.phase s)) (HQ.phase (ε s))
  | .positive => ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩
  | .neutral => ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩
  | .negative => ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩

def HQ.phase_inverse : (s : θ) → HQ.Eqv (HQ.mul (HQ.phase (ε s)) (HQ.phase s)) HQ.one
  | .positive => ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩
  | .neutral => ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩
  | .negative => ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩

def HQ.phase_cubic (s : θ) : HQ.Eqv (HQ.mul (HQ.mul (HQ.phase s) (HQ.phase s)) (HQ.phase s)) HQ.one :=
  HQ.eqv_trans (HQ.mul_congr (HQ.phase_square s) (HQ.eqv_refl _)) (HQ.phase_inverse s)

def HQ.phase_unit : (s : θ) → QRat.Eqv (HQ.normSqScalar (HQ.phase s)) QRat.one
  | .positive => Eq.refl _
  | .neutral => Eq.refl _
  | .negative => Eq.refl _

def HQ.phase_sign : (s : θ) → (d : Pos) →
    Eq (ZInt.sign (ZInt.mul (HQ.phase s).x.num (ZInt.pos d))) s
  | .positive, _ => Eq.refl _
  | .neutral, _ => Eq.refl _
  | .negative, _ => Eq.refl _

def HQ.phase_faithful (s t : θ) (h : HQ.Eqv (HQ.phase s) (HQ.phase t)) : Eq s t :=
  Eq.trans (Eq.symm (HQ.phase_sign s (HQ.phase t).x.den))
    (Eq.trans (congrArg ZInt.sign h.right.left) (HQ.phase_sign t (HQ.phase s).x.den))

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

def alternatingSum {A : Type} (add sub : A → A → A) : θ → A → List A → A
  | _, acc, .nil => acc
  | p, acc, .cons x xs =>
    alternatingSum add sub (ε p) (bySign p (sub acc x) acc (add acc x)) xs

def alternatingTriple {A : Type} (add sub mul : A → A → A) (a b c : A) : A :=
  let t := fun x y z => mul (mul x y) z
  alternatingSum add sub .negative (t a b c)
    (.cons (t a c b) (.cons (t b c a) (.cons (t b a c) (.cons (t c a b) (.cons (t c b a) .nil)))))

def alternatingQuad {A : Type} (add sub mul : A → A → A)
    (t : A → A → A → A) (a b c d : A) : A :=
  alternatingSum add sub .negative (mul a (t b c d))
    (.cons (mul b (t a c d)) (.cons (mul c (t a b d)) (.cons (mul d (t a b c)) .nil)))

def s3_alt := alternatingTriple HQ.add HQ.sub HQ.mul

def s3_alt_hq_ast (a b c : HQExpr) : HQExpr :=
  HQExpr.callDef (.cons a (.cons b (.cons c .nil)))
    (alternatingTriple HQExpr.add HQExpr.sub HQExpr.mul (.lvar 0) (.lvar 1) (.lvar 2))

def s4_alt := alternatingQuad HQ.add HQ.sub HQ.mul s3_alt

def s4_alt_hq_ast (a b c d : HQExpr) : HQExpr :=
  HQExpr.callDef (.cons a (.cons b (.cons c (.cons d .nil))))
    (alternatingQuad HQExpr.add HQExpr.sub HQExpr.mul s3_alt_hq_ast
      (.lvar 0) (.lvar 1) (.lvar 2) (.lvar 3))

def K4.b := HQExpr.varR 0
def K4.x := HQExpr.varR 1
def K4.y := HQExpr.varR 2
def K4.z := HQExpr.varR 3
def K4.w := HQExpr.varR 4
def K4.four := Pos.xO (Pos.xO Pos.xH)
def K4.nine := HQExpr.constZInt (ZInt.pos (Pos.xI K4.four))
def K4.bound := HQExpr.divPos K4.nine K4.four
def K4.zero := HQExpr.constZInt ZInt.zero
def K4.one := HQExpr.constZInt (ZInt.pos Pos.xH)
def K4.sum := HQExpr.add (HQExpr.add (HQExpr.add K4.x K4.y) K4.z) K4.w
def K4.squares := HQExpr.add (HQExpr.add (HQExpr.add (HQExpr.pow K4.x 2) (HQExpr.pow K4.y 2))
    (HQExpr.pow K4.z 2)) (HQExpr.pow K4.w 2)
def K4.edge := fun (i j : HQExpr) => HQExpr.pow (HQExpr.sub i j) 2
def K4.lap := HQExpr.add (HQExpr.add (HQExpr.add (HQExpr.add (HQExpr.add
    (K4.edge K4.x K4.y) (K4.edge K4.x K4.z)) (K4.edge K4.x K4.w)) (K4.edge K4.y K4.z)) (K4.edge K4.y K4.w)) (K4.edge K4.z K4.w)
def K4.betaPoly := QPoly.var 0
def K4.c1 := QPoly.neg (QPoly.mul K4.betaPoly (HQExpr.norm List.nil K4.sum).w)
def K4.c2 := QPoly.mul K4.betaPoly (QPoly.constRat (ZInt.pos K4.four) Pos.xH)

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
  let vars := envOf (List.cons beta (List.cons f1 (List.cons f2 (List.cons f3 (List.cons f4 List.nil)))))
  verify_sos_ge vars (HQExpr.mul K4.b K4.lap) K4.nine
    (List.cons (Prod.mk (HQExpr.sub K4.sum K4.zero) 0)
      (List.cons (Prod.mk (HQExpr.sub K4.squares K4.one) 0) List.nil))
    (And.intro (@eq_comp_zero vars K4.sum K4.zero 0 h_eq_1)
      (And.intro (@eq_comp_zero vars K4.squares K4.one 0 h_eq_2) True.intro))
    (List.cons (GeAtom.hyp (HQExpr.sub K4.b K4.bound)) List.nil)
    (And.intro (@ge_from_hq_le vars K4.bound K4.b h_ge_5) True.intro)
    (List.cons K4.c1 (List.cons K4.c2 List.nil)) List.nil
    (List.cons (Prod.mk 0 (Prod.mk (ZInt.pos K4.four) (Prod.mk Pos.xH List.nil))) List.nil)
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

def NPos.{u} (X : Polar.{u}) := N1.fst X
def NNeg.{u} (X : Polar.{u}) := N1.fst (N1.snd X)
def NClash.{u} (X : Polar.{u}) : NPos X → NNeg X → N1.Empty := N1.snd (N1.snd X)

def signedPoint.{u} (P F : Type u) (reject : F → N1.Empty) (s : θ) : Polar.{u} :=
  let side (t : θ) := bySign t F F P
  let clash : (t : θ) → side t → side (ε t) → N1.Empty
    | .positive => fun _ r => reject r
    | .neutral  => fun p _ => reject p
    | .negative => fun p _ => reject p
  ⟨side s, ⟨side (ε s), clash s⟩⟩

def ofPolarity.{u} : θ → Polar.{u} :=
  signedPoint (N1.ULift.{0,u} N1.Unit) (N1.ULift.{0,u} N1.Empty) (fun | .up e => e)

def groundPoint := signedPoint N1.Unit N1.Empty id

def Morphism.{u} (X Y : Polar.{u}) : Type u :=
  N1.Sig (NPos X → NPos Y) fun f =>
    N1.Sig (NNeg Y → NNeg X) fun g =>
      (p : NPos X) → (r : NNeg Y) → N1.Eq N1.Empty (NClash Y (f p) r) (NClash X p (g r))

def morphism.{u} {X Y : Polar.{u}} (f : NPos X → NPos Y) (g : NNeg Y → NNeg X) :
    Morphism X Y :=
  ⟨f, ⟨g, fun p r => N1.empty_elim _ (NClash Y (f p) r)⟩⟩

def DN.{u} (P : Type u) := Refutation (Refutation P)

def NTop : Polar.{0} := groundPoint .positive

def NDual.{u} (X : Polar.{u}) : Polar.{u} :=
  ⟨NNeg X, ⟨NPos X, fun r p => NClash X p r⟩⟩

def NTensor.{u} (X Y : Polar.{u}) : Polar.{u} :=
  ⟨N1.Pair (NPos X) (NPos Y), ⟨N1.Sum (NNeg X) (NNeg Y), fun p r =>
    match r with
    | .inl rx => NClash X (N1.fst p) rx
    | .inr ry => NClash Y (N1.snd p) ry⟩⟩

def NId.{u} (X : Polar.{u}) : Morphism X X :=
  ⟨id, ⟨id, fun _ _ => N1.Eq.refl⟩⟩

def NId_staged.{u} := N1.atStage 6 NId.{u}

def NComp.{u} (X Y Z : Polar.{u}) (f : Morphism X Y) (g : Morphism Y Z) : Morphism X Z :=
  ⟨fun p => N1.fst g (N1.fst f p),
   ⟨fun r => N1.fst (N1.snd f) (N1.fst (N1.snd g) r),
    fun p r => N1.chain (N1.snd (N1.snd g) (N1.fst f p) r)
      (N1.snd (N1.snd f) p (N1.fst (N1.snd g) r))⟩⟩

def NComp_staged.{u} := N1.atStage 6 NComp.{u}

def NDualMap.{u} (X Y : Polar.{u}) (m : Morphism X Y) : Morphism (NDual Y) (NDual X) :=
  ⟨N1.fst (N1.snd m), ⟨N1.fst m, fun r p => N1.reverse (N1.snd (N1.snd m) p r)⟩⟩

def NDualMap_staged.{u} := N1.atStage 6 NDualMap.{u}

def Lift.{u} (X : Polar.{u}) : Polar.{u+1} :=
  ⟨N1.Pair (Type u) (NPos X), ⟨N1.Pair (Type u) (NNeg X),
    fun p r => NClash X (N1.snd p) (N1.snd r)⟩⟩

def StageAdd := add
def StageLT := LT

def StageGuard.{u} (s t : Nat) (X : Polar.{u}) : Polar.{u} :=
  ⟨N1.Pair (StageLT s t) (NPos X), ⟨N1.Sum (Refutation (StageLT s t)) (NNeg X), fun p r =>
    match r with
    | .inl deny => deny (N1.fst p)
    | .inr rx => NClash X (N1.snd p) rx⟩⟩

def stage_add_succ_r := add_succ_r
def stage_zero_ne_succ (n : Nat) (h : E (Nat.succ n) 0) := zero_ne_succ n (sym _ _ h)
def stage_pred := pred_nat
def stage_succ_inj := succ_inj_sym
def stage_lt_unshift := lt_unshift

def StageGuard_irreflexive (s : Nat) (gap : StageLT s s) : N1.Empty :=
  lt_ne gap N1.Eq.refl

def StageGuard_irreflexive_staged := N1.atStage 6 StageGuard_irreflexive

def NZero := NDual NTop

def NPlus.{u} (X Y : Polar.{u}) := NDual (NTensor (NDual X) (NDual Y))

def Lift_commutes_dual.{u} (X : Polar.{u}) :
    N1.Pair (N1.Eq (Type (u+1)) (NPos (Lift (NDual X))) (NPos (NDual (Lift X))))
            (N1.Eq (Type (u+1)) (NNeg (Lift (NDual X))) (NNeg (NDual (Lift X)))) :=
  ⟨N1.Eq.refl, N1.Eq.refl⟩

def Lift_commutes_dual_staged.{u} := N1.atStage 6 Lift_commutes_dual.{u}

def NBuild.{u} (X Y : Polar.{u}) (m : Morphism X Y) (stable : DN (NPos Y) → NPos Y)
    (h : DN (NPos X)) : NPos Y :=
  stable (fun deny => h (fun p => deny (N1.fst m p)))

def NBuild_staged.{u} := N1.atStage 6 NBuild.{u}

def NKill.{u} (X Y : Polar.{u}) (m : Morphism X Y) (h : DN (NPos X)) : Refutation (NNeg Y) :=
  fun r => h (fun p => NClash Y (N1.fst m p) r)

def NKill_staged.{u} := N1.atStage 6 NKill.{u}

def true_of_not_false : (b : N1.Bool) → Refutation (N1.Eq N1.Bool b .bfalse) → N1.Eq N1.Bool b .btrue
  | .btrue, _ => N1.Eq.refl
  | .bfalse, deny => N1.empty_elim _ (deny N1.Eq.refl)

def unrefutable_u0_proves_pi01.{u} (check : Nat → N1.Bool) (R : Type u)
    (refute : N1.Sig Nat (fun n => N1.Eq N1.Bool (check n) .bfalse) → R)
    (deny : Refutation R) (n : Nat) : N1.Eq N1.Bool (check n) .btrue :=
  true_of_not_false (check n) (fun h => deny (refute ⟨n, h⟩))

def unrefutable_u0_proves_pi01_staged.{u} := N1.atStage 6 unrefutable_u0_proves_pi01.{u}

def IsEmptyObj.{u} (X : Polar.{u}) := N1.Pair (Refutation (NPos X)) (Refutation (NNeg X))
def IsPosOnly.{u} (X : Polar.{u}) := Refutation (NNeg X)

def IsSubSing.{u} (X : Polar.{u}) :=
  N1.Pair ((a b : NPos X) → N1.Eq (NPos X) a b) ((a b : NNeg X) → N1.Eq (NNeg X) a b)

def NDual_involution.{u} : (X : Polar.{u}) → N1.Eq Polar (NDual (NDual X)) X
  | ⟨_, ⟨_, _⟩⟩ => N1.Eq.refl

def LiftHom.{u} {X Y : Polar.{u}} (f : Morphism X Y) : Morphism (Lift X) (Lift Y) :=
  morphism (fun p => ⟨N1.fst p, N1.fst f (N1.snd p)⟩)
    (fun r => ⟨N1.fst r, N1.fst (N1.snd f) (N1.snd r)⟩)

def SameMap.{u} {X Y : Polar.{u}} (f g : Morphism X Y) :=
  N1.Pair ((x : NPos X) → N1.Eq (NPos Y) (N1.fst f x) (N1.fst g x))
    ((r : NNeg Y) → N1.Eq (NNeg X) (N1.fst (N1.snd f) r) (N1.fst (N1.snd g) r))

def NTop_terminal (X : Polar.{0}) : Morphism X NTop :=
  morphism (fun _ => N1.Unit.tt) (N1.empty_elim _)

def NZero_initial (X : Polar.{0}) : Morphism NZero X :=
  NDualMap _ _ (NTop_terminal (NDual X))

def NTop_unique {X : Polar.{0}} (f : Morphism X NTop) : SameMap f (NTop_terminal X) :=
  ⟨fun x => N1.unit_ind (fun u => N1.Eq N1.Unit u N1.Unit.tt) (N1.fst f x) N1.Eq.refl,
   fun e => N1.empty_elim _ e⟩

def NZero_unique {X : Polar.{0}} (f : Morphism NZero X) : SameMap f (NZero_initial X) :=
  let h := NTop_unique (NDualMap _ _ f)
  ⟨N1.snd h, N1.fst h⟩

def NLeft.{u} (X Y : Polar.{u}) : Morphism (NTensor X Y) X :=
  morphism (fun p => N1.fst p) N1.Sum.inl

def NRight.{u} (X Y : Polar.{u}) : Morphism (NTensor X Y) Y :=
  morphism (fun p => N1.snd p) N1.Sum.inr

def NPair.{u} {Z X Y : Polar.{u}} (f : Morphism Z X) (g : Morphism Z Y) :
    Morphism Z (NTensor X Y) :=
  morphism (fun x => ⟨N1.fst f x, N1.fst g x⟩)
    (fun | .inl r => N1.fst (N1.snd f) r | .inr r => N1.fst (N1.snd g) r)

def NPair_beta.{u} {Z X Y : Polar.{u}} (f : Morphism Z X) (g : Morphism Z Y) :
    N1.Pair (SameMap (NComp _ _ _ (NPair f g) (NLeft X Y)) f)
            (SameMap (NComp _ _ _ (NPair f g) (NRight X Y)) g) :=
  ⟨⟨fun _ => N1.Eq.refl, fun _ => N1.Eq.refl⟩, ⟨fun _ => N1.Eq.refl, fun _ => N1.Eq.refl⟩⟩

def N1.pair_ext.{u} {A B : Type u} : (p q : N1.Pair A B) →
    N1.Eq A (N1.fst p) (N1.fst q) → N1.Eq B (N1.snd p) (N1.snd q) → N1.Eq (N1.Pair A B) p q
  | ⟨_, _⟩, ⟨_, _⟩, .refl, .refl => N1.Eq.refl

def NPair_unique.{u} {Z X Y : Polar.{u}} (h : Morphism Z (NTensor X Y))
    (f : Morphism Z X) (g : Morphism Z Y)
    (l : SameMap (NComp _ _ _ h (NLeft X Y)) f)
    (r : SameMap (NComp _ _ _ h (NRight X Y)) g) : SameMap h (NPair f g) :=
  ⟨fun x => N1.pair_ext _ _ (N1.fst l x) (N1.fst r x),
   fun | .inl a => N1.snd l a | .inr b => N1.snd r b⟩

def NTensorMap.{u} {X Y A B : Polar.{u}} (f : Morphism X A) (g : Morphism Y B) :
    Morphism (NTensor X Y) (NTensor A B) :=
  NPair (NComp _ _ _ (NLeft X Y) f) (NComp _ _ _ (NRight X Y) g)

def NInl.{u} (X Y : Polar.{u}) : Morphism X (NPlus X Y) :=
  NDualMap _ _ (NLeft (NDual X) (NDual Y))

def NInr.{u} (X Y : Polar.{u}) : Morphism Y (NPlus X Y) :=
  NDualMap _ _ (NRight (NDual X) (NDual Y))

def NCopair.{u} {Z X Y : Polar.{u}} (f : Morphism X Z) (g : Morphism Y Z) :
    Morphism (NPlus X Y) Z :=
  NDualMap _ _ (NPair (NDualMap _ _ f) (NDualMap _ _ g))

def NCopair_beta.{u} {Z X Y : Polar.{u}} (f : Morphism X Z) (g : Morphism Y Z) :
    N1.Pair (SameMap (NComp _ _ _ (NInl X Y) (NCopair f g)) f)
            (SameMap (NComp _ _ _ (NInr X Y) (NCopair f g)) g) :=
  ⟨⟨fun _ => N1.Eq.refl, fun _ => N1.Eq.refl⟩, ⟨fun _ => N1.Eq.refl, fun _ => N1.Eq.refl⟩⟩

def NCopair_unique.{u} {Z X Y : Polar.{u}} (h : Morphism (NPlus X Y) Z)
    (f : Morphism X Z) (g : Morphism Y Z)
    (l : SameMap (NComp _ _ _ (NInl X Y) h) f)
    (r : SameMap (NComp _ _ _ (NInr X Y) h) g) : SameMap h (NCopair f g) :=
  let e := NPair_unique (NDualMap _ _ h) (NDualMap _ _ f) (NDualMap _ _ g)
    ⟨N1.snd l, N1.fst l⟩ ⟨N1.snd r, N1.fst r⟩
  ⟨N1.snd e, N1.fst e⟩

def IsPosOnly.top : IsPosOnly NTop := id

def IsPosOnly.tensor.{u} {X Y : Polar.{u}} (hx : IsPosOnly X) (hy : IsPosOnly Y) :
    IsPosOnly (NTensor X Y)
  | .inl r => hx r
  | .inr r => hy r

def IsEmptyObj.dual.{u} {X : Polar.{u}} (h : IsEmptyObj X) : IsEmptyObj (NDual X) :=
  ⟨N1.snd h, N1.fst h⟩

def IsEmptyObj.tensor.{u} {X Y : Polar.{u}} (hx : IsEmptyObj X) (hy : IsEmptyObj Y) :
    IsEmptyObj (NTensor X Y) :=
  ⟨fun p => N1.fst hx (N1.fst p), IsPosOnly.tensor (X := X) (Y := Y) (N1.snd hx) (N1.snd hy)⟩

def IsSubSing.top : IsSubSing NTop :=
  ⟨fun | .tt, .tt => N1.Eq.refl, fun e _ => N1.empty_elim _ e⟩

def IsSubSing.dual.{u} {X : Polar.{u}} (h : IsSubSing X) : IsSubSing (NDual X) :=
  ⟨N1.snd h, N1.fst h⟩

def NComp_unit_left.{u} {X Y : Polar.{u}} (f : Morphism X Y) :
    SameMap (NComp _ _ _ (NId X) f) f :=
  ⟨fun _ => N1.Eq.refl, fun _ => N1.Eq.refl⟩

def NComp_unit_right.{u} {X Y : Polar.{u}} (f : Morphism X Y) :
    SameMap (NComp _ _ _ f (NId Y)) f :=
  ⟨fun _ => N1.Eq.refl, fun _ => N1.Eq.refl⟩

def NComp_assoc.{u} {W X Y Z : Polar.{u}} (f : Morphism W X) (g : Morphism X Y) (h : Morphism Y Z) :
    SameMap (NComp _ _ _ (NComp _ _ _ f g) h) (NComp _ _ _ f (NComp _ _ _ g h)) :=
  ⟨fun _ => N1.Eq.refl, fun _ => N1.Eq.refl⟩

def signLE (s t : θ) :=
  N1.Sum (N1.Eq θ s .negative) (N1.Sum (N1.Eq θ s t) (N1.Eq θ t .positive))

def signLE_reverse {s t : θ} : signLE s t → signLE (ε t) (ε s)
  | .inl h => .inr (.inr (N1.mapEq ε h))
  | .inr (.inl h) => .inr (.inl (N1.reverse (N1.mapEq ε h)))
  | .inr (.inr h) => .inl (N1.mapEq ε h)

def rejectPoint.{u} (e : N1.ULift.{0,u} N1.Empty) : N1.Empty :=
  match e with | .up x => x

def pointLE.{u} : (s t : θ) → Morphism.{u} (ofPolarity s) (ofPolarity t) → signLE s t
  | .negative, _, _ => .inl N1.Eq.refl
  | _, .positive, _ => .inr (.inr N1.Eq.refl)
  | .neutral, .neutral, _ => .inr (.inl N1.Eq.refl)
  | .neutral, .negative, m => N1.empty_elim _ (rejectPoint (N1.fst (N1.snd m) (N1.ULift.up N1.Unit.tt)))
  | .positive, .neutral, m => N1.empty_elim _ (rejectPoint (N1.fst m (N1.ULift.up N1.Unit.tt)))
  | .positive, .negative, m => N1.empty_elim _ (rejectPoint (N1.fst m (N1.ULift.up N1.Unit.tt)))

def realizeLE.{u} (s t : θ) (h : signLE s t) : Morphism.{u} (ofPolarity s) (ofPolarity t) :=
  let unit := N1.ULift.up.{0,u} N1.Unit.tt
  match h with
  | .inl e => N1.eq_ind θ .negative (fun a _ => Morphism.{u} (ofPolarity a) (ofPolarity t))
      (morphism (fun e => N1.empty_elim _ (rejectPoint e)) (fun _ => unit)) s (N1.reverse e)
  | .inr (.inl e) => N1.eq_ind θ s (fun a _ => Morphism.{u} (ofPolarity s) (ofPolarity a))
      (NId _) t e
  | .inr (.inr e) => N1.eq_ind θ .positive (fun a _ => Morphism.{u} (ofPolarity s) (ofPolarity a))
      (morphism (fun _ => unit) (fun e => N1.empty_elim _ (rejectPoint e))) t (N1.reverse e)

def point_morphism.{u} (s t : θ) :
    Equivalent (Morphism.{u} (ofPolarity s) (ofPolarity t)) (signLE s t) :=
  ⟨pointLE s t, realizeLE s t⟩

def bitSign : N1.Bool → θ
  | .btrue  => .positive
  | .bfalse => .negative

def positiveBit (s : θ) : N1.Bool := bySign s .bfalse .bfalse .btrue

def bit_roundtrip : (b : N1.Bool) → N1.Eq N1.Bool (positiveBit (bitSign b)) b
  | .btrue => N1.Eq.refl
  | .bfalse => N1.Eq.refl

def bnot_sym (b : N1.Bool) := positiveBit (ε (bitSign b))

def true_ne_false (h : N1.Eq N1.Bool .btrue .bfalse) : N1.Empty :=
  N1.eq_ind N1.Bool .btrue (fun b _ => NPos (groundPoint (bitSign b))) N1.Unit.tt .bfalse h

def epsilon_fixed : (s : θ) → N1.Eq θ s (ε s) → N1.Eq θ s .neutral
  | .positive, h => N1.empty_elim _ (true_ne_false (N1.mapEq positiveBit h))
  | .neutral, _ => N1.Eq.refl
  | .negative, h => N1.empty_elim _ (true_ne_false (N1.reverse (N1.mapEq positiveBit h)))

def bnot_sym_no_fix : (b : N1.Bool) → Refutation (N1.Eq N1.Bool b (bnot_sym b))
  | .btrue => true_ne_false
  | .bfalse => fun h => true_ne_false (N1.reverse h)

def NTwo := NPlus NTop NTop

def leftPoint : NPos NTwo := N1.Sum.inl N1.Unit.tt
def rightPoint : NPos NTwo := N1.Sum.inr N1.Unit.tt

def pointBit : NPos NTwo → N1.Bool
  | .inl _ => .btrue
  | .inr _ => .bfalse

def Nswap2 : Morphism NTwo NTwo :=
  morphism (fun p => N1.bool_ind (fun _ => NPos NTwo) (bnot_sym (pointBit p)) leftPoint rightPoint) id

def points_distinct (h : N1.Eq (NPos NTwo) leftPoint rightPoint) : N1.Empty :=
  true_ne_false (N1.mapEq pointBit h)

def N_generators_irreducible :
    N1.Pair (Refutation (IsEmptyObj NTop))
    (N1.Pair (Refutation (IsPosOnly NZero))
    (N1.Pair (Refutation (IsSubSing NTwo))
    (N1.Pair
      (N1.Pair (Refutation (N1.Eq (NPos NTwo) (N1.fst Nswap2 leftPoint) leftPoint))
        (N1.Eq (NPos NTwo) (N1.fst (NComp NTwo NTwo NTwo Nswap2 Nswap2) leftPoint) leftPoint))
    (N1.Pair (Refutation (IsSubSing (Lift NTop)))
      ((s : Nat) → N1.Pair (Refutation (IsEmptyObj (StageGuard s (Nat.succ s) NTop)))
        (Refutation (Morphism (StageGuard s (Nat.succ s) NTop) (StageGuard s s NTop)))))))) :=
  ⟨fun h => N1.fst h N1.Unit.tt,
  ⟨fun h => h N1.Unit.tt,
  ⟨fun h => points_distinct (N1.fst h leftPoint rightPoint),
  ⟨⟨fun h => points_distinct (N1.reverse h), N1.Eq.refl⟩,
  ⟨fun h => N1.eq_ind (NPos (Lift NTop)) ⟨N1.Unit, N1.Unit.tt⟩ (fun p _ => N1.fst p)
      N1.Unit.tt ⟨N1.Empty, N1.Unit.tt⟩ (N1.fst h ⟨N1.Unit, N1.Unit.tt⟩ ⟨N1.Empty, N1.Unit.tt⟩),
   fun s =>
    let p : NPos (StageGuard s (Nat.succ s) NTop) := ⟨⟨0, N1.Eq.refl⟩, N1.Unit.tt⟩
    ⟨fun h => N1.fst h p, fun m => StageGuard_irreflexive s (N1.fst (N1.fst m p))⟩⟩⟩⟩⟩⟩

def N_generators_irreducible_staged := N1.atStage 6 N_generators_irreducible

def N_U.{nu_u} : Polar.{max 1 (nu_u + 1)} :=
  ⟨Type nu_u, ⟨Refutation.{max 1 (nu_u + 1)} (Type nu_u), fun A nA => nA A⟩⟩

def travel (s : Nat) : (n : Nat) → N1.NatLt s (Nat.succ (StageAdd n s)) :=
  Nat.rec (N1.NatLe.refl (Nat.succ s))
    (fun n h => N1.NatLe.step _ (Nat.succ (StageAdd n s)) h)

def asLater {s t : Nat} (d : StageLT s t) : N1.NatLt s t :=
  N1.eq_ind Nat (Nat.succ (StageAdd (N1.fst d) s)) (fun n _ => N1.NatLt s n)
    (travel s (N1.fst d)) t (N1.snd d)

def asGap {s t : Nat} (later : N1.NatLt s t) : StageLT s t :=
  let gap := N1.NatLe.rec (motive := fun j _ => LE (Nat.succ s) j)
    ⟨0, N1.Eq.refl⟩ (fun j _ h => le_step _ j h) later
  ⟨N1.fst gap, N1.chain (N1.reverse (add_succ_r (N1.fst gap) s)) (N1.snd gap)⟩

def Binding.{u} {s : Nat} {P : Type u} (t : Nat) (p : N1.Staged s P) :=
  N1.Sig (N1.NatLt s t) fun later =>
    N1.Eq P (N1.Staged.proof (N1.Staged.reflect later p)) (N1.Staged.proof p)

def binding_exact.{u} {s : Nat} {P : Type u} (t : Nat) (p : N1.Staged s P) :
    Equivalent (Binding t p) (StageLT s t) :=
  ⟨fun bound => asGap (N1.fst bound), fun gap =>
    ⟨asLater gap, match p with | .mk _ => N1.Eq.refl⟩⟩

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
  ⟨N1.PropWitness.witness,
    ⟨⟨N1.PropLift.mk k4_1plus3_prime_above_9_4_staged.proof,
      ⟨hq_compass, ⟨hq_s4, ⟨hq_laver, ⟨hq_hopf, hq_sink⟩⟩⟩⟩⟩, N_U.{0}⟩⟩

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

def polarClosure.{u} (X : Polar.{u}) (p : NPos X) :
    N1.Pair (Refutation (Morphism X (NDual X))) (Morphism (NDual X) X) :=
  ⟨fun m => NClash X p (N1.fst m p), morphism (fun _ => p) (fun _ => p)⟩

def ftn_v2_consistent : Refutation (Morphism NTop NZero) :=
  N1.fst (polarClosure NTop N1.Unit.tt)

def ftn_v2_consistent_staged := N1.atStage 7 ftn_v2_consistent

def ftn_v2_explosion : Morphism NZero NTop := N1.snd (polarClosure NTop N1.Unit.tt)

def ftn_v2_explosion_staged := N1.atStage 7 ftn_v2_explosion

def ftn_v2_theorem :
    N1.Pair (N1.PropWitness.{_, 0} ftn_v2_stage6_core)
      (N1.Pair (Refutation (Morphism NTop NZero)) (Morphism NZero NTop)) :=
  ⟨N1.PropWitness.witness, polarClosure NTop N1.Unit.tt⟩

def ftn_v2_theorem_staged := N1.atStage 7 ftn_v2_theorem

def reflect6.{u} {P : Type u} (proof : N1.Staged 6 P) : N1.Staged 8 P :=
  N1.Staged.reflect (N1.NatLe.step 7 7 (N1.NatLe.refl 7)) proof

def irreducible_staged := reflect6 N_generators_irreducible_staged
def irreducible := N1.Staged.proof irreducible_staged

def closure_staged := N1.Staged.reflect (N1.NatLe.refl 8) ftn_v2_theorem_staged
def closure := N1.Staged.proof closure_staged

def elevator_staged.{u} := reflect6 Lift_commutes_dual_staged.{u}
def elevator.{u} := N1.Staged.proof elevator_staged.{u}

def pi01_staged.{u} := reflect6 unrefutable_u0_proves_pi01_staged.{u}
def pi01.{u} := N1.Staged.proof pi01_staged.{u}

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

def LiftMap.{u} : Type (u+1) :=
  (X : Polar.{u}) → N1.Pair (NPos X → NPos (Lift X)) (NNeg X → NNeg (Lift X))

def lift_witnesses.{u} : LiftMap.{u} :=
  fun X => ⟨fun p => ⟨NPos X, p⟩, fun r => ⟨NPos X, r⟩⟩

def lift_witnesses_staged.{u} := N1.atStage 8 lift_witnesses.{u}

def downward_refutation_collapse.{u} (X : Polar.{u}) (deny : Refutation (NNeg (Lift X))) :
    Refutation (NNeg X) :=
  fun r => deny (N1.snd (lift_witnesses X) r)

def downward_refutation_collapse_staged.{u} := N1.atStage 8 downward_refutation_collapse.{u}

def downward_pi01_collapse.{u} : (b : N1.Bool) → DN (N1.ULift.{0,u} (N1.Eq N1.Bool b .btrue)) →
    N1.Eq N1.Bool b .btrue
  | .btrue, _ => N1.Eq.refl
  | .bfalse, h => N1.empty_elim _ (h (fun | .up e => true_ne_false (N1.reverse e)))

def downward_pi01_collapse_staged.{u} := N1.atStage 8 downward_pi01_collapse.{u}

def bnot_sym_no_fix_staged := N1.atStage 8 bnot_sym_no_fix

def Covers.{u,v,w} {A : Type u} {B : Type v} (R : B → B → Type w) (f : A → A → B) :=
  (g : A → B) → N1.Sig A (fun a => (x : A) → R (f a x) (g x))

def diagonal.{u,v,w} {A : Type u} {B : Type v} (R : B → B → Type w) (f : A → A → B)
    (cover : Covers R f) (step : B → B) : N1.Sig B (fun b => R b (step b)) :=
  let hit := cover (fun x => step (f x x))
  let a := N1.fst hit
  ⟨f a a, N1.snd hit a⟩

def lawvere_fixed_point_pointwise.{u,v} (A : Type u) (B : Type v) (f : A → A → B)
    (cover : Covers (N1.Eq B) f) (step : B → B) : N1.Sig B (fun b => N1.Eq B (step b) b) :=
  let hit := diagonal (N1.Eq B) f cover step
  ⟨N1.fst hit, N1.reverse (N1.snd hit)⟩

def lawvere_fixed_point.{u,v} (A : Type u) (B : Type v) (f : A → A → B)
    (surj : (g : A → B) → N1.Sig A (fun a => N1.Eq (A → B) (f a) g)) :=
  lawvere_fixed_point_pointwise A B f (fun g =>
    let h := surj g
    ⟨N1.fst h, fun x => N1.mapEq (fun (k : A → B) => k x) (N1.snd h)⟩)

def russell_no_naive_comprehension.{u,v} (A : Type u) (mem : A → A → Type v)
    (cover : Covers Equivalent mem) : N1.Empty :=
  let hit := diagonal Equivalent mem cover Refutation
  let h := N1.snd hit
  let deny : Refutation (N1.fst hit) := fun p => N1.fst h p p
  deny (N1.snd h deny)

def no_point_surjection.{u,v} {A : Type u} {B : Type v} (f : A → A → B)
    (step : B → B) (free : (b : B) → Refutation (N1.Eq B b (step b))) :
    Refutation (Covers (N1.Eq B) f) :=
  fun cover =>
    let hit := diagonal (N1.Eq B) f cover step
    free (N1.fst hit) (N1.snd hit)

def asymmetry_cantor_escape.{u} (A : Type u) (f : A → A → N1.Bool) :=
  no_point_surjection f bnot_sym bnot_sym_no_fix

def polarity_escape.{u} (A : Type u) (f : A → A → θ) :
    Refutation (Covers (N1.Eq θ) f) :=
  fun cover => asymmetry_cantor_escape A (fun a x => positiveBit (f a x)) (fun g =>
    let hit := cover (fun x => bitSign (g x))
    ⟨N1.fst hit, fun x => N1.chain (N1.mapEq positiveBit (N1.snd hit x)) (bit_roundtrip (g x))⟩)

def asymmetry_cantor_escape_staged.{u} := N1.atStage 8 asymmetry_cantor_escape.{u}

def Truth.{u} : Polar.{u} := ofPolarity .positive
def ZeroObj.{u} : Polar.{u} := NDual Truth

def Closure.{u} : Type u :=
  N1.Pair (Refutation (Morphism.{u} Truth ZeroObj)) (Morphism.{u} ZeroObj Truth)

def all_universe_closure.{u} : Closure.{u} := polarClosure Truth (N1.ULift.up N1.Unit.tt)

def all_universe_closure_staged.{u} := N1.atStage 8 all_universe_closure.{u}

def zero_ne_truth.{u} (h : N1.Eq Polar.{u} ZeroObj Truth) : N1.Empty :=
  N1.fst all_universe_closure.{u}
    (N1.eq_ind Polar ZeroObj (fun X _ => Morphism X ZeroObj) (NId ZeroObj) Truth h)

def zero_ne_truth_staged.{u} := N1.atStage 8 zero_ne_truth.{u}

def Collapse.{u} : Type (u+1) :=
  N1.ULift.{u,u+1} ((check : Nat → N1.Bool) →
    DN (N1.ULift.{0,u} ((n : Nat) → N1.Eq N1.Bool (check n) .btrue)) →
    (n : Nat) → N1.Eq N1.Bool (check n) .btrue)

def pi01_collapse.{u} : Collapse.{u} :=
  N1.ULift.up (fun check h n => downward_pi01_collapse.{u} (check n)
    (fun deny => h (fun | .up all => deny (N1.ULift.up (all n)))))

def pi01_collapse_staged.{u} := N1.atStage 8 pi01_collapse.{u}

def strict_stage_irreflexive : (s : Nat) → LT s s → N1.Empty := StageGuard_irreflexive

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
          ((X : Polar.{nu_u}) → Refutation (NNeg (Lift X)) → Refutation (NNeg X))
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

def N1.both.{u,v} {A : Type u} {B : Type v} (a : A) (b : B) : N1.Pair A B := ⟨a, b⟩

def Stages.Judgment (A : Type) := Nat → N1.Sum A Nat → Type

def Stages.Safe {A : Type} (H : A → Type) (D : Stages.Judgment A) (s : Nat) :=
  (a : A) → Not0 (H a) → Not0 (D s (.inl a))

def Stages.Truth {A : Type} (H : A → Type) (D : Stages.Judgment A) : N1.Sum A Nat → Type
  | .inl a => H a
  | .inr s => Stages.Safe H D s

def Stages.Derives {A : Type} (H : A → Type) (t : Nat) : N1.Sum A Nat → Type
  | .inl a => H a
  | .inr s => LT s t

def Stages.Included {A : Type} (D V : Stages.Judgment A) := (t : Nat) → (c : N1.Sum A Nat) → D t c → V t c

def Stages.Same {A : Type} (D V : Stages.Judgment A) := N1.Pair (Stages.Included D V) (Stages.Included V D)

def Stages.Sound {A : Type} (H : A → Type) (D : Stages.Judgment A) := Stages.Included D (fun _ => Stages.Truth H D)

def Stages.Persistent {A : Type} (D : Stages.Judgment A) :=
  (s t : Nat) → N1.NatLe s t → (c : N1.Sum A Nat) → D s c → D t c

def Stages.NoSelf {A : Type} (D : Stages.Judgment A) := (s : Nat) → Not0 (D s (.inr s))

def Stages.Admissible {A : Type} (H : A → Type) (D : Stages.Judgment A) :=
  N1.Pair (Stages.Sound H D) (N1.Pair (Stages.Persistent D) (Stages.NoSelf D))

def Stages.Maximal {A : Type} (H : A → Type) (D : Stages.Judgment A) :=
  N1.Pair (Stages.Admissible H D) ((V : Stages.Judgment A) → Stages.Admissible H V → Stages.Included D V → Stages.Included V D)

def Stages.Complete {A : Type} (H : A → Type) (D : Stages.Judgment A) :=
  (c : N1.Sum A Nat) → Stages.Truth H D c → N1.Sig Nat (fun t => D t c)

def Stages.Stable {A : Type} (D : Stages.Judgment A) := (s t : Nat) → (a : A) → D s (.inl a) → D t (.inl a)

def Stages.Grows {A : Type} (D : Stages.Judgment A) :=
  (s : Nat) → N1.Sig (N1.Sum A Nat) (fun c => N1.Pair (D (Nat.succ s) c) (Not0 (D s c)))

def Stages.Requirements {A : Type} (H : A → Type) (D : Stages.Judgment A) :=
  N1.Pair (Stages.Admissible H D) (N1.Pair (Stages.Complete H D) (N1.Pair (Stages.Stable D) (Stages.Grows D)))

def Stages.safe {A : Type} {H : A → Type} {D : Stages.Judgment A} (h : Stages.Sound H D) (s : Nat) : Stages.Safe H D s := fun a f p => f (h s (.inl a) p)

def Stages.noEarly {A : Type} {D : Stages.Judgment A} (p : Stages.Persistent D) (n : Stages.NoSelf D) (s t : Nat) (d : D t (.inr s)) : LT s t :=
  match natCompare s t with
  | ⟨.negative, l⟩ => l
  | ⟨.neutral, e⟩ => N1.empty_elim _ (n s (N1.eq_ind Nat t (fun k _ => D k (.inr s)) d s (N1.reverse e)))
  | ⟨.positive, l⟩ => N1.empty_elim _ (n s (p (Nat.succ t) s (asLater l) _
      (p t (Nat.succ t) (.step t t (.refl t)) _ d)))

def Stages.upperBound {A : Type} {H : A → Type} {D : Stages.Judgment A} (h : Stages.Admissible H D) : Stages.Included D (Stages.Derives H) :=
  fun t c => match c with
  | .inl a => N1.fst h t (.inl a)
  | .inr s => Stages.noEarly (N1.fst (N1.snd h)) (N1.snd (N1.snd h)) s t

def Stages.clock {A : Type} {D : Stages.Judgment A} (p : Stages.Persistent D) (n : Stages.NoSelf D) (b : Stages.Stable D) (g : Stages.Grows D)
    (s t : Nat) : Equivalent (D t (.inr s)) (LT s t) :=
  let next := strong_ind (fun k => D (Nat.succ k) (.inr k)) fun k ih =>
    match g k with
    | ⟨.inl a, now, fresh⟩ => N1.empty_elim _ (fresh (b _ k a now))
    | ⟨.inr r, now, fresh⟩ =>
      match split_le r k (lt_succ_le r k (Stages.noEarly p n r _ now)) with
      | .inl e => N1.eq_ind Nat r (fun j _ => D (Nat.succ k) (.inr j)) now k e
      | .inr l => N1.empty_elim _ (fresh (p _ k (asLater l) _ (ih r l)))
  ⟨Stages.noEarly p n s t, fun l => p _ t (asLater l) _ (next s)⟩

def Stages.characterize {A : Type} {H : A → Type} {D : Stages.Judgment A} (h : Stages.Requirements H D) : Stages.Same D (Stages.Derives H) :=
  let a := N1.snd (N1.fst h)
  let b := N1.snd (N1.snd h)
  ⟨Stages.upperBound (N1.fst h), fun t c => match c with
    | .inl x => fun e =>
      let w := N1.fst (N1.snd h) (.inl x) e
      N1.fst b (N1.fst w) t x (N1.snd w)
    | .inr s => N1.snd (Stages.clock (N1.fst a) (N1.snd a) (N1.fst b) (N1.snd b) s t)⟩

def Stages.meets {A : Type} {H : A → Type} {D : Stages.Judgment A} (h : Stages.Same D (Stages.Derives H)) : Stages.Requirements H D :=
  let read := N1.fst h
  let write := N1.snd h
  let sound : Stages.Sound H D := fun t c => match c with
    | .inl a => read t (.inl a)
    | .inr s => fun _ a f d => f (read s (.inl a) d)
  let persist : Stages.Persistent D := fun s t l c d => write t c (match c with
    | .inl a => read s (.inl a) d
    | .inr r => N1.NatLe.rec (motive := fun j _ => LT r j) (read s (.inr r) d)
        (fun _ _ gap => ⟨Nat.succ (N1.fst gap), N1.mapEq Nat.succ (N1.snd gap)⟩) l)
  let deny : Stages.NoSelf D := fun s d => StageGuard_irreflexive s (read s (.inr s) d)
  let next := fun s => write (Nat.succ s) (.inr s) ⟨0, N1.Eq.refl⟩
  let complete : Stages.Complete H D := fun c => match c with
    | .inl a => fun e => ⟨0, write 0 (.inl a) e⟩
    | .inr s => fun _ => ⟨Nat.succ s, next s⟩
  ⟨⟨sound, persist, deny⟩, complete, (fun s t a d => write t (.inl a) (read s (.inl a) d)),
    fun s => ⟨.inr s, next s, deny s⟩⟩

def Stages.realized {A : Type} (H : A → Type) : Stages.Requirements H (Stages.Derives H) :=
  Stages.meets ⟨fun _ _ d => d, fun _ _ d => d⟩

def Stages.maximalIff {A : Type} {H : A → Type} {D : Stages.Judgment A} : Equivalent (Stages.Maximal H D) (Stages.Requirements H D) :=
  ⟨fun m =>
    let lo := Stages.upperBound (N1.fst m)
    Stages.meets ⟨lo, N1.snd m (Stages.Derives H) (N1.fst (Stages.realized H)) lo⟩,
   fun h => ⟨N1.fst h, fun _ a _ t c d => N1.snd (Stages.characterize h) t c (Stages.upperBound a t c d)⟩⟩

def Stages.agreement {A : Type} {H : A → Type} {D V : Stages.Judgment A} (d : Stages.Maximal H D) (v : Stages.Maximal H V) : Stages.Same D V :=
  let x := Stages.characterize (N1.fst Stages.maximalIff d)
  let y := Stages.characterize (N1.fst Stages.maximalIff v)
  ⟨fun t c p => N1.snd y t c (N1.fst x t c p), fun t c p => N1.snd x t c (N1.fst y t c p)⟩

def Stages.Previous {A : Type} (D : Stages.Judgment A) (a : A) : Nat → Type
  | .zero => N1.Empty
  | .succ k => D k (.inl a)

def Stages.Step {A : Type} (H : A → Type) (D : Stages.Judgment A) (t : Nat) : N1.Sum A Nat → Type
  | .inl a => N1.Sum (H a) (Stages.Previous D a t)
  | .inr s => N1.Pair (LT s t) (Stages.Safe H D s)

def Stages.reference {A : Type} (H : A → Type) : Stages.Same (Stages.Derives H) (Stages.Step H (Stages.Derives H)) :=
  ⟨fun _ c => match c with
    | .inl _ => fun e => .inl e
    | .inr s => fun l => ⟨l, Stages.safe (N1.fst (N1.fst (Stages.realized H))) s⟩,
   fun t c => match c with
    | .inl a => fun q => match q with
      | .inl e => e
      | .inr old => N1.nat_ind (fun k => Stages.Previous (Stages.Derives H) a k → H a) t
          (N1.empty_elim _) (fun _ _ x => x) old
    | .inr _ => fun q => N1.fst q⟩

def Stages.verifier {A : Type} {H : A → Type} {D V : Stages.Judgment A} (rule : Stages.Same D (Stages.Step H D)) (publicProof : Stages.Same V D) : Stages.Same V (Stages.Derives H) :=
  let atom := fun a => N1.nat_ind (fun k => D k (.inl a) → H a)
  let read := fun a t => atom a t
    (fun d => N1.sum_ind (fun _ => H a) (N1.fst rule 0 (.inl a) d) (fun e => e) (N1.empty_elim _))
    (fun k ih d => N1.sum_ind (fun _ => H a) (N1.fst rule (Nat.succ k) (.inl a) d) (fun e => e) ih)
  ⟨fun t c d =>
    match c with
    | .inl a => read a t (N1.fst publicProof t (.inl a) d)
    | .inr s => N1.fst (N1.fst rule t (.inr s) (N1.fst publicProof t (.inr s) d)),
   fun t c d => N1.snd publicProof t c (N1.snd rule t c (match c with
    | .inl _ => .inl d
    | .inr s => ⟨d, fun a f p => f (read a s p)⟩))⟩

def stage_laws :=
  N1.both (@Stages.realized) (N1.both (@Stages.clock) (N1.both (@Stages.maximalIff)
    (N1.both (@Stages.agreement) (N1.both (@Stages.reference) (@Stages.verifier)))))

def position_laws.{u} :=
  N1.both (polarity_basis.{u}) (N1.both epsilon_twice (N1.both epsilon_fixed
    (N1.both position_period (N1.both point_morphism.{u} (@signLE_reverse)))))

def phase_laws :=
  N1.both (N1.PropLift.mk.{0} HQ.phase_faithful) (N1.both (N1.PropLift.mk.{0} HQ.phase_conjugate)
    (N1.both (N1.PropLift.mk.{0} HQ.phase_square) (N1.both (N1.PropLift.mk.{0} HQ.phase_cubic)
      (N1.PropLift.mk.{0} HQ.phase_unit))))

def polarized_maps.{u} :=
  N1.both NDual_involution.{u} (N1.both (@NComp_unit_left.{u}) (N1.both (@NComp_unit_right.{u})
    (N1.both (@NComp_assoc.{u}) (N1.both (@NPair_beta.{u}) (N1.both (@NPair_unique.{u})
      (N1.both (@NCopair_beta.{u}) (@NCopair_unique.{u})))))))

def generator_laws.{u} :=
  N1.both irreducible (N1.both (@NTop_unique) (N1.both (@NZero_unique)
    (N1.both (@IsEmptyObj.dual.{u}) (N1.both (@IsEmptyObj.tensor.{u})
      (N1.both (@IsPosOnly.tensor.{u}) (@IsSubSing.dual.{u}))))))

def counting_laws.{u} :=
  N1.both nno_universal.{u} (N1.both natCompare (N1.both natSign_reverse
    (N1.both finite_no_embedding (N1.both finite_no_hotel hilbert_hotel_iso))))

def diagonal_laws.{u,v} :=
  N1.both lawvere_fixed_point_pointwise.{u,v} (N1.both lawvere_fixed_point.{u,v}
    (N1.both russell_no_naive_comprehension.{u,v} (N1.both (@no_point_surjection.{u,v}) polarity_escape.{u})))

def FTN.{u} :=
  N1.both ftn_v2_4pillar_theorem.{u}
    (N1.both (N1.both ftn1_root (N1.both ref_stage6 closure))
      (N1.both (N1.both position_laws.{u} phase_laws)
        (N1.both (N1.both generator_laws.{u} polarized_maps.{u})
          (N1.both counting_laws.{u} (N1.both diagonal_laws.{u,u} (N1.both stage_laws (@binding_exact.{u})))))))

def foundation.{u} := ftn_v2_4pillar_theorem.{u}

def FTN_staged.{u} := N1.atStage 8 FTN.{u}

def FTN_binding.{u} (t : Nat) : Equivalent (Binding t FTN_staged.{u}) (StageLT 8 t) :=
  binding_exact t FTN_staged.{u}

/-! ## Axiom Audit (`#print axioms` -- Literal Zero Axioms) -/
#print axioms hilbert_hotel_iso
#print axioms disprove_cardinal_cancellation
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
#print axioms foundation
#print axioms FTN
#print axioms FTN_binding

end N
