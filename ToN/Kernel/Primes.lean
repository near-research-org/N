prelude
import Init.Meta

/-!
# Theory of N (`ToN`) — Kernel Pillar 1: Primes (`ToN/Kernel/Primes.lean`)

**Matter / Atoms** of Theory of N:
  1. Constructive logic & equality (`PTrue`, `PFalse`, `PAnd`, `POr`, `PExists`, `PEq`, `PList`)
  2. Exact constructive number tower (`N` → `Z` → `Q` → `PosQ` → `CQ`), ZERO `Quot.sound`
  3. Exact 4D Hurwitz Quaternions (`HQ`): associative `hMul`, anti-involution `(a * b)† = b† * a†`,
     Euler's 4-Square Identity (`‖a * b‖² = ‖a‖² * ‖b‖²`), cyclic trace `Re(a * b) = Re(b * a)`,
     Wilson Action (`S_YM(W) = 1 - Re(W) = ½ ‖W - 1‖² ≥ 0`)
  4. Canonical 24-cell Half-Integer Hurwitz Spin `h = ½(1 + i + j + k)` (`‖h‖² = 1`, cycling `i → j → k → i`)
  5. Canonical Hurwitz Primes at `p = 3` (`α₁..₄`, norm 3) and `p = 5` (`β₁..₆`, norm 5),
     non-commutativity (`α₁ * β₁ ≠ β₁ * α₁`), and Hurwitz Prime Waves (`R_π`, lossless & functorial!)

ZERO Mathlib. ZERO Lean `Prelude`. ZERO custom elaborator. ZERO axioms (`#print axioms = []`).
-/

namespace ToN

-- ============================================================================
-- 1. Pure Constructive Logic & Lists (0 axioms)
-- ============================================================================

inductive PTrue : Prop where
  | intro : PTrue

inductive PFalse : Prop where

def PNot (P : Prop) : Prop := P → PFalse

inductive PAnd (P Q : Prop) : Prop where
  | intro (left : P) (right : Q) : PAnd P Q

inductive POr (P Q : Prop) : Prop where
  | inl (h : P) : POr P Q
  | inr (h : Q) : POr P Q

inductive PExists {α : Type u} (P : α → Prop) : Prop where
  | intro (w : α) (h : P w) : PExists P

inductive PEq {α : Sort u} (a : α) : α → Prop where
  | refl : PEq a a

theorem PEq.symm {α : Sort u} {a b : α} (h : PEq a b) : PEq b a :=
  match h with | .refl => .refl

theorem PEq.trans {α : Sort u} {a b c : α} (h1 : PEq a b) (h2 : PEq b c) : PEq a c :=
  match h2 with | .refl => h1

theorem PEq.congr {α : Sort u} {β : Sort v} (f : α → β) {a b : α} (h : PEq a b) : PEq (f a) (f b) :=
  match h with | .refl => .refl

theorem PEq.subst {α : Sort u} {P : α → Prop} {a b : α} (h : PEq a b) (ha : P a) : P b :=
  match h with | .refl => ha

theorem PFalse.elim {C : Prop} (h : PFalse) : C :=
  nomatch h

inductive PList (α : Type u) : Type u where
  | nil : PList α
  | cons : α → PList α → PList α

-- ============================================================================
-- 2. Constructive Naturals `N` & Order / Arithmetic (0 axioms)
-- ============================================================================

inductive N : Type where
  | zero : N
  | succ : N → N

def n0 : N := .zero
def n1 : N := .succ .zero
def n2 : N := .succ n1
def n3 : N := .succ n2
def n4 : N := .succ n3
def n5 : N := .succ n4
def n6 : N := .succ n5
def n7 : N := .succ n6
def n8 : N := .succ n7
def n10 : N := .succ (.succ n8)

def nAdd : N → N → N
  | a, .zero => a
  | a, .succ b => .succ (nAdd a b)

def nMul : N → N → N
  | _, .zero => .zero
  | a, .succ b => nAdd (nMul a b) a

def nPow : N → N → N
  | _, .zero => n1
  | a, .succ b => nMul (nPow a b) a

def n12 : N := nMul n3 n4
def n15 : N := nMul n3 n5
def n30 : N := nMul n2 n15
def n45 : N := nMul n3 n15

theorem nAdd_zero (a : N) : PEq (nAdd a .zero) a := .refl

theorem nZero_add : (a : N) → PEq (nAdd .zero a) a
  | .zero => .refl
  | .succ k => PEq.congr N.succ (nZero_add k)

theorem nSucc_add (a : N) : (b : N) → PEq (nAdd (.succ a) b) (.succ (nAdd a b))
  | .zero => .refl
  | .succ k => PEq.congr N.succ (nSucc_add a k)

theorem nAdd_comm (a : N) : (b : N) → PEq (nAdd a b) (nAdd b a)
  | .zero => (nZero_add a).symm
  | .succ k => (PEq.congr N.succ (nAdd_comm a k)).trans (nSucc_add k a).symm

theorem nAdd_assoc (a b : N) : (c : N) → PEq (nAdd (nAdd a b) c) (nAdd a (nAdd b c))
  | .zero => .refl
  | .succ k => PEq.congr N.succ (nAdd_assoc a b k)

theorem nAdd4 (a b c d : N) : PEq (nAdd (nAdd a b) (nAdd c d)) (nAdd (nAdd a c) (nAdd b d)) :=
  (nAdd_assoc a b (nAdd c d)).trans
  ((PEq.congr (nAdd a)
    ((nAdd_assoc b c d).symm.trans
    ((PEq.congr (fun t => nAdd t d) (nAdd_comm b c)).trans
     (nAdd_assoc c b d)))).trans
   (nAdd_assoc a c (nAdd b d)).symm)

theorem nZero_mul : (a : N) → PEq (nMul .zero a) .zero
  | .zero => .refl
  | .succ k => (nAdd_zero (nMul .zero k)).trans (nZero_mul k)

theorem nOne_mul : (a : N) → PEq (nMul n1 a) a
  | .zero => .refl
  | .succ k => PEq.congr N.succ (nOne_mul k)

theorem nMul_one (a : N) : PEq (nMul a n1) a := nZero_add a

theorem nMul_add (a b : N) : (c : N) → PEq (nMul a (nAdd b c)) (nAdd (nMul a b) (nMul a c))
  | .zero => .refl
  | .succ k =>
    (PEq.congr (fun t => nAdd t a) (nMul_add a b k)).trans (nAdd_assoc (nMul a b) (nMul a k) a)

theorem nSucc_mul (a : N) : (b : N) → PEq (nMul (.succ a) b) (nAdd (nMul a b) b)
  | .zero => .refl
  | .succ k =>
    have h1 := PEq.congr (fun t => nAdd t (.succ a)) (nSucc_mul a k)
    have h2 : PEq (nAdd (nAdd (nMul a k) k) a) (nAdd (nAdd (nMul a k) a) k) :=
      (nAdd_assoc (nMul a k) k a).trans
      ((PEq.congr (nAdd (nMul a k)) (nAdd_comm k a)).trans
      (nAdd_assoc (nMul a k) a k).symm)
    h1.trans (PEq.congr N.succ h2)

theorem nMul_comm (a : N) : (b : N) → PEq (nMul a b) (nMul b a)
  | .zero => (nZero_mul a).symm
  | .succ k => (PEq.congr (fun t => nAdd t a) (nMul_comm a k)).trans (nSucc_mul k a).symm

theorem nAdd_mul (a b c : N) : PEq (nMul (nAdd a b) c) (nAdd (nMul a c) (nMul b c)) :=
  (nMul_comm (nAdd a b) c).trans
  ((nMul_add c a b).trans
  ((PEq.congr (fun t => nAdd t (nMul c b)) (nMul_comm c a)).trans
   (PEq.congr (nAdd (nMul a c)) (nMul_comm c b))))

theorem nMul_assoc (a b : N) : (c : N) → PEq (nMul (nMul a b) c) (nMul a (nMul b c))
  | .zero => .refl
  | .succ k =>
    (PEq.congr (fun t => nAdd t (nMul a b)) (nMul_assoc a b k)).trans
    (nMul_add a (nMul b k) b).symm

theorem nMul4 (a b c d : N) : PEq (nMul (nMul a b) (nMul c d)) (nMul (nMul a c) (nMul b d)) :=
  (nMul_assoc a b (nMul c d)).trans
  ((PEq.congr (nMul a)
    ((nMul_assoc b c d).symm.trans
    ((PEq.congr (fun t => nMul t d) (nMul_comm b c)).trans
     (nMul_assoc c b d)))).trans
   (nMul_assoc a c (nMul b d)).symm)

theorem nSucc_inj {a b : N} (h : PEq (N.succ a) (N.succ b)) : PEq a b :=
  let pred : N → N | .zero => .zero | .succ x => x
  PEq.congr pred h

theorem nAdd_cancel_right {a b : N} : (c : N) → PEq (nAdd a c) (nAdd b c) → PEq a b
  | .zero, h => h
  | .succ k, h => nAdd_cancel_right k (nSucc_inj h)

theorem nAdd_cancel_left {a b : N} (c : N) (h : PEq (nAdd c a) (nAdd c b)) : PEq a b :=
  nAdd_cancel_right c ((nAdd_comm a c).trans (h.trans (nAdd_comm c b)))

theorem nZero_ne_succ (a : N) (h : PEq N.zero (N.succ a)) : PFalse :=
  let isZ : N → Prop | .zero => PTrue | .succ _ => PFalse
  PEq.subst (P := isZ) h PTrue.intro

def nLe (a b : N) : Prop := PExists (fun k => PEq (nAdd a k) b)
def nLt (a b : N) : Prop := nLe (.succ a) b
def nDivides (d m : N) : Prop := PExists (fun q => PEq (nMul d q) m)

theorem nLe_rw {a a' b b' : N} (ha : PEq a a') (hb : PEq b b') (h : nLe a b) : nLe a' b' :=
  match ha, hb with | .refl, .refl => h

theorem nLt_rw {a a' b b' : N} (ha : PEq a a') (hb : PEq b b') (h : nLt a b) : nLt a' b' :=
  match ha, hb with | .refl, .refl => h

theorem nLe_refl (a : N) : nLe a a := PExists.intro .zero .refl
theorem nLe_of_eq {a b : N} (h : PEq a b) : nLe a b := nLe_rw .refl h (nLe_refl a)

theorem nLe_trans {a b c : N} (h1 : nLe a b) (h2 : nLe b c) : nLe a c :=
  match h1, h2 with
  | .intro k1 e1, .intro k2 e2 =>
    PExists.intro (nAdd k1 k2)
      ((nAdd_assoc a k1 k2).symm.trans ((PEq.congr (fun t => nAdd t k2) e1).trans e2))

theorem nLe_antisymm {a b : N} (h1 : nLe a b) (h2 : nLe b a) : PEq a b :=
  match h1, h2 with
  | .intro k1 e1, .intro k2 e2 =>
    have e3 : PEq (nAdd a (nAdd k1 k2)) (nAdd a .zero) :=
      (nAdd_assoc a k1 k2).symm.trans ((PEq.congr (fun t => nAdd t k2) e1).trans e2)
    have e4 : PEq (nAdd k1 k2) .zero := nAdd_cancel_left a e3
    have k1z : PEq k1 .zero :=
      match k1, e4 with
      | .zero, _ => .refl
      | .succ m, e => PFalse.elim (nZero_ne_succ (nAdd m k2) (e.symm.trans (nSucc_add m k2)))
    ((PEq.congr (nAdd a) k1z).symm).trans e1

theorem nLe_add_right {a b : N} (c : N) (h : nLe a b) : nLe (nAdd a c) (nAdd b c) :=
  match h with
  | .intro k e =>
    PExists.intro k
      ((nAdd_assoc a c k).trans
      ((PEq.congr (nAdd a) (nAdd_comm c k)).trans
      ((nAdd_assoc a k c).symm.trans (PEq.congr (fun t => nAdd t c) e))))

theorem nLe_add_left {a b : N} (c : N) (h : nLe a b) : nLe (nAdd c a) (nAdd c b) :=
  nLe_rw (nAdd_comm a c) (nAdd_comm b c) (nLe_add_right c h)

theorem nLe_add_cancel_right {a b : N} (c : N) (h : nLe (nAdd a c) (nAdd b c)) : nLe a b :=
  match h with
  | .intro k e =>
    have e2 : PEq (nAdd (nAdd a k) c) (nAdd b c) :=
      (nAdd_assoc a k c).trans
      ((PEq.congr (nAdd a) (nAdd_comm k c)).trans ((nAdd_assoc a c k).symm.trans e))
    PExists.intro k (nAdd_cancel_right c e2)

theorem nLe_mul_right {a b : N} (c : N) (h : nLe a b) : nLe (nMul a c) (nMul b c) :=
  match h with
  | .intro k e =>
    PExists.intro (nMul k c) ((nAdd_mul a k c).symm.trans (PEq.congr (fun t => nMul t c) e))

theorem nLe_mul_left {a b : N} (c : N) (h : nLe a b) : nLe (nMul c a) (nMul c b) :=
  nLe_rw (nMul_comm a c) (nMul_comm b c) (nLe_mul_right c h)

theorem nLt_irrefl {a : N} (h : nLt a a) : PFalse :=
  match h with
  | .intro k e =>
    have e2 : PEq (nAdd a (.succ k)) (nAdd a .zero) := (nSucc_add a k).symm.trans e
    nZero_ne_succ k (nAdd_cancel_left a e2).symm

theorem nTri (a b : N) : POr (nLt a b) (POr (PEq a b) (nLt b a)) :=
  match a, b with
  | .zero, .zero => POr.inr (POr.inl .refl)
  | .zero, .succ y => POr.inl (PExists.intro y ((nSucc_add .zero y).trans (PEq.congr N.succ (nZero_add y))))
  | .succ x, .zero => POr.inr (POr.inr (PExists.intro x ((nSucc_add .zero x).trans (PEq.congr N.succ (nZero_add x)))))
  | .succ x, .succ y =>
    match nTri x y with
    | .inl (.intro k e) => POr.inl (PExists.intro k ((nSucc_add (.succ x) k).trans (PEq.congr N.succ e)))
    | .inr (.inl e) => POr.inr (POr.inl (PEq.congr N.succ e))
    | .inr (.inr (.intro k e)) => POr.inr (POr.inr (PExists.intro k ((nSucc_add (.succ y) k).trans (PEq.congr N.succ e))))

theorem nMul_pos_cancel_le {a b : N} (c : N) (h : nLe (nMul a (.succ c)) (nMul b (.succ c))) : nLe a b :=
  match nTri a b with
  | .inl (.intro k e) => PExists.intro (.succ k) ((nSucc_add a k).symm.trans e)
  | .inr (.inl e) => nLe_of_eq e
  | .inr (.inr (.intro k e)) =>
    have eMul : PEq (nAdd (nMul (.succ b) (.succ c)) (nMul k (.succ c))) (nMul a (.succ c)) :=
      (nAdd_mul (.succ b) k (.succ c)).symm.trans (PEq.congr (fun t => nMul t (.succ c)) e)
    have hMid : PEq (nAdd (nAdd (nMul b (.succ c)) (.succ c)) (nMul k (.succ c))) (nMul a (.succ c)) :=
      (PEq.congr (fun t => nAdd t (nMul k (.succ c))) (nSucc_mul b (.succ c)).symm).trans eMul
    have hShift : PEq (nAdd (.succ (nMul b (.succ c))) (nAdd c (nMul k (.succ c))))
                      (nAdd (nAdd (nMul b (.succ c)) (.succ c)) (nMul k (.succ c))) :=
      (nSucc_add (nMul b (.succ c)) (nAdd c (nMul k (.succ c)))).trans
      ((PEq.congr N.succ (nAdd_assoc (nMul b (.succ c)) c (nMul k (.succ c))).symm).trans
       (nSucc_add (nAdd (nMul b (.succ c)) c) (nMul k (.succ c))).symm)
    have hStep : nLt (nMul b (.succ c)) (nMul a (.succ c)) :=
      PExists.intro (nAdd c (nMul k (.succ c))) (hShift.trans hMid)
    PFalse.elim (nLt_irrefl (nLe_trans hStep h))

def nLeDec : N → N → Bool
  | .zero, _ => true
  | .succ _, .zero => false
  | .succ a, .succ b => nLeDec a b

theorem nLeDec_true : (a b : N) → PEq (nLeDec a b) true → nLe a b
  | .zero, b, _ => PExists.intro b (nZero_add b)
  | .succ _, .zero, h =>
    let isT : Bool → Prop | true => PTrue | false => PFalse
    PFalse.elim (PEq.subst (P := isT) h.symm PTrue.intro)
  | .succ a, .succ b, h =>
    match nLeDec_true a b h with
    | .intro k e => PExists.intro k ((nSucc_add a k).trans (PEq.congr N.succ e))

theorem nLeDec_false : (a b : N) → PEq (nLeDec a b) false → nLt b a
  | .zero, _, h =>
    let isF : Bool → Prop | false => PTrue | true => PFalse
    PFalse.elim (PEq.subst (P := isF) h.symm PTrue.intro)
  | .succ a, .zero, _ =>
    PExists.intro a ((nSucc_add .zero a).trans (PEq.congr N.succ (nZero_add a)))
  | .succ a, .succ b, h =>
    match nLeDec_false a b h with
    | .intro k e => PExists.intro k ((nSucc_add (.succ b) k).trans (PEq.congr N.succ e))

-- ============================================================================
-- 3. Constructive Signed Integers `Z` (Difference Pairs `(p, n)`)
-- ============================================================================

structure Z : Type where
  p : N
  n : N

def zOfN (k : N) : Z := ⟨k, .zero⟩
def zZero : Z := ⟨.zero, .zero⟩
def zOne : Z := ⟨n1, .zero⟩
def zNeg (x : Z) : Z := ⟨x.n, x.p⟩
def zAdd (x y : Z) : Z := ⟨nAdd x.p y.p, nAdd x.n y.n⟩
def zSub (x y : Z) : Z := zAdd x (zNeg y)
def zMul (x y : Z) : Z :=
  ⟨nAdd (nMul x.p y.p) (nMul x.n y.n), nAdd (nMul x.p y.n) (nMul x.n y.p)⟩
def zMul_n (k : N) (x : Z) : Z := ⟨nMul x.p k, nMul x.n k⟩

def zEq (x y : Z) : Prop := PEq (nAdd x.p y.n) (nAdd y.p x.n)
def zLe (x y : Z) : Prop := nLe (nAdd x.p y.n) (nAdd y.p x.n)
def zLt (x y : Z) : Prop := nLt (nAdd x.p y.n) (nAdd y.p x.n)

theorem zLe_rw {a a' b b' : Z} (ha : PEq a a') (hb : PEq b b') (h : zLe a b) : zLe a' b' :=
  match ha, hb with | .refl, .refl => h

theorem zEq_rw {a a' b b' : Z} (ha : PEq a a') (hb : PEq b b') (h : zEq a b) : zEq a' b' :=
  match ha, hb with | .refl, .refl => h

theorem zEq_refl (x : Z) : zEq x x := .refl
theorem zEq_symm {x y : Z} (h : zEq x y) : zEq y x := h.symm
theorem zLe_refl (x : Z) : zLe x x := nLe_refl (nAdd x.p x.n)
theorem zLe_of_eq {a b : Z} (h : zEq a b) : zLe a b := nLe_of_eq h
theorem zLe_antisymm {a b : Z} (h1 : zLe a b) (h2 : zLe b a) : zEq a b := nLe_antisymm h1 h2

theorem zLe_trans {x y z : Z} (h1 : zLe x y) (h2 : zLe y z) : zLe x z :=
  have lhs : PEq (nAdd (nAdd x.p z.n) (nAdd y.p y.n)) (nAdd (nAdd x.p y.n) (nAdd y.p z.n)) :=
    (nAdd_assoc x.p z.n (nAdd y.p y.n)).trans
    ((PEq.congr (nAdd x.p)
      ((nAdd_assoc z.n y.p y.n).symm.trans
      ((PEq.congr (fun t => nAdd t y.n) (nAdd_comm z.n y.p)).trans
      ((nAdd_assoc y.p z.n y.n).trans
      ((PEq.congr (nAdd y.p) (nAdd_comm z.n y.n)).trans
      ((nAdd_assoc y.p y.n z.n).symm.trans
      ((PEq.congr (fun t => nAdd t z.n) (nAdd_comm y.p y.n)).trans
       (nAdd_assoc y.n y.p z.n)))))))).trans
     (nAdd_assoc x.p y.n (nAdd y.p z.n)).symm)
  have rhs : PEq (nAdd (nAdd y.p x.n) (nAdd z.p y.n)) (nAdd (nAdd z.p x.n) (nAdd y.p y.n)) :=
    (nAdd_assoc y.p x.n (nAdd z.p y.n)).trans
    ((PEq.congr (nAdd y.p)
      ((nAdd_assoc x.n z.p y.n).symm.trans
       (PEq.congr (fun t => nAdd t y.n) (nAdd_comm x.n z.p)))).trans
    ((nAdd_assoc y.p (nAdd z.p x.n) y.n).symm.trans
    ((PEq.congr (fun t => nAdd t y.n) (nAdd_comm y.p (nAdd z.p x.n))).trans
     (nAdd_assoc (nAdd z.p x.n) y.p y.n))))
  have mid := nLe_trans (nLe_add_right (nAdd y.p z.n) h1) (nLe_add_left (nAdd y.p x.n) h2)
  nLe_add_cancel_right (nAdd y.p y.n) (nLe_rw lhs.symm rhs mid)

theorem zLe_add_le {a b c d : Z} (h1 : zLe a b) (h2 : zLe c d) : zLe (zAdd a c) (zAdd b d) :=
  have h := nLe_trans (nLe_add_right (nAdd c.p d.n) h1) (nLe_add_left (nAdd b.p a.n) h2)
  nLe_rw (nAdd4 a.p b.n c.p d.n) (nAdd4 b.p a.n d.p c.n) h

theorem zLe_add_cancel_left {a b c : Z} (h : zLe (zAdd c a) (zAdd c b)) : zLe a b :=
  have h1 := nLe_rw
    ((nAdd4 c.p a.p c.n b.n).trans (nAdd_comm (nAdd c.p c.n) (nAdd a.p b.n)))
    ((nAdd4 c.p b.p c.n a.n).trans (nAdd_comm (nAdd c.p c.n) (nAdd b.p a.n)))
    h
  nLe_add_cancel_right (nAdd c.p c.n) h1

theorem zLe_mul_n {x y : Z} (k : N) (h : zLe x y) : zLe (zMul_n k x) (zMul_n k y) :=
  nLe_rw (nAdd_mul x.p y.n k) (nAdd_mul y.p x.n k) (nLe_mul_right k h)

theorem zLe_mul_pos_cancel {x y : Z} (k : N) (h : zLe (zMul_n (.succ k) x) (zMul_n (.succ k) y)) : zLe x y :=
  nMul_pos_cancel_le k (nLe_rw (nAdd_mul x.p y.n (.succ k)).symm (nAdd_mul y.p x.n (.succ k)).symm h)

theorem zMul_n_assoc (k m : N) (x : Z) : PEq (zMul_n m (zMul_n k x)) (zMul_n (nMul k m) x) :=
  match x with
  | ⟨p, n⟩ =>
    (PEq.congr (fun t => Z.mk t (nMul (nMul n k) m)) (nMul_assoc p k m)).trans
    (PEq.congr (fun t => Z.mk (nMul p (nMul k m)) t) (nMul_assoc n k m))

theorem zMul_n_comm (k m : N) (x : Z) : PEq (zMul_n m (zMul_n k x)) (zMul_n k (zMul_n m x)) :=
  (zMul_n_assoc k m x).trans
  ((PEq.congr (fun t => zMul_n t x) (nMul_comm k m)).trans (zMul_n_assoc m k x).symm)

theorem zMul_n_add (k : N) (x y : Z) : PEq (zMul_n k (zAdd x y)) (zAdd (zMul_n k x) (zMul_n k y)) :=
  match x, y with
  | ⟨xp, xn⟩, ⟨yp, yn⟩ =>
    (PEq.congr (fun t => Z.mk t (nMul (nAdd xn yn) k)) (nAdd_mul xp yp k)).trans
    (PEq.congr (fun t => Z.mk (nAdd (nMul xp k) (nMul yp k)) t) (nAdd_mul xn yn k))

theorem zMul_comm (x y : Z) : zEq (zMul x y) (zMul y x) :=
  have h1 : PEq (nAdd (nMul x.p y.p) (nMul x.n y.n)) (nAdd (nMul y.p x.p) (nMul y.n x.n)) :=
    (PEq.congr (fun t => nAdd t (nMul x.n y.n)) (nMul_comm x.p y.p)).trans
    (PEq.congr (nAdd (nMul y.p x.p)) (nMul_comm x.n y.n))
  have h2 : PEq (nAdd (nMul y.p x.n) (nMul y.n x.p)) (nAdd (nMul x.p y.n) (nMul x.n y.p)) :=
    (nAdd_comm (nMul y.p x.n) (nMul y.n x.p)).trans
    ((PEq.congr (fun t => nAdd t (nMul y.p x.n)) (nMul_comm y.n x.p)).trans
     (PEq.congr (nAdd (nMul x.p y.n)) (nMul_comm y.p x.n)))
  (PEq.congr (fun t => nAdd t (nAdd (nMul y.p x.n) (nMul y.n x.p))) h1).trans
  (PEq.congr (nAdd (nAdd (nMul y.p x.p) (nMul y.n x.n))) h2)

theorem zLe_mul_nonneg {a b c : Z} (hab : zLe a b) (hc : zLe zZero c) : zLe (zMul a c) (zMul b c) :=
  match hc with
  | .intro d ed =>
    have ecp : PEq (nAdd c.n d) c.p := (PEq.congr (fun t => nAdd t d) (nZero_add c.n)).symm.trans ed
    match hab with
    | .intro k ek =>
      let X := nAdd a.p b.n
      let Y := nAdd b.p a.n
      have hL : PEq (nAdd (nAdd (nMul a.p c.p) (nMul a.n c.n)) (nAdd (nMul b.p c.n) (nMul b.n c.p)))
                    (nAdd (nMul X c.p) (nMul Y c.n)) :=
        (PEq.congr (nAdd (nAdd (nMul a.p c.p) (nMul a.n c.n))) (nAdd_comm (nMul b.p c.n) (nMul b.n c.p))).trans
        ((nAdd4 (nMul a.p c.p) (nMul a.n c.n) (nMul b.n c.p) (nMul b.p c.n)).trans
        ((PEq.congr (fun t => nAdd t (nAdd (nMul a.n c.n) (nMul b.p c.n))) (nAdd_mul a.p b.n c.p).symm).trans
        (PEq.congr (nAdd (nMul X c.p)) ((nAdd_comm (nMul a.n c.n) (nMul b.p c.n)).trans (nAdd_mul b.p a.n c.n).symm))))
      have hR : PEq (nAdd (nAdd (nMul b.p c.p) (nMul b.n c.n)) (nAdd (nMul a.p c.n) (nMul a.n c.p)))
                    (nAdd (nMul Y c.p) (nMul X c.n)) :=
        (PEq.congr (nAdd (nAdd (nMul b.p c.p) (nMul b.n c.n))) (nAdd_comm (nMul a.p c.n) (nMul a.n c.p))).trans
        ((nAdd4 (nMul b.p c.p) (nMul b.n c.n) (nMul a.n c.p) (nMul a.p c.n)).trans
        ((PEq.congr (fun t => nAdd t (nAdd (nMul b.n c.n) (nMul a.p c.n))) (nAdd_mul b.p a.n c.p).symm).trans
        (PEq.congr (nAdd (nMul Y c.p)) ((nAdd_comm (nMul b.n c.n) (nMul a.p c.n)).trans (nAdd_mul a.p b.n c.n).symm))))
      have hL2 : PEq (nAdd (nMul X c.p) (nMul Y c.n)) (nAdd (nAdd (nMul X c.n) (nMul Y c.n)) (nMul X d)) :=
        (PEq.congr (fun t => nAdd (nMul X t) (nMul Y c.n)) ecp.symm).trans
        ((PEq.congr (fun t => nAdd t (nMul Y c.n)) (nMul_add X c.n d)).trans
        ((nAdd_assoc (nMul X c.n) (nMul X d) (nMul Y c.n)).trans
        ((PEq.congr (nAdd (nMul X c.n)) (nAdd_comm (nMul X d) (nMul Y c.n))).trans
         (nAdd_assoc (nMul X c.n) (nMul Y c.n) (nMul X d)).symm)))
      have hR2 : PEq (nAdd (nMul Y c.p) (nMul X c.n)) (nAdd (nAdd (nMul X c.n) (nMul Y c.n)) (nMul Y d)) :=
        (PEq.congr (fun t => nAdd (nMul Y t) (nMul X c.n)) ecp.symm).trans
        ((PEq.congr (fun t => nAdd t (nMul X c.n)) (nMul_add Y c.n d)).trans
        ((nAdd_assoc (nMul Y c.n) (nMul Y d) (nMul X c.n)).trans
        ((PEq.congr (nAdd (nMul Y c.n)) (nAdd_comm (nMul Y d) (nMul X c.n))).trans
        ((nAdd_assoc (nMul Y c.n) (nMul X c.n) (nMul Y d)).symm.trans
         (PEq.congr (fun t => nAdd t (nMul Y d)) (nAdd_comm (nMul Y c.n) (nMul X c.n)))))))
      have hStep : nLe (nAdd (nAdd (nMul X c.n) (nMul Y c.n)) (nMul X d))
                       (nAdd (nAdd (nMul X c.n) (nMul Y c.n)) (nMul Y d)) :=
        nLe_add_left (nAdd (nMul X c.n) (nMul Y c.n))
          (PExists.intro (nMul k d) ((nAdd_mul X k d).symm.trans (PEq.congr (fun t => nMul t d) ek)))
      nLe_rw (hL.trans hL2).symm (hR.trans hR2).symm hStep

theorem zTri (x y : Z) : POr (zLt x y) (POr (zEq x y) (zLt y x)) :=
  nTri (nAdd x.p y.n) (nAdd y.p x.n)

-- ============================================================================
-- 4. Exact Rational Numbers `Q` & Ordered Field Laws (0 axioms!)
-- ============================================================================

structure Q : Type where
  num : Z
  denM1 : N

def Q.den (q : Q) : N := .succ q.denM1
def qOfZ (z : Z) : Q := ⟨z, .zero⟩
def qOfN (k : N) : Q := ⟨zOfN k, .zero⟩
def qZero : Q := qOfN .zero
def qOne : Q := qOfN n1
def qTwo : Q := qOfN n2
def qThree : Q := qOfN n3
def qFour : Q := qOfN n4
def qFive : Q := qOfN n5
def qHalf : Q := ⟨zOne, n1⟩

def qNeg (a : Q) : Q := ⟨zNeg a.num, a.denM1⟩
def qNegOne : Q := qNeg qOne
def qNegTwo : Q := qNeg qTwo
def qNegFour : Q := qNeg qFour

def qAdd (a b : Q) : Q :=
  ⟨zAdd (zMul_n b.den a.num) (zMul_n a.den b.num),
   match nMul a.den b.den with | .zero => .zero | .succ k => k⟩

def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qMul (a b : Q) : Q :=
  ⟨zMul a.num b.num,
   match nMul a.den b.den with | .zero => .zero | .succ k => k⟩

def qSq (x : Q) : Q := qMul x x

def qSum : PList Q → Q
  | .nil => qZero
  | .cons x xs => qAdd x (qSum xs)

def qPosPart (x : Q) : Q :=
  match nLeDec x.num.n x.num.p with
  | true => x
  | false => qZero

def qEq (a b : Q) : Prop := zEq (zMul_n b.den a.num) (zMul_n a.den b.num)
def qLe (a b : Q) : Prop := zLe (zMul_n b.den a.num) (zMul_n a.den b.num)
def qLt (a b : Q) : Prop := zLt (zMul_n b.den a.num) (zMul_n a.den b.num)
def qPos (a : Q) : Prop := qLt qZero a
def qNonneg (a : Q) : Prop := qLe qZero a

theorem qLe_refl (a : Q) : qLe a a := zLe_refl (zMul_n a.den a.num)
theorem qEq_refl (a : Q) : qEq a a := zEq_refl (zMul_n a.den a.num)
theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := zEq_symm h
theorem qLe_of_eq {a b : Q} (h : qEq a b) : qLe a b := zLe_of_eq h
theorem qLe_antisymm {a b : Q} (h1 : qLe a b) (h2 : qLe b a) : qEq a b := zLe_antisymm h1 h2

theorem qLe_trans {a b c : Q} (h1 : qLe a b) (h2 : qLe b c) : qLe a c :=
  have s1 := zLe_mul_n c.den h1
  have s2 := zLe_mul_n a.den h2
  have s1' := zLe_rw .refl (zMul_n_comm a.den c.den b.num) s1
  have s3 := zLe_trans s1' s2
  have s4 := zLe_rw (zMul_n_comm b.den c.den a.num) (zMul_n_comm b.den a.den c.num) s3
  zLe_mul_pos_cancel b.denM1 s4

theorem qEq_trans {a b c : Q} (h1 : qEq a b) (h2 : qEq b c) : qEq a c :=
  qLe_antisymm
    (qLe_trans (zLe_of_eq h1) (zLe_of_eq h2))
    (qLe_trans (zLe_of_eq h2.symm) (zLe_of_eq h1.symm))

theorem qTri (a b : Q) : POr (qLt a b) (POr (qEq a b) (qLt b a)) :=
  zTri (zMul_n b.den a.num) (zMul_n a.den b.num)

theorem qLt_not_le {a b : Q} (hlt : qLt a b) (hle : qLe b a) : PFalse :=
  nLt_irrefl (nLe_trans hlt hle)

theorem qLt_of_le_ne {a b : Q} (hle : qLe a b) (hne : PNot (qEq a b)) : qLt a b :=
  match qTri a b with
  | .inl hLt => hLt
  | .inr (.inl hEq) => PFalse.elim (hne hEq)
  | .inr (.inr hGt) => PFalse.elim (nLt_irrefl (nLe_trans hGt hle))

theorem qLt_rw {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') (h : qLt a b) : qLt a' b' :=
  match qTri a' b' with
  | .inl hLt => hLt
  | .inr (.inl hEq) =>
    have hba : qLe b a := qLe_of_eq (qEq_trans hb (qEq_trans (qEq_symm hEq) (qEq_symm ha)))
    PFalse.elim (nLt_irrefl (nLe_trans h hba))
  | .inr (.inr hGt) =>
    have hLe' : qLe b' a' := match hGt with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
    have hba : qLe b a := qLe_trans (qLe_of_eq hb) (qLe_trans hLe' (qLe_of_eq (qEq_symm ha)))
    PFalse.elim (nLt_irrefl (nLe_trans h hba))

theorem qLe_lt_trans {a b c : Q} (hab : qLe a b) (hbc : qLt b c) : qLt a c :=
  match qTri a c with
  | .inl hlt => hlt
  | .inr (.inl heq) => PFalse.elim (qLt_not_le hbc (qLe_trans (qLe_of_eq (qEq_symm heq)) hab))
  | .inr (.inr hgt) =>
    have hca : qLe c a := match hgt with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
    PFalse.elim (qLt_not_le hbc (qLe_trans hca hab))

theorem qLe_add_le {a b c d : Q} (h1 : qLe a b) (h2 : qLe c d) : qLe (qAdd a c) (qAdd b d) :=
  let cd := nMul c.den d.den
  let ab := nMul a.den b.den
  have sumLe := zLe_add_le (zLe_mul_n cd h1) (zLe_mul_n ab h2)
  have eL1 : PEq (zMul_n cd (zMul_n b.den a.num)) (zMul_n (nMul b.den d.den) (zMul_n c.den a.num)) :=
    (zMul_n_assoc b.den cd a.num).trans
    ((PEq.congr (fun t => zMul_n t a.num)
      ((nMul_assoc b.den c.den d.den).symm.trans
      ((PEq.congr (fun t => nMul t d.den) (nMul_comm b.den c.den)).trans
       (nMul_assoc c.den b.den d.den)))).trans
     (zMul_n_assoc c.den (nMul b.den d.den) a.num).symm)
  have eL2 : PEq (zMul_n ab (zMul_n d.den c.num)) (zMul_n (nMul b.den d.den) (zMul_n a.den c.num)) :=
    (zMul_n_assoc d.den ab c.num).trans
    ((PEq.congr (fun t => zMul_n t c.num)
      ((nMul_comm d.den ab).trans (nMul_assoc a.den b.den d.den))).trans
     (zMul_n_assoc a.den (nMul b.den d.den) c.num).symm)
  have eR1 : PEq (zMul_n cd (zMul_n a.den b.num)) (zMul_n (nMul a.den c.den) (zMul_n d.den b.num)) :=
    (zMul_n_assoc a.den cd b.num).trans
    ((PEq.congr (fun t => zMul_n t b.num)
      ((nMul_assoc a.den c.den d.den).symm.trans (nMul_comm (nMul a.den c.den) d.den))).trans
     (zMul_n_assoc d.den (nMul a.den c.den) b.num).symm)
  have eR2 : PEq (zMul_n ab (zMul_n c.den d.num)) (zMul_n (nMul a.den c.den) (zMul_n b.den d.num)) :=
    (zMul_n_assoc c.den ab d.num).trans
    ((PEq.congr (fun t => zMul_n t d.num)
      ((nMul_assoc c.den a.den b.den).symm.trans
      ((PEq.congr (fun t => nMul t b.den) (nMul_comm c.den a.den)).trans
       (nMul_comm (nMul a.den c.den) b.den)))).trans
     (zMul_n_assoc b.den (nMul a.den c.den) d.num).symm)
  have hL : PEq (zAdd (zMul_n cd (zMul_n b.den a.num)) (zMul_n ab (zMul_n d.den c.num)))
                (zMul_n (qAdd b d).den (qAdd a c).num) :=
    ((PEq.congr (fun t => zAdd t (zMul_n ab (zMul_n d.den c.num))) eL1).trans
     (PEq.congr (zAdd (zMul_n (nMul b.den d.den) (zMul_n c.den a.num))) eL2)).trans
    (zMul_n_add (nMul b.den d.den) (zMul_n c.den a.num) (zMul_n a.den c.num)).symm
  have hR : PEq (zAdd (zMul_n cd (zMul_n a.den b.num)) (zMul_n ab (zMul_n c.den d.num)))
                (zMul_n (qAdd a c).den (qAdd b d).num) :=
    ((PEq.congr (fun t => zAdd t (zMul_n ab (zMul_n c.den d.num))) eR1).trans
     (PEq.congr (zAdd (zMul_n (nMul a.den c.den) (zMul_n d.den b.num))) eR2)).trans
    (zMul_n_add (nMul a.den c.den) (zMul_n d.den b.num) (zMul_n b.den d.num)).symm
  zLe_rw hL hR sumLe

theorem qLe_add_cancel_left {a b c : Q} (h : qLe (qAdd c a) (qAdd c b)) : qLe a b :=
  have h1 := zLe_rw
    (zMul_n_add (nMul c.den b.den) (zMul_n a.den c.num) (zMul_n c.den a.num))
    (zMul_n_add (nMul c.den a.den) (zMul_n b.den c.num) (zMul_n c.den b.num))
    h
  have eC : PEq (zMul_n (nMul c.den b.den) (zMul_n a.den c.num))
                (zMul_n (nMul c.den a.den) (zMul_n b.den c.num)) :=
    (zMul_n_assoc a.den (nMul c.den b.den) c.num).trans
    ((PEq.congr (fun t => zMul_n t c.num)
      ((nMul_assoc a.den c.den b.den).symm.trans
      ((PEq.congr (fun t => nMul t b.den) (nMul_comm a.den c.den)).trans
      ((nMul_assoc c.den a.den b.den).trans
      ((PEq.congr (nMul c.den) (nMul_comm a.den b.den)).trans
      ((nMul_assoc c.den b.den a.den).symm.trans
      ((PEq.congr (fun t => nMul t a.den) (nMul_comm c.den b.den)).trans
       (nMul_assoc b.den c.den a.den)))))))).trans
     (zMul_n_assoc b.den (nMul c.den a.den) c.num).symm)
  have h3 := zLe_add_cancel_left (zLe_rw (PEq.congr (fun t => zAdd t _) eC) .refl h1)
  let cc := nMul c.den c.den
  have eA : PEq (zMul_n (nMul c.den b.den) (zMul_n c.den a.num)) (zMul_n cc (zMul_n b.den a.num)) :=
    (zMul_n_assoc c.den (nMul c.den b.den) a.num).trans
    ((PEq.congr (fun t => zMul_n t a.num)
      ((nMul_assoc c.den c.den b.den).symm.trans (nMul_comm cc b.den))).trans
     (zMul_n_assoc b.den cc a.num).symm)
  have eB : PEq (zMul_n (nMul c.den a.den) (zMul_n c.den b.num)) (zMul_n cc (zMul_n a.den b.num)) :=
    (zMul_n_assoc c.den (nMul c.den a.den) b.num).trans
    ((PEq.congr (fun t => zMul_n t b.num)
      ((nMul_assoc c.den c.den a.den).symm.trans (nMul_comm cc a.den))).trans
     (zMul_n_assoc a.den cc b.num).symm)
  let ccM1 : N := match cc with | .zero => .zero | .succ k => k
  have eCC : PEq (N.succ ccM1) cc := .refl
  zLe_mul_pos_cancel ccM1 (zLe_rw (PEq.congr (fun t => zMul_n t _) eCC.symm)
                                  (PEq.congr (fun t => zMul_n t _) eCC.symm) (zLe_rw eA eB h3))

theorem qLe_mul_nonneg {a b c : Q} (hab : qLe a b) (hc : qNonneg c) : qLe (qMul a c) (qMul b c) :=
  have hcZ : zLe zZero c.num :=
    have e0 : PEq (nAdd (nMul .zero c.den) (nMul c.num.n n1)) (nAdd .zero c.num.n) :=
      (PEq.congr (fun t => nAdd t (nMul c.num.n n1)) (nZero_mul c.den)).trans
      (PEq.congr (nAdd .zero) (nMul_one c.num.n))
    have e1 : PEq (nAdd (nMul c.num.p n1) (nMul .zero c.den)) (nAdd c.num.p .zero) :=
      (PEq.congr (fun t => nAdd t (nMul .zero c.den)) (nMul_one c.num.p)).trans
      (PEq.congr (nAdd c.num.p) (nZero_mul c.den))
    nLe_rw e0 e1 hc
  have hZ2 := zLe_mul_n c.den (zLe_mul_nonneg hab hcZ)
  have zMul_n_mul : ∀ (k : N) (x y : Z), PEq (zMul_n k (zMul x y)) (zMul (zMul_n k x) y) := fun k x y =>
    have e1 : ∀ p1 p2 q1 q2 : N, PEq (nMul (nAdd (nMul p1 q1) (nMul p2 q2)) k)
                                     (nAdd (nMul (nMul p1 k) q1) (nMul (nMul p2 k) q2)) := fun p1 p2 q1 q2 =>
      (nAdd_mul (nMul p1 q1) (nMul p2 q2) k).trans
      ((PEq.congr (fun t => nAdd t (nMul (nMul p2 q2) k))
        ((nMul_assoc p1 q1 k).trans ((PEq.congr (nMul p1) (nMul_comm q1 k)).trans (nMul_assoc p1 k q1).symm))).trans
       (PEq.congr (nAdd (nMul (nMul p1 k) q1))
        ((nMul_assoc p2 q2 k).trans ((PEq.congr (nMul p2) (nMul_comm q2 k)).trans (nMul_assoc p2 k q2).symm))))
    (PEq.congr (fun t => Z.mk t (nMul (nAdd (nMul x.p y.n) (nMul x.n y.p)) k)) (e1 x.p x.n y.p y.n)).trans
    (PEq.congr (fun t => Z.mk _ t) (e1 x.p x.n y.n y.p))
  have hL : PEq (zMul_n c.den (zMul (zMul_n b.den a.num) c.num)) (zMul_n (qMul b c).den (qMul a c).num) :=
    (PEq.congr (zMul_n c.den) (zMul_n_mul b.den a.num c.num).symm).trans (zMul_n_assoc b.den c.den (zMul a.num c.num))
  have hR : PEq (zMul_n c.den (zMul (zMul_n a.den b.num) c.num)) (zMul_n (qMul a c).den (qMul b c).num) :=
    (PEq.congr (zMul_n c.den) (zMul_n_mul a.den b.num c.num).symm).trans (zMul_n_assoc a.den c.den (zMul b.num c.num))
  zLe_rw hL hR hZ2

theorem qMul_comm (a b : Q) : qEq (qMul a b) (qMul b a) :=
  have eD : PEq (qMul b a).den (qMul a b).den := nMul_comm b.den a.den
  have hZ : zEq (zMul_n (qMul b a).den (zMul a.num b.num)) (zMul_n (qMul b a).den (zMul b.num a.num)) :=
    have h1 := PEq.congr (fun t => nMul t (qMul b a).den) (zMul_comm a.num b.num)
    (nAdd_mul (zMul a.num b.num).p (zMul b.num a.num).n (qMul b a).den).symm.trans
    (h1.trans (nAdd_mul (zMul b.num a.num).p (zMul a.num b.num).n (qMul b a).den))
  zEq_rw .refl (PEq.congr (fun t => zMul_n t _) eD) hZ

theorem qLe_mul_pos_cancel_left {d a b : Q} (hd : qPos d) (h : qLe (qMul d a) (qMul d b)) : qLe a b :=
  have hdN : nLt d.num.n d.num.p :=
    have e0 : PEq (nAdd (nMul .zero d.den) (nMul d.num.n n1)) d.num.n :=
      (PEq.congr (fun t => nAdd t (nMul d.num.n n1)) (nZero_mul d.den)).trans
      ((nZero_add (nMul d.num.n n1)).trans (nMul_one d.num.n))
    have e1 : PEq (nAdd (nMul d.num.p n1) (nMul .zero d.den)) d.num.p :=
      (PEq.congr (fun t => nAdd t (nMul .zero d.den)) (nMul_one d.num.p)).trans
      (PEq.congr (nAdd d.num.p) (nZero_mul d.den))
    nLt_rw e0 e1 hd
  match hdN with
  | .intro k ek =>
    let dPos : N := .succ k
    have eDiff : PEq (nAdd d.num.n dPos) d.num.p :=
      (nAdd_comm d.num.n (.succ k)).trans
      ((nSucc_add k d.num.n).trans
      ((PEq.congr N.succ (nAdd_comm k d.num.n)).trans ((nSucc_add d.num.n k).symm.trans ek)))
    let dInv : Q := ⟨zOfN d.den, k⟩
    have dInvNonneg : qNonneg dInv :=
      PExists.intro (nMul d.den n1)
        ((PEq.congr (fun t => nAdd t (nMul d.den n1))
          ((PEq.congr (fun t => nAdd t .zero) (nZero_mul dInv.den)).trans (nZero_add .zero))).trans
         ((nZero_add (nMul d.den n1)).trans (PEq.congr (nAdd (nMul d.den n1)) (nZero_mul dInv.den).symm)))
    have hSwap : qLe (qMul a d) (qMul b d) :=
      qLe_trans (qLe_of_eq (qMul_comm a d)) (qLe_trans h (qLe_of_eq (qMul_comm d b)))
    have hMul := qLe_mul_nonneg hSwap dInvNonneg
    have cancelRight : ∀ x : Q, qEq (qMul (qMul x d) dInv) x := fun x =>
      have hZD : zEq (zMul x.num d.num) (zMul_n dPos x.num) :=
        let xp := x.num.p; let xn := x.num.n
        let dp := d.num.p; let dn := d.num.n
        have e1 : PEq (nMul xp dp) (nAdd (nMul xp dn) (nMul xp dPos)) :=
          (PEq.congr (nMul xp) eDiff.symm).trans (nMul_add xp dn dPos)
        have e2 : PEq (nMul xn dp) (nAdd (nMul xn dn) (nMul xn dPos)) :=
          (PEq.congr (nMul xn) eDiff.symm).trans (nMul_add xn dn dPos)
        let C := nAdd (nMul xp dn) (nMul xn dn)
        have hL : PEq (nAdd (nAdd (nMul xp dp) (nMul xn dn)) (nMul xn dPos))
                      (nAdd C (nAdd (nMul xp dPos) (nMul xn dPos))) :=
          (PEq.congr (fun t => nAdd (nAdd t (nMul xn dn)) (nMul xn dPos)) e1).trans
          ((PEq.congr (fun t => nAdd t (nMul xn dPos))
            ((nAdd_assoc (nMul xp dn) (nMul xp dPos) (nMul xn dn)).trans
            ((PEq.congr (nAdd (nMul xp dn)) (nAdd_comm (nMul xp dPos) (nMul xn dn))).trans
             (nAdd_assoc (nMul xp dn) (nMul xn dn) (nMul xp dPos)).symm))).trans
           (nAdd_assoc C (nMul xp dPos) (nMul xn dPos)))
        have hR : PEq (nAdd (nMul xp dPos) (nAdd (nMul xp dn) (nMul xn dp)))
                      (nAdd C (nAdd (nMul xp dPos) (nMul xn dPos))) :=
          (PEq.congr (nAdd (nMul xp dPos))
            ((PEq.congr (nAdd (nMul xp dn)) e2).trans (nAdd_assoc (nMul xp dn) (nMul xn dn) (nMul xn dPos)).symm)).trans
          ((nAdd_assoc (nMul xp dPos) C (nMul xn dPos)).symm.trans
          ((PEq.congr (fun t => nAdd t (nMul xn dPos)) (nAdd_comm (nMul xp dPos) C)).trans
           (nAdd_assoc C (nMul xp dPos) (nMul xn dPos))))
        hL.trans hR.symm
      have zMul_zOfN : ∀ (z : Z) (m : N), PEq (zMul z (zOfN m)) (zMul_n m z) := fun z m =>
        PEq.congr (fun t => Z.mk (nMul z.p m) t) (nZero_add (nMul z.n m))
      have scaleZ : ∀ (m : N) {u v : Z}, zEq u v → zEq (zMul_n m u) (zMul_n m v) := fun m {_ _} hz =>
        (nAdd_mul _ _ m).symm.trans ((PEq.congr (fun t => nMul t m) hz).trans (nAdd_mul _ _ m))
      have step0 : zEq (zMul_n x.den (zMul_n d.den (zMul x.num d.num)))
                       (zMul_n x.den (zMul_n d.den (zMul_n dPos x.num))) :=
        scaleZ x.den (scaleZ d.den hZD)
      have eProd : PEq (zMul_n x.den (zMul_n d.den (zMul_n dPos x.num)))
                       (zMul_n (nMul (nMul x.den d.den) dPos) x.num) :=
        (PEq.congr (zMul_n x.den) (zMul_n_assoc dPos d.den x.num)).trans
        ((zMul_n_assoc (nMul dPos d.den) x.den x.num).trans
         (PEq.congr (fun t => zMul_n t x.num)
           ((nMul_comm (nMul dPos d.den) x.den).trans
           ((nMul_assoc x.den dPos d.den).symm.trans
           ((PEq.congr (fun t => nMul t d.den) (nMul_comm x.den dPos)).trans
           ((nMul_assoc dPos x.den d.den).trans (nMul_comm dPos (nMul x.den d.den))))))))
      zEq_rw (PEq.congr (zMul_n x.den) (zMul_zOfN (zMul x.num d.num) d.den).symm) eProd step0
    qLe_trans (qLe_of_eq (qEq_symm (cancelRight a))) (qLe_trans hMul (qLe_of_eq (cancelRight b)))

theorem qAdd_comm (a b : Q) : qEq (qAdd a b) (qAdd b a) :=
  have eD : PEq (qAdd b a).den (qAdd a b).den := nMul_comm b.den a.den
  have eZ : zEq (qAdd a b).num (qAdd b a).num :=
    (PEq.congr (fun t => nAdd t _) (nAdd_comm (nMul a.num.p b.den) (nMul b.num.p a.den))).trans
    (PEq.congr (nAdd _) (nAdd_comm (nMul b.num.n a.den) (nMul a.num.n b.den)))
  have scaleZ : ∀ (k : N) {u v : Z}, zEq u v → zEq (zMul_n k u) (zMul_n k v) := fun k {_ _} hz =>
    (nAdd_mul _ _ k).symm.trans ((PEq.congr (fun t => nMul t k) hz).trans (nAdd_mul _ _ k))
  zEq_rw .refl (PEq.congr (fun t => zMul_n t _) eD) (scaleZ (qAdd b a).den eZ)

theorem qAdd_assoc (a b c : Q) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) :=
  let dA := a.den; let dB := b.den; let dC := c.den
  have eD : PEq (nMul (nMul dA dB) dC) (nMul dA (nMul dB dC)) := nMul_assoc dA dB dC
  have numEq : ∀ ap bp cp : N,
      PEq (nAdd (nMul (nAdd (nMul ap dB) (nMul bp dA)) dC) (nMul cp (nMul dA dB)))
          (nAdd (nMul ap (nMul dB dC)) (nMul (nAdd (nMul bp dC) (nMul cp dB)) dA)) := fun ap bp cp =>
    (PEq.congr (fun t => nAdd t (nMul cp (nMul dA dB))) (nAdd_mul (nMul ap dB) (nMul bp dA) dC)).trans
    ((nAdd_assoc (nMul (nMul ap dB) dC) (nMul (nMul bp dA) dC) (nMul cp (nMul dA dB))).trans
    ((PEq.congr (fun t => nAdd t _) (nMul_assoc ap dB dC)).trans
     (PEq.congr (nAdd (nMul ap (nMul dB dC)))
       ((PEq.congr (fun t => nAdd t (nMul cp (nMul dA dB)))
          ((nMul_assoc bp dA dC).trans ((PEq.congr (nMul bp) (nMul_comm dA dC)).trans (nMul_assoc bp dC dA).symm))).trans
        ((PEq.congr (nAdd (nMul (nMul bp dC) dA))
          ((PEq.congr (nMul cp) (nMul_comm dA dB)).trans (nMul_assoc cp dB dA).symm)).trans
         (nAdd_mul (nMul bp dC) (nMul cp dB) dA).symm)))))
  have eZ : PEq (qAdd (qAdd a b) c).num (qAdd a (qAdd b c)).num :=
    (PEq.congr (fun t => Z.mk t _) (numEq a.num.p b.num.p c.num.p)).trans
    (PEq.congr (Z.mk _) (numEq a.num.n b.num.n c.num.n))
  zEq_rw (PEq.congr (fun t => zMul_n t _) eD)
         (PEq.congr (zMul_n (nMul (nMul dA dB) dC)) eZ)
         (zEq_refl (zMul_n (nMul (nMul dA dB) dC) (qAdd (qAdd a b) c).num))

theorem qAdd_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') : qEq (qAdd a b) (qAdd a' b') :=
  qLe_antisymm (qLe_add_le (qLe_of_eq ha) (qLe_of_eq hb))
               (qLe_add_le (qLe_of_eq (qEq_symm ha)) (qLe_of_eq (qEq_symm hb)))

theorem qAdd_zero_right (x : Q) : qEq (qAdd x qZero) x :=
  have eD : PEq x.den (nMul x.den n1) := (nMul_one x.den).symm
  have eP : PEq (nAdd (nMul x.num.p n1) (nMul .zero x.den)) x.num.p :=
    (PEq.congr (fun t => nAdd t (nMul .zero x.den)) (nMul_one x.num.p)).trans
    (PEq.congr (nAdd x.num.p) (nZero_mul x.den))
  have eN : PEq (nAdd (nMul x.num.n n1) (nMul .zero x.den)) x.num.n :=
    (PEq.congr (fun t => nAdd t (nMul .zero x.den)) (nMul_one x.num.n)).trans
    (PEq.congr (nAdd x.num.n) (nZero_mul x.den))
  have eZ : PEq (qAdd x qZero).num x.num :=
    (PEq.congr (fun t => Z.mk t _) eP).trans (PEq.congr (Z.mk _) eN)
  zEq_rw (PEq.congr (zMul_n x.den) eZ.symm) (PEq.congr (fun t => zMul_n t x.num) eD) (zEq_refl (zMul_n x.den x.num))

theorem qAdd_zero_left (x : Q) : qEq (qAdd qZero x) x :=
  qEq_trans (qAdd_comm qZero x) (qAdd_zero_right x)

theorem qNeg_le_neg {a b : Q} (h : qLe a b) : qLe (qNeg b) (qNeg a) :=
  nLe_rw (nAdd_comm (nMul a.num.p b.den) (nMul b.num.n a.den))
         (nAdd_comm (nMul b.num.p a.den) (nMul a.num.n b.den)) h

theorem qNeg_congr {a b : Q} (h : qEq a b) : qEq (qNeg a) (qNeg b) :=
  qLe_antisymm (qNeg_le_neg (qLe_of_eq (qEq_symm h))) (qNeg_le_neg (qLe_of_eq h))

theorem qSub_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') : qEq (qSub a b) (qSub a' b') :=
  qAdd_congr ha (qNeg_congr hb)

theorem qSub_le_sub {a b c d : Q} (h1 : qLe a b) (h2 : qLe d c) : qLe (qSub a c) (qSub b d) :=
  qLe_add_le h1 (qNeg_le_neg h2)

theorem qNeg_add_self (b : Q) : qEq (qAdd (qNeg b) b) qZero :=
  let bp := b.num.p; let bn := b.num.n; let bd := b.den
  have eL : PEq (nAdd (nMul (nAdd (nMul bn bd) (nMul bp bd)) n1) (nMul .zero (nMul bd bd)))
                (nAdd (nMul bp bd) (nMul bn bd)) :=
    (PEq.congr (fun t => nAdd t _) (nMul_one _)).trans
    ((PEq.congr (nAdd _) (nZero_mul _)).trans (nAdd_comm (nMul bn bd) (nMul bp bd)))
  have eR : PEq (nAdd (nMul .zero (nMul bd bd)) (nMul (nAdd (nMul bp bd) (nMul bn bd)) n1))
                (nAdd (nMul bp bd) (nMul bn bd)) :=
    (PEq.congr (fun t => nAdd t _) (nZero_mul _)).trans ((nZero_add _).trans (nMul_one _))
  eL.trans eR.symm

theorem qAdd_neg_self (b : Q) : qEq (qAdd b (qNeg b)) qZero :=
  qEq_trans (qAdd_comm b (qNeg b)) (qNeg_add_self b)

theorem qNeg_neg (a : Q) : qEq (qNeg (qNeg a)) a := qEq_refl a
theorem qNeg_add (a b : Q) : qEq (qNeg (qAdd a b)) (qAdd (qNeg a) (qNeg b)) := qEq_refl _

theorem qAdd4 (a b c d : Q) : qEq (qAdd (qAdd a b) (qAdd c d)) (qAdd (qAdd a c) (qAdd b d)) :=
  have s2 : qEq (qAdd b (qAdd c d)) (qAdd c (qAdd b d)) :=
    qEq_trans (qEq_symm (qAdd_assoc b c d))
      (qEq_trans (qAdd_congr (qAdd_comm b c) (qEq_refl d)) (qAdd_assoc c b d))
  qEq_trans (qAdd_assoc a b (qAdd c d))
    (qEq_trans (qAdd_congr (qEq_refl a) s2) (qEq_symm (qAdd_assoc a c (qAdd b d))))

theorem qAdd_sub_cancel (x d : Q) : qEq (qSub (qAdd x d) d) x :=
  qEq_trans (qAdd_assoc x d (qNeg d))
    (qEq_trans (qAdd_congr (qEq_refl x) (qAdd_neg_self d)) (qAdd_zero_right x))

theorem qSub_add_cancel (x d : Q) : qEq (qAdd (qSub x d) d) x :=
  qEq_trans (qAdd_assoc x (qNeg d) d)
    (qEq_trans (qAdd_congr (qEq_refl x) (qNeg_add_self d)) (qAdd_zero_right x))

theorem qAdd_nonneg {a b : Q} (ha : qNonneg a) (hb : qNonneg b) : qNonneg (qAdd a b) :=
  qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right qZero))) (qLe_add_le ha hb)

theorem qAdd_nonneg_eq_zero_left {a b : Q} (ha : qNonneg a) (hb : qNonneg b)
    (hSum : qEq (qAdd a b) qZero) : qEq a qZero :=
  have hLe : qLe a qZero :=
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right a)))
      (qLe_trans (qLe_add_le (qLe_refl a) hb) (qLe_of_eq hSum))
  qLe_antisymm hLe ha

theorem qAdd_nonneg_eq_zero_right {a b : Q} (ha : qNonneg a) (hb : qNonneg b)
    (hSum : qEq (qAdd a b) qZero) : qEq b qZero :=
  qAdd_nonneg_eq_zero_left hb ha (qEq_trans (qAdd_comm b a) hSum)

theorem qMul_zero_right (a : Q) : qEq (qMul a qZero) qZero :=
  have eL : PEq (nAdd (nMul (nAdd (nMul a.num.p .zero) (nMul a.num.n .zero)) n1) (nMul .zero (nMul a.den n1))) .zero :=
    (PEq.congr (fun t => nAdd t _) (nZero_mul n1)).trans
    ((nZero_add _).trans (nZero_mul (nMul a.den n1)))
  have eR : PEq (nAdd (nMul .zero (nMul a.den n1)) (nMul (nAdd (nMul a.num.p .zero) (nMul a.num.n .zero)) n1)) .zero :=
    (PEq.congr (fun t => nAdd t _) (nZero_mul (nMul a.den n1))).trans
    ((nZero_add _).trans (nZero_mul n1))
  eL.trans eR.symm

theorem qMul_zero_left (a : Q) : qEq (qMul qZero a) qZero :=
  qEq_trans (qMul_comm qZero a) (qMul_zero_right a)

theorem qMul_one_right (a : Q) : qEq (qMul a qOne) a :=
  have eD : PEq (nMul a.den n1) a.den := nMul_one a.den
  have eP : PEq (nAdd (nMul a.num.p n1) (nMul a.num.n .zero)) a.num.p := nMul_one a.num.p
  have eN : PEq (nAdd (nMul a.num.p .zero) (nMul a.num.n n1)) a.num.n :=
    (nZero_add (nMul a.num.n n1)).trans (nMul_one a.num.n)
  have eZ : PEq (qMul a qOne).num a.num :=
    (PEq.congr (fun t => Z.mk t _) eP).trans (PEq.congr (Z.mk _) eN)
  zEq_rw (PEq.congr (zMul_n a.den) eZ.symm) (PEq.congr (fun t => zMul_n t a.num) eD.symm) (zEq_refl (zMul_n a.den a.num))

theorem qMul_one_left (a : Q) : qEq (qMul qOne a) a :=
  qEq_trans (qMul_comm qOne a) (qMul_one_right a)

theorem qMul_assoc (a b c : Q) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) :=
  have eD : PEq (nMul (nMul a.den b.den) c.den) (nMul a.den (nMul b.den c.den)) := nMul_assoc a.den b.den c.den
  have zMul_assoc : ∀ x y z : Z, PEq (zMul (zMul x y) z) (zMul x (zMul y z)) := fun x y z =>
    have pEq : PEq (nAdd (nMul (nAdd (nMul x.p y.p) (nMul x.n y.n)) z.p)
                         (nMul (nAdd (nMul x.p y.n) (nMul x.n y.p)) z.n))
                   (nAdd (nMul x.p (nAdd (nMul y.p z.p) (nMul y.n z.n)))
                         (nMul x.n (nAdd (nMul y.p z.n) (nMul y.n z.p)))) :=
      have s1 := (PEq.congr (fun t => nAdd t _) (nAdd_mul (nMul x.p y.p) (nMul x.n y.n) z.p)).trans
                 (PEq.congr (nAdd _) (nAdd_mul (nMul x.p y.n) (nMul x.n y.p) z.n))
      have s2 := nAdd4 (nMul (nMul x.p y.p) z.p) (nMul (nMul x.n y.n) z.p)
                       (nMul (nMul x.p y.n) z.n) (nMul (nMul x.n y.p) z.n)
      have s3L : PEq (nAdd (nMul (nMul x.p y.p) z.p) (nMul (nMul x.p y.n) z.n))
                     (nMul x.p (nAdd (nMul y.p z.p) (nMul y.n z.n))) :=
        ((PEq.congr (fun t => nAdd t _) (nMul_assoc x.p y.p z.p)).trans
         (PEq.congr (nAdd _) (nMul_assoc x.p y.n z.n))).trans (nMul_add x.p _ _).symm
      have s3R : PEq (nAdd (nMul (nMul x.n y.n) z.p) (nMul (nMul x.n y.p) z.n))
                     (nMul x.n (nAdd (nMul y.p z.n) (nMul y.n z.p))) :=
        (nAdd_comm _ _).trans
        (((PEq.congr (fun t => nAdd t _) (nMul_assoc x.n y.p z.n)).trans
          (PEq.congr (nAdd _) (nMul_assoc x.n y.n z.p))).trans (nMul_add x.n _ _).symm)
      s1.trans (s2.trans ((PEq.congr (fun t => nAdd t _) s3L).trans (PEq.congr (nAdd _) s3R)))
    have nEq : PEq (nAdd (nMul (nAdd (nMul x.p y.p) (nMul x.n y.n)) z.n)
                         (nMul (nAdd (nMul x.p y.n) (nMul x.n y.p)) z.p))
                   (nAdd (nMul x.p (nAdd (nMul y.p z.n) (nMul y.n z.p)))
                         (nMul x.n (nAdd (nMul y.p z.p) (nMul y.n z.n)))) :=
      have s1 := (PEq.congr (fun t => nAdd t _) (nAdd_mul (nMul x.p y.p) (nMul x.n y.n) z.n)).trans
                 (PEq.congr (nAdd _) (nAdd_mul (nMul x.p y.n) (nMul x.n y.p) z.p))
      have s2 := nAdd4 (nMul (nMul x.p y.p) z.n) (nMul (nMul x.n y.n) z.n)
                       (nMul (nMul x.p y.n) z.p) (nMul (nMul x.n y.p) z.p)
      have s3L : PEq (nAdd (nMul (nMul x.p y.p) z.n) (nMul (nMul x.p y.n) z.p))
                     (nMul x.p (nAdd (nMul y.p z.n) (nMul y.n z.p))) :=
        ((PEq.congr (fun t => nAdd t _) (nMul_assoc x.p y.p z.n)).trans
         (PEq.congr (nAdd _) (nMul_assoc x.p y.n z.p))).trans (nMul_add x.p _ _).symm
      have s3R : PEq (nAdd (nMul (nMul x.n y.n) z.n) (nMul (nMul x.n y.p) z.p))
                     (nMul x.n (nAdd (nMul y.p z.p) (nMul y.n z.n))) :=
        (nAdd_comm _ _).trans
        (((PEq.congr (fun t => nAdd t _) (nMul_assoc x.n y.p z.p)).trans
          (PEq.congr (nAdd _) (nMul_assoc x.n y.n z.n))).trans (nMul_add x.n _ _).symm)
      s1.trans (s2.trans ((PEq.congr (fun t => nAdd t _) s3L).trans (PEq.congr (nAdd _) s3R)))
    (PEq.congr (fun t => Z.mk t _) pEq).trans (PEq.congr (Z.mk _) nEq)
  zEq_rw (PEq.congr (fun t => zMul_n t _) eD)
         (PEq.congr (zMul_n (nMul (nMul a.den b.den) c.den)) (zMul_assoc a.num b.num c.num))
         (zEq_refl (zMul_n (nMul (nMul a.den b.den) c.den) (zMul (zMul a.num b.num) c.num)))

theorem qMul_neg_right (a b : Q) : qEq (qMul a (qNeg b)) (qNeg (qMul a b)) := qEq_refl _

theorem qMul_neg_left (a b : Q) : qEq (qMul (qNeg a) b) (qNeg (qMul a b)) :=
  qEq_trans (qMul_comm (qNeg a) b) (qEq_trans (qMul_neg_right b a) (qNeg_congr (qMul_comm b a)))

theorem qMul_neg_neg (a b : Q) : qEq (qMul (qNeg a) (qNeg b)) (qMul a b) :=
  qEq_trans (qMul_neg_left a (qNeg b)) (qEq_trans (qNeg_congr (qMul_neg_right a b)) (qNeg_neg (qMul a b)))

theorem qMul_add (a b c : Q) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) :=
  have zMul_add_z : ∀ x y z : Z, PEq (zMul x (zAdd y z)) (zAdd (zMul x y) (zMul x z)) := fun x y z =>
    have eP := ((PEq.congr (fun t => nAdd t _) (nMul_add x.p y.p z.p)).trans
                (PEq.congr (nAdd _) (nMul_add x.n y.n z.n))).trans
               (nAdd4 (nMul x.p y.p) (nMul x.p z.p) (nMul x.n y.n) (nMul x.n z.n))
    have eN := ((PEq.congr (fun t => nAdd t _) (nMul_add x.p y.n z.n)).trans
                (PEq.congr (nAdd _) (nMul_add x.n y.p z.p))).trans
               (nAdd4 (nMul x.p y.n) (nMul x.p z.n) (nMul x.n y.p) (nMul x.n z.p))
    (PEq.congr (fun t => Z.mk t _) eP).trans (PEq.congr (Z.mk _) eN)
  have zMul_zMul_n : ∀ (k : N) (x y : Z), PEq (zMul x (zMul_n k y)) (zMul_n k (zMul x y)) := fun k x y =>
    have e1 : ∀ p1 p2 q1 q2 : N, PEq (nAdd (nMul p1 (nMul q1 k)) (nMul p2 (nMul q2 k)))
                                     (nMul (nAdd (nMul p1 q1) (nMul p2 q2)) k) := fun p1 p2 q1 q2 =>
      ((PEq.congr (fun t => nAdd t _) (nMul_assoc p1 q1 k).symm).trans
       (PEq.congr (nAdd _) (nMul_assoc p2 q2 k).symm)).trans (nAdd_mul _ _ k).symm
    (PEq.congr (fun t => Z.mk t _) (e1 x.p x.n y.p y.n)).trans (PEq.congr (Z.mk _) (e1 x.p x.n y.n y.p))
  let dA := a.den; let dB := b.den; let dC := c.den
  have eRHS_den : PEq (qAdd (qMul a b) (qMul a c)).den (nMul (nMul dA (nMul dB dC)) dA) :=
    (nMul4 dA dB dA dC).trans
    ((PEq.congr (fun t => nMul t (nMul dB dC)) (nMul_comm dA dA)).trans
    ((nMul_assoc dA dA (nMul dB dC)).trans
    ((PEq.congr (nMul dA) (nMul_comm dA (nMul dB dC))).trans (nMul_assoc dA (nMul dB dC) dA).symm)))
  have eLHS_num : PEq (qMul a (qAdd b c)).num (zAdd (zMul_n dC (zMul a.num b.num)) (zMul_n dB (zMul a.num c.num))) :=
    (zMul_add_z a.num (zMul_n dC b.num) (zMul_n dB c.num)).trans
    ((PEq.congr (fun t => zAdd t _) (zMul_zMul_n dC a.num b.num)).trans
     (PEq.congr (zAdd _) (zMul_zMul_n dB a.num c.num)))
  have eRHS_num : PEq (qAdd (qMul a b) (qMul a c)).num
                      (zMul_n dA (zAdd (zMul_n dC (zMul a.num b.num)) (zMul_n dB (zMul a.num c.num)))) :=
    have t1 : PEq (zMul_n (nMul dA dC) (zMul a.num b.num)) (zMul_n dA (zMul_n dC (zMul a.num b.num))) :=
      (PEq.congr (fun t => zMul_n t _) (nMul_comm dA dC)).trans (zMul_n_assoc dC dA _).symm
    have t2 : PEq (zMul_n (nMul dA dB) (zMul a.num c.num)) (zMul_n dA (zMul_n dB (zMul a.num c.num))) :=
      (PEq.congr (fun t => zMul_n t _) (nMul_comm dA dB)).trans (zMul_n_assoc dB dA _).symm
    ((PEq.congr (fun t => zAdd t _) t1).trans (PEq.congr (zAdd _) t2)).trans (zMul_n_add dA _ _).symm
  let S := zAdd (zMul_n dC (zMul a.num b.num)) (zMul_n dB (zMul a.num c.num))
  let D := nMul dA (nMul dB dC)
  have hL : PEq (zMul_n (qAdd (qMul a b) (qMul a c)).den (qMul a (qAdd b c)).num) (zMul_n (nMul D dA) S) :=
    (PEq.congr (fun t => zMul_n t _) eRHS_den).trans (PEq.congr (zMul_n (nMul D dA)) eLHS_num)
  have hR : PEq (zMul_n (qMul a (qAdd b c)).den (qAdd (qMul a b) (qMul a c)).num) (zMul_n (nMul D dA) S) :=
    (PEq.congr (zMul_n D) eRHS_num).trans ((zMul_n_assoc dA D S).trans (PEq.congr (fun t => zMul_n t S) (nMul_comm dA D)))
  zEq_rw hL.symm hR.symm (zEq_refl (zMul_n (nMul D dA) S))

theorem qMul_sub (a b c : Q) : qEq (qMul a (qSub b c)) (qSub (qMul a b) (qMul a c)) :=
  qEq_trans (qMul_add a b (qNeg c)) (qAdd_congr (qEq_refl (qMul a b)) (qMul_neg_right a c))

theorem qAdd_mul_r (a b c : Q) : qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) :=
  qEq_trans (qMul_comm (qAdd a b) c)
    (qEq_trans (qMul_add c a b) (qAdd_congr (qMul_comm c a) (qMul_comm c b)))

theorem qSub_mul_r (a b c : Q) : qEq (qMul (qSub a b) c) (qSub (qMul a c) (qMul b c)) :=
  qEq_trans (qAdd_mul_r a (qNeg b) c) (qAdd_congr (qEq_refl (qMul a c)) (qMul_neg_left b c))

theorem qMul_congr_right (a : Q) {b c : Q} (h : qEq b c) : qEq (qMul a b) (qMul a c) :=
  let aP : Q := ⟨zOfN a.num.p, a.denM1⟩
  let aN : Q := ⟨zOfN a.num.n, a.denM1⟩
  have nonnegN : ∀ k dM1 : N, qNonneg ⟨zOfN k, dM1⟩ := fun k dM1 =>
    PExists.intro (nMul k n1)
      ((PEq.congr (fun t => nAdd t (nMul k n1))
        ((PEq.congr (fun t => nAdd t .zero) (nZero_mul (.succ dM1))).trans (nZero_add .zero))).trans
       ((nZero_add (nMul k n1)).trans (PEq.congr (nAdd (nMul k n1)) (nZero_mul (.succ dM1)).symm)))
  have hP : qEq (qMul b aP) (qMul c aP) :=
    qLe_antisymm (qLe_mul_nonneg (qLe_of_eq h) (nonnegN a.num.p a.denM1))
                 (qLe_mul_nonneg (qLe_of_eq (qEq_symm h)) (nonnegN a.num.p a.denM1))
  have hN : qEq (qMul b aN) (qMul c aN) :=
    qLe_antisymm (qLe_mul_nonneg (qLe_of_eq h) (nonnegN a.num.n a.denM1))
                 (qLe_mul_nonneg (qLe_of_eq (qEq_symm h)) (nonnegN a.num.n a.denM1))
  have splitA : ∀ x : Q, qEq (qMul a x) (qSub (qMul x aP) (qMul x aN)) := fun x =>
    let dX := x.den; let dA := a.den
    have eLHS_num : PEq (zMul a.num x.num) (zSub (zMul x.num (zOfN a.num.p)) (zMul x.num (zOfN a.num.n))) :=
      have ep := (PEq.congr (fun t => nAdd t _) (nMul_comm a.num.p x.num.p)).trans
                 (PEq.congr (nAdd _) ((nMul_comm a.num.n x.num.n).trans (nZero_add (nMul x.num.n a.num.n)).symm))
      have en := (PEq.congr (fun t => nAdd t _) ((nMul_comm a.num.p x.num.n).trans (nZero_add (nMul x.num.n a.num.p)).symm)).trans
                 (PEq.congr (nAdd _) (nMul_comm a.num.n x.num.p))
      (PEq.congr (fun t => Z.mk t _) ep).trans (PEq.congr (Z.mk _) en)
    let D := nMul dX dA
    have eRnum : PEq (qSub (qMul x aP) (qMul x aN)).num (zMul_n D (zMul a.num x.num)) :=
      (zMul_n_add D (zMul x.num (zOfN a.num.p)) (zNeg (zMul x.num (zOfN a.num.n)))).symm.trans
      (PEq.congr (zMul_n D) eLHS_num.symm)
    have eR : PEq (zMul_n (nMul dA dX) (qSub (qMul x aP) (qMul x aN)).num) (zMul_n (nMul D D) (zMul a.num x.num)) :=
      (PEq.congr (zMul_n (nMul dA dX)) eRnum).trans
      ((zMul_n_assoc D (nMul dA dX) (zMul a.num x.num)).trans
       (PEq.congr (fun t => zMul_n t (zMul a.num x.num)) (PEq.congr (nMul D) (nMul_comm dA dX))))
    zEq_rw .refl eR.symm (zEq_refl (zMul_n (nMul D D) (zMul a.num x.num)))
  qEq_trans (splitA b) (qEq_trans (qSub_congr hP hN) (qEq_symm (splitA c)))

theorem qMul_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') : qEq (qMul a b) (qMul a' b') :=
  qEq_trans (qMul_congr_right a hb)
    (qEq_trans (qMul_comm a b') (qEq_trans (qMul_congr_right b' ha) (qMul_comm b' a')))

theorem qMul_pos_eq_zero {p x : Q} (hp : qPos p) (hx : qEq (qMul p x) qZero) : qEq x qZero :=
  have h1 : qLe x qZero :=
    qLe_mul_pos_cancel_left hp (qLe_trans (qLe_of_eq hx) (qLe_of_eq (qEq_symm (qMul_zero_right p))))
  have h2 : qLe qZero x :=
    qLe_mul_pos_cancel_left hp (qLe_trans (qLe_of_eq (qMul_zero_right p)) (qLe_of_eq (qEq_symm hx)))
  qLe_antisymm h1 h2

theorem qPos_mul_pos {a b : Q} (ha : qPos a) (hb : qPos b) : qPos (qMul a b) :=
  have ha0 : qNonneg a := match ha with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
  have hb0 : qNonneg b := match hb with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
  have hLe : qNonneg (qMul a b) :=
    qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left b))) (qLe_mul_nonneg ha0 hb0)
  have hNe : PNot (qEq qZero (qMul a b)) := fun hZ =>
    qLt_not_le hb (qLe_of_eq (qMul_pos_eq_zero ha (qEq_symm hZ)))
  qLt_of_le_ne hLe hNe

theorem qPos_sq {a : Q} (ha : qPos a) : qPos (qSq a) := qPos_mul_pos ha ha

theorem qPos_of_neg_lt {a : Q} (h : qLt a qZero) : qPos (qNeg a) :=
  have haLe : qLe a qZero := match h with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
  have hNe : PNot (qEq qZero (qNeg a)) := fun hZ =>
    have haZ : qEq a qZero := qEq_trans (qEq_symm (qNeg_neg a)) (qNeg_congr (qEq_symm hZ))
    qLt_not_le h (qLe_of_eq (qEq_symm haZ))
  qLt_of_le_ne (qNeg_le_neg haLe) hNe

theorem qLt_neg_of_pos {a : Q} (h : qPos a) : qLt (qNeg a) qZero :=
  have ha0 : qNonneg a := match h with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
  have hNe : PNot (qEq (qNeg a) qZero) := fun hZ =>
    have haZ : qEq a qZero := qEq_trans (qEq_symm (qNeg_neg a)) (qNeg_congr hZ)
    qLt_not_le h (qLe_of_eq haZ)
  qLt_of_le_ne (qNeg_le_neg ha0) hNe

theorem qLt_add_pos_right {a b : Q} (hb : qPos b) : qLt a (qAdd a b) :=
  have hb0 : qNonneg b := match hb with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)
  have hLe : qLe a (qAdd a b) :=
    qLe_trans (qLe_of_eq (qEq_symm (qAdd_zero_right a))) (qLe_add_le (qLe_refl a) hb0)
  have hNe : PNot (qEq a (qAdd a b)) := fun hEq =>
    have h1 : qLe (qAdd a b) (qAdd a qZero) :=
      qLe_trans (qLe_of_eq (qEq_symm hEq)) (qLe_of_eq (qEq_symm (qAdd_zero_right a)))
    qLt_not_le hb (qLe_add_cancel_left h1)
  qLt_of_le_ne hLe hNe

theorem qSq_nonneg (x : Q) : qNonneg (qSq x) :=
  match nTri x.num.n x.num.p with
  | .inl (.intro k ek) =>
    have hxNonneg : qNonneg x :=
      have hNP : nLe x.num.n x.num.p := PExists.intro (.succ k) ((nSucc_add x.num.n k).symm.trans ek)
      have e0 : PEq (nAdd (nMul .zero x.den) (nMul x.num.n n1)) x.num.n :=
        (PEq.congr (fun t => nAdd t (nMul x.num.n n1)) (nZero_mul x.den)).trans
        ((nZero_add (nMul x.num.n n1)).trans (nMul_one x.num.n))
      have e1 : PEq (nAdd (nMul x.num.p n1) (nMul .zero x.den)) x.num.p :=
        (PEq.congr (fun t => nAdd t (nMul .zero x.den)) (nMul_one x.num.p)).trans
        (PEq.congr (nAdd x.num.p) (nZero_mul x.den))
      nLe_rw e0.symm e1.symm hNP
    qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left x))) (qLe_mul_nonneg hxNonneg hxNonneg)
  | .inr (.inl eEq) =>
    have hxZero : qEq x qZero :=
      have e0 : PEq (nAdd (nMul x.num.p n1) (nMul .zero x.den)) x.num.p :=
        (PEq.congr (fun t => nAdd t (nMul .zero x.den)) (nMul_one x.num.p)).trans
        (PEq.congr (nAdd x.num.p) (nZero_mul x.den))
      have e1 : PEq (nAdd (nMul .zero x.den) (nMul x.num.n n1)) x.num.n :=
        (PEq.congr (fun t => nAdd t (nMul x.num.n n1)) (nZero_mul x.den)).trans
        ((nZero_add (nMul x.num.n n1)).trans (nMul_one x.num.n))
      e0.trans (eEq.symm.trans e1.symm)
    qLe_of_eq (qEq_symm (qEq_trans (qMul_congr hxZero hxZero) (qMul_zero_left qZero)))
  | .inr (.inr (.intro k ek)) =>
    have hNegNonneg : qNonneg (qNeg x) :=
      have hPN : nLe x.num.p x.num.n := PExists.intro (.succ k) ((nSucc_add x.num.p k).symm.trans ek)
      have e0 : PEq (nAdd (nMul .zero x.den) (nMul x.num.p n1)) x.num.p :=
        (PEq.congr (fun t => nAdd t (nMul x.num.p n1)) (nZero_mul x.den)).trans
        ((nZero_add (nMul x.num.p n1)).trans (nMul_one x.num.p))
      have e1 : PEq (nAdd (nMul x.num.n n1) (nMul .zero x.den)) x.num.n :=
        (PEq.congr (fun t => nAdd t (nMul .zero x.den)) (nMul_one x.num.n)).trans
        (PEq.congr (nAdd x.num.n) (nZero_mul x.den))
      nLe_rw e0.symm e1.symm hPN
    qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left (qNeg x))))
      (qLe_trans (qLe_mul_nonneg hNegNonneg hNegNonneg) (qLe_of_eq (qMul_neg_neg x x)))

theorem qHalf_add_qHalf : qEq (qAdd qHalf qHalf) qOne := .refl
theorem qMul_two_half : qEq (qMul qTwo qHalf) qOne := .refl
theorem qMul_half_two : qEq (qMul qHalf qTwo) qOne := .refl
theorem qPos_half : qPos qHalf := PExists.intro .zero .refl
theorem qPos_two : qPos qTwo := PExists.intro n1 .refl
theorem qNonneg_half : qNonneg qHalf := PExists.intro n1 .refl

-- ============================================================================
-- 5. Positive Rationals `PosQ` & Complex Rationals `CQ` (0 axioms!)
-- ============================================================================

structure PosQ : Type where
  numM1 : N
  denM1 : N

def PosQ.num (x : PosQ) : N := .succ x.numM1
def PosQ.den (x : PosQ) : N := .succ x.denM1

def posOne : PosQ := ⟨.zero, .zero⟩
def posTwo : PosQ := ⟨n1, .zero⟩
def posThree : PosQ := ⟨n2, .zero⟩
def posFive : PosQ := ⟨n4, .zero⟩
def posSeven : PosQ := ⟨n6, .zero⟩
def posEight : PosQ := ⟨n7, .zero⟩
def posHalf : PosQ := ⟨.zero, n1⟩
def posThird : PosQ := ⟨.zero, n2⟩
def posTwoThirds : PosQ := ⟨n1, n2⟩
def posFifth : PosQ := ⟨.zero, n4⟩
def posOneQuarter : PosQ := ⟨.zero, n3⟩
def posThreeQuarters : PosQ := ⟨n2, n3⟩
def posOfN (k : N) : PosQ := ⟨k, .zero⟩

def posAdd (a b : PosQ) : PosQ :=
  ⟨match nAdd (nMul a.num b.den) (nMul b.num a.den) with | .zero => .zero | .succ k => k,
   match nMul a.den b.den with | .zero => .zero | .succ k => k⟩

def posMul (x y : PosQ) : PosQ :=
  ⟨match nMul x.num y.num with | .zero => .zero | .succ k => k,
   match nMul x.den y.den with | .zero => .zero | .succ k => k⟩

def posInv (x : PosQ) : PosQ := ⟨x.denM1, x.numM1⟩
def posDiv (a b : PosQ) : PosQ := posMul a (posInv b)

def posPow (a : PosQ) : N → PosQ
  | .zero => posOne
  | .succ k => posMul (posPow a k) a

def posEq (x y : PosQ) : Prop := PEq (nMul x.num y.den) (nMul y.num x.den)
def posLe (x y : PosQ) : Prop := nLe (nMul x.num y.den) (nMul y.num x.den)
def posLeDec (a b : PosQ) : Bool :=
  nLeDec (nMul a.num b.den) (nMul b.num a.den)

def qOfPos (x : PosQ) : Q := ⟨zOfN x.num, x.denM1⟩
def qInvPos (x : PosQ) : Q := qOfPos (posInv x)
def qDivPos (a : Q) (d : PosQ) : Q := qMul a (qInvPos d)

def prodPosQ : PList PosQ → PosQ
  | .nil => posOne
  | .cons x xs => posMul x (prodPosQ xs)

def mapPosQ {α : Type u} (f : α → PosQ) : PList α → PList PosQ
  | .nil => .nil
  | .cons x xs => .cons (f x) (mapPosQ f xs)

theorem posLe_refl (x : PosQ) : posLe x x := nLe_refl (nMul x.num x.den)
theorem posEq_refl (x : PosQ) : posEq x x := .refl
theorem posEq_symm {x y : PosQ} (h : posEq x y) : posEq y x := h.symm
theorem posLe_of_eq {x y : PosQ} (h : posEq x y) : posLe x y := nLe_of_eq h

theorem posLe_trans {x y z : PosQ} (h1 : posLe x y) (h2 : posLe y z) : posLe x z :=
  have m := nLe_trans (nLe_mul_right (nMul y.num z.den) h1) (nLe_mul_left (nMul y.num x.den) h2)
  let yn_yd := nMul y.num y.den
  have eL : PEq (nMul (nMul x.num y.den) (nMul y.num z.den)) (nMul (nMul x.num z.den) yn_yd) :=
    (nMul_assoc x.num y.den (nMul y.num z.den)).trans
    ((PEq.congr (nMul x.num)
      ((nMul_assoc y.den y.num z.den).symm.trans
      ((PEq.congr (fun t => nMul t z.den) (nMul_comm y.den y.num)).trans (nMul_comm yn_yd z.den)))).trans
     (nMul_assoc x.num z.den yn_yd).symm)
  have eR : PEq (nMul (nMul y.num x.den) (nMul z.num y.den)) (nMul (nMul z.num x.den) yn_yd) :=
    (nMul_assoc y.num x.den (nMul z.num y.den)).trans
    ((PEq.congr (nMul y.num)
      ((nMul_assoc x.den z.num y.den).symm.trans (PEq.congr (fun t => nMul t y.den) (nMul_comm x.den z.num)))).trans
    ((nMul_assoc y.num (nMul z.num x.den) y.den).symm.trans
    ((PEq.congr (fun t => nMul t y.den) (nMul_comm y.num (nMul z.num x.den))).trans
     (nMul_assoc (nMul z.num x.den) y.num y.den))))
  let k : N := match yn_yd with | .zero => .zero | .succ t => t
  have ek : PEq (N.succ k) yn_yd := .refl
  nMul_pos_cancel_le k (nLe_rw (eL.trans (PEq.congr (nMul _) ek.symm)) (eR.trans (PEq.congr (nMul _) ek.symm)) m)

theorem posLe_mul_le {a b c d : PosQ} (h1 : posLe a b) (h2 : posLe c d) : posLe (posMul a c) (posMul b d) :=
  have m := nLe_trans (nLe_mul_right (nMul c.num d.den) h1) (nLe_mul_left (nMul b.num a.den) h2)
  nLe_rw (nMul4 a.num b.den c.num d.den) (nMul4 b.num a.den d.num c.den) m

theorem posMul_one_right (a : PosQ) : posEq (posMul a posOne) a :=
  (PEq.congr (fun t => nMul t a.den) (nMul_one a.num)).trans
  (PEq.congr (nMul a.num) (nMul_one a.den).symm)

theorem posMul_comm (a b : PosQ) : posEq (posMul a b) (posMul b a) :=
  (PEq.congr (fun t => nMul t (nMul b.den a.den)) (nMul_comm a.num b.num)).trans
  (PEq.congr (nMul (nMul b.num a.num)) (nMul_comm b.den a.den))

theorem posMul_assoc (a b c : PosQ) : posEq (posMul (posMul a b) c) (posMul a (posMul b c)) :=
  (PEq.congr (fun t => nMul t (nMul a.den (nMul b.den c.den))) (nMul_assoc a.num b.num c.num)).trans
  (PEq.congr (nMul (nMul a.num (nMul b.num c.num))) (nMul_assoc a.den b.den c.den).symm)

theorem posInv_cancel (x : PosQ) : posEq (posMul x (posInv x)) posOne :=
  (PEq.congr (fun t => nMul t n1) (nMul_comm x.num x.den)).trans
  ((nMul_one (nMul x.den x.num)).trans (nOne_mul (nMul x.den x.num)).symm)

theorem posMul4 (a b c d : PosQ) : posEq (posMul (posMul a b) (posMul c d)) (posMul (posMul a c) (posMul b d)) :=
  have s : posLe (posMul (posMul a b) (posMul c d)) (posMul (posMul a c) (posMul b d)) :=
    posLe_trans (posLe_of_eq (posMul_assoc a b (posMul c d)))
      (posLe_trans (posLe_mul_le (posLe_refl a)
        (posLe_trans (posLe_of_eq (posEq_symm (posMul_assoc b c d)))
          (posLe_trans (posLe_mul_le (posLe_of_eq (posMul_comm b c)) (posLe_refl d))
                       (posLe_of_eq (posMul_assoc c b d)))))
        (posLe_of_eq (posEq_symm (posMul_assoc a c (posMul b d)))))
  have r : posLe (posMul (posMul a c) (posMul b d)) (posMul (posMul a b) (posMul c d)) :=
    posLe_trans (posLe_of_eq (posMul_assoc a c (posMul b d)))
      (posLe_trans (posLe_mul_le (posLe_refl a)
        (posLe_trans (posLe_of_eq (posEq_symm (posMul_assoc c b d)))
          (posLe_trans (posLe_mul_le (posLe_of_eq (posMul_comm c b)) (posLe_refl d))
                       (posLe_of_eq (posMul_assoc b c d)))))
        (posLe_of_eq (posEq_symm (posMul_assoc a b (posMul c d)))))
  nLe_antisymm s r

theorem qPos_ofPos (x : PosQ) : qPos (qOfPos x) :=
  have e0 : PEq (nAdd (nMul .zero x.den) (nMul .zero n1)) .zero :=
    (PEq.congr (fun t => nAdd t (nMul .zero n1)) (nZero_mul x.den)).trans
    ((nZero_add (nMul .zero n1)).trans (nZero_mul n1))
  have e1 : PEq (nAdd (nMul x.num n1) (nMul .zero x.den)) x.num :=
    (PEq.congr (fun t => nAdd t (nMul .zero x.den)) (nMul_one x.num)).trans
    (PEq.congr (nAdd x.num) (nZero_mul x.den))
  have hPos : nLt .zero x.num :=
    PExists.intro x.numM1 ((nSucc_add .zero x.numM1).trans (PEq.congr N.succ (nZero_add x.numM1)))
  nLt_rw e0.symm e1.symm hPos

theorem qNonneg_ofPos (x : PosQ) : qNonneg (qOfPos x) :=
  match qPos_ofPos x with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)

theorem qEq_of_posEq {x y : PosQ} (h : posEq x y) : qEq (qOfPos x) (qOfPos y) :=
  (PEq.congr (nAdd (nMul x.num y.den)) (nZero_mul x.den)).trans
  (h.trans (PEq.congr (nAdd (nMul y.num x.den)) (nZero_mul y.den)).symm)

theorem posEq_of_qEq {x y : PosQ} (h : qEq (qOfPos x) (qOfPos y)) : posEq x y :=
  have eL : PEq (nAdd (nMul x.num y.den) (nMul .zero x.den)) (nMul x.num y.den) :=
    PEq.congr (nAdd (nMul x.num y.den)) (nZero_mul x.den)
  have eR : PEq (nAdd (nMul y.num x.den) (nMul .zero y.den)) (nMul y.num x.den) :=
    PEq.congr (nAdd (nMul y.num x.den)) (nZero_mul y.den)
  eL.symm.trans (h.trans eR)

theorem qOfPos_add (a b : PosQ) : qEq (qOfPos (posAdd a b)) (qAdd (qOfPos a) (qOfPos b)) :=
  have eN : PEq (nAdd (nMul .zero b.den) (nMul .zero a.den)) .zero :=
    (PEq.congr (fun t => nAdd t (nMul .zero a.den)) (nZero_mul b.den)).trans
    ((nZero_add (nMul .zero a.den)).trans (nZero_mul a.den))
  have eZ : PEq (qAdd (qOfPos a) (qOfPos b)).num (qOfPos (posAdd a b)).num :=
    PEq.congr (Z.mk (nAdd (nMul a.num b.den) (nMul b.num a.den))) eN
  zEq_rw .refl (PEq.congr (zMul_n (nMul a.den b.den)) eZ.symm)
    (zEq_refl (zMul_n (nMul a.den b.den) (qOfPos (posAdd a b)).num))

theorem qOfPos_mul (a b : PosQ) : qEq (qOfPos (posMul a b)) (qMul (qOfPos a) (qOfPos b)) :=
  have eN : PEq (nAdd (nMul a.num .zero) (nMul .zero b.num)) .zero :=
    (nZero_add (nMul .zero b.num)).trans (nZero_mul b.num)
  have eZ : PEq (qMul (qOfPos a) (qOfPos b)).num (qOfPos (posMul a b)).num :=
    PEq.congr (Z.mk _) eN
  zEq_rw .refl (PEq.congr (zMul_n (nMul a.den b.den)) eZ.symm)
    (zEq_refl (zMul_n (nMul a.den b.den) (qOfPos (posMul a b)).num))

theorem qOfPos_div_cancel (p q : PosQ) : qEq (qMul (qOfPos p) (qOfPos (posDiv q p))) (qOfPos q) :=
  have e3 : posEq (posMul (posInv p) p) posOne :=
    nLe_antisymm
      (posLe_trans (posLe_of_eq (posMul_comm (posInv p) p)) (posLe_of_eq (posInv_cancel p)))
      (posLe_trans (posLe_of_eq (posEq_symm (posInv_cancel p))) (posLe_of_eq (posMul_comm p (posInv p))))
  have e4 : posEq (posMul q (posMul (posInv p) p)) q :=
    nLe_antisymm
      (posLe_trans (posLe_mul_le (posLe_refl q) (posLe_of_eq e3)) (posLe_of_eq (posMul_one_right q)))
      (posLe_trans (posLe_of_eq (posEq_symm (posMul_one_right q))) (posLe_mul_le (posLe_refl q) (posLe_of_eq (posEq_symm e3))))
  have hPos : posEq (posMul p (posDiv q p)) q :=
    nLe_antisymm
      (posLe_trans (posLe_of_eq (posMul_comm p (posMul q (posInv p))))
        (posLe_trans (posLe_of_eq (posMul_assoc q (posInv p) p)) (posLe_of_eq e4)))
      (posLe_trans (posLe_of_eq (posEq_symm e4))
        (posLe_trans (posLe_of_eq (posEq_symm (posMul_assoc q (posInv p) p)))
                     (posLe_of_eq (posEq_symm (posMul_comm p (posMul q (posInv p)))))))
  qEq_trans (qEq_symm (qOfPos_mul p (posDiv q p))) (qEq_of_posEq hPos)

theorem posEq_of_div_eq_one {a b : PosQ} (h : posEq (posDiv a b) posOne) : posEq a b :=
  ((nMul_one (nMul a.num b.den)).symm.trans (h.trans (nOne_mul (nMul a.den b.num)))).trans (nMul_comm a.den b.num)

theorem posDiv_cancel_left (w p q : PosQ) :
    posEq (posDiv (posMul w p) (posMul w q)) (posDiv p q) :=
  let K := nMul (nMul w.num w.den) (nMul (nMul p.num p.den) (nMul q.num q.den))
  have eL : PEq (nMul (nMul (nMul w.num p.num) (nMul w.den q.den)) (nMul p.den q.num)) K :=
    (PEq.congr (fun t => nMul t (nMul p.den q.num)) (nMul4 w.num p.num w.den q.den)).trans
    ((nMul_assoc (nMul w.num w.den) (nMul p.num q.den) (nMul p.den q.num)).trans
     (PEq.congr (nMul (nMul w.num w.den))
       ((nMul4 p.num q.den p.den q.num).trans (PEq.congr (nMul (nMul p.num p.den)) (nMul_comm q.den q.num)))))
  have eR : PEq (nMul (nMul p.num q.den) (nMul (nMul w.den p.den) (nMul w.num q.num))) K :=
    (PEq.congr (nMul (nMul p.num q.den))
      ((nMul4 w.den p.den w.num q.num).trans (PEq.congr (fun t => nMul t (nMul p.den q.num)) (nMul_comm w.den w.num)))).trans
    ((nMul_comm (nMul p.num q.den) (nMul (nMul w.num w.den) (nMul p.den q.num))).trans
    ((nMul_assoc (nMul w.num w.den) (nMul p.den q.num) (nMul p.num q.den)).trans
     (PEq.congr (nMul (nMul w.num w.den))
       ((nMul4 p.den q.num p.num q.den).trans (PEq.congr (fun t => nMul t (nMul q.num q.den)) (nMul_comm p.den p.num))))))
  eL.trans eR.symm

theorem qDivPos_cancel_left (p : PosQ) (x : Q) : qEq (qMul (qOfPos p) (qDivPos x p)) x :=
  have eInv : qEq (qMul (qOfPos p) (qInvPos p)) qOne :=
    qEq_trans (qEq_symm (qOfPos_mul p (posInv p))) (qEq_of_posEq (posInv_cancel p))
  qEq_trans (qMul_comm (qOfPos p) (qMul x (qInvPos p)))
    (qEq_trans (qMul_assoc x (qInvPos p) (qOfPos p))
      (qEq_trans (qMul_congr (qEq_refl x) (qEq_trans (qMul_comm (qInvPos p) (qOfPos p)) eInv))
                 (qMul_one_right x)))

theorem qDivPos_div_cancel (dp : Q) (p q : PosQ) :
    qEq (qDivPos (qDivPos dp q) (posDiv p q)) (qDivPos dp p) :=
  have eInvDiv : posEq (posInv (posDiv p q)) (posDiv q p) :=
    (PEq.congr (fun t => nMul t (nMul q.den p.num)) (nMul_comm p.den q.num)).trans
    (PEq.congr (nMul (nMul q.num p.den)) (nMul_comm q.den p.num))
  have s1 : qEq (qDivPos (qDivPos dp q) (posDiv p q))
                (qMul (qMul dp (qInvPos q)) (qMul (qOfPos q) (qInvPos p))) :=
    qMul_congr (qEq_refl _) (qEq_trans (qEq_of_posEq eInvDiv) (qOfPos_mul q (posInv p)))
  have eQQ : qEq (qMul (qInvPos q) (qOfPos q)) qOne :=
    qEq_trans (qMul_comm (qInvPos q) (qOfPos q))
      (qEq_trans (qEq_symm (qOfPos_mul q (posInv q))) (qEq_of_posEq (posInv_cancel q)))
  have s2 : qEq (qMul (qMul dp (qInvPos q)) (qMul (qOfPos q) (qInvPos p))) (qDivPos dp p) :=
    qEq_trans (qMul_assoc dp (qInvPos q) (qMul (qOfPos q) (qInvPos p)))
      (qMul_congr (qEq_refl dp)
        (qEq_trans (qEq_symm (qMul_assoc (qInvPos q) (qOfPos q) (qInvPos p)))
          (qEq_trans (qMul_congr eQQ (qEq_refl (qInvPos p))) (qMul_one_left (qInvPos p)))))
  qEq_trans s1 s2

-- Complex Rationals `CQ` & Critical-Line Reflection (for `RiemannHypothesis/`!)
structure CQ : Type where
  re : Q
  im : Q

def cqOneSub (s : CQ) : CQ := ⟨qSub qOne s.re, qNeg s.im⟩

theorem lt_half_imp_one_sub_gt_half {r : Q} (h : qLt r qHalf) : qLt qHalf (qSub qOne r) :=
  have h0 : nLt (nMul r.num.p n2) (nAdd r.den (nMul r.num.n n2)) :=
    have eL : PEq (nAdd (nMul r.num.p n2) (nMul .zero r.den)) (nMul r.num.p n2) :=
      PEq.congr (nAdd (nMul r.num.p n2)) (nZero_mul r.den)
    have eR : PEq (nAdd (nMul n1 r.den) (nMul r.num.n n2)) (nAdd r.den (nMul r.num.n n2)) :=
      PEq.congr (fun t => nAdd t (nMul r.num.n n2)) (nOne_mul r.den)
    nLt_rw eL eR h
  have h1 : nLt (nAdd r.den (nMul r.num.p n2)) (nAdd (nMul r.den n2) (nMul r.num.n n2)) :=
    have eR : PEq (nAdd r.den (nAdd r.den (nMul r.num.n n2))) (nAdd (nMul r.den n2) (nMul r.num.n n2)) :=
      (nAdd_assoc r.den r.den (nMul r.num.n n2)).symm.trans
      (PEq.congr (fun t => nAdd t (nMul r.num.n n2)) (PEq.congr (fun t => nAdd t r.den) (nZero_add r.den).symm))
    nLe_rw .refl eR (nLe_add_left r.den h0)
  have d1r : PEq (nMul n1 r.den) r.den := nOne_mul r.den
  have eGL : PEq (nAdd (nMul n1 (nMul n1 r.den)) (nMul (nAdd (nMul .zero r.den) (nMul r.num.p n1)) n2))
                 (nAdd r.den (nMul r.num.p n2)) :=
    (PEq.congr (fun t => nAdd t _) ((nOne_mul (nMul n1 r.den)).trans d1r)).trans
    (PEq.congr (nAdd r.den)
      (PEq.congr (fun t => nMul t n2)
        ((PEq.congr (fun t => nAdd t (nMul r.num.p n1)) (nZero_mul r.den)).trans
         ((nZero_add (nMul r.num.p n1)).trans (nMul_one r.num.p)))))
  have eGR : PEq (nAdd (nMul (nAdd (nMul n1 r.den) (nMul r.num.n n1)) n2) (nMul .zero (nMul n1 r.den)))
                 (nAdd (nMul r.den n2) (nMul r.num.n n2)) :=
    (PEq.congr (nAdd _) (nZero_mul (nMul n1 r.den))).trans
    ((PEq.congr (fun t => nMul t n2)
      ((PEq.congr (fun t => nAdd t (nMul r.num.n n1)) d1r).trans
       (PEq.congr (nAdd r.den) (nMul_one r.num.n)))).trans (nAdd_mul r.den r.num.n n2))
  nLt_rw eGL.symm eGR.symm h1

-- ============================================================================
-- 6. 4D Hurwitz Quaternions `HQ` (Associative, Euler 4-Square, Wilson Action)
-- ============================================================================

structure HQ : Type where
  w : Q
  x : Q
  y : Q
  z : Q

def hZero : HQ := ⟨qZero, qZero, qZero, qZero⟩
def hOne : HQ := ⟨qOne, qZero, qZero, qZero⟩
def hI : HQ := ⟨qZero, qOne, qZero, qZero⟩
def hJ : HQ := ⟨qZero, qZero, qOne, qZero⟩
def hK : HQ := ⟨qZero, qZero, qZero, qOne⟩

def hAdd (a b : HQ) : HQ := ⟨qAdd a.w b.w, qAdd a.x b.x, qAdd a.y b.y, qAdd a.z b.z⟩
def hNeg (q : HQ) : HQ := ⟨qNeg q.w, qNeg q.x, qNeg q.y, qNeg q.z⟩
def hSub (a b : HQ) : HQ := ⟨qSub a.w b.w, qSub a.x b.x, qSub a.y b.y, qSub a.z b.z⟩
def hScale (s : Q) (q : HQ) : HQ := ⟨qMul s q.w, qMul s q.x, qMul s q.y, qMul s q.z⟩
def hConj (q : HQ) : HQ := ⟨q.w, qNeg q.x, qNeg q.y, qNeg q.z⟩

def hMul (a b : HQ) : HQ :=
  ⟨qSub (qSub (qSub (qMul a.w b.w) (qMul a.x b.x)) (qMul a.y b.y)) (qMul a.z b.z),
   qSub (qAdd (qAdd (qMul a.w b.x) (qMul a.x b.w)) (qMul a.y b.z)) (qMul a.z b.y),
   qAdd (qSub (qAdd (qMul a.w b.y) (qMul a.y b.w)) (qMul a.x b.z)) (qMul a.z b.x),
   qSub (qAdd (qAdd (qMul a.w b.z) (qMul a.z b.w)) (qMul a.x b.y)) (qMul a.y b.x)⟩

def hComm (a b : HQ) : HQ := hSub (hMul a b) (hMul b a)
def dot3 (a b : HQ) : Q := qAdd (qMul a.x b.x) (qAdd (qMul a.y b.y) (qMul a.z b.z))
def hNormSq (q : HQ) : Q := qAdd (qAdd (qSq q.w) (qSq q.x)) (qAdd (qSq q.y) (qSq q.z))
def wilsonAction (W : HQ) : Q := qSub qOne W.w

def hEq (a b : HQ) : Prop :=
  PAnd (qEq a.w b.w) (PAnd (qEq a.x b.x) (PAnd (qEq a.y b.y) (qEq a.z b.z)))

def IsUnitSpin (u : HQ) : Prop := qEq (hNormSq u) qOne
def IsPureSpin (q : HQ) : Prop := qEq q.w qZero

theorem hEq_w {a b : HQ} (h : hEq a b) : qEq a.w b.w := match h with | .intro hw _ => hw
theorem hEq_refl (q : HQ) : hEq q q :=
  PAnd.intro (qEq_refl q.w) (PAnd.intro (qEq_refl q.x) (PAnd.intro (qEq_refl q.y) (qEq_refl q.z)))
theorem hEq_symm {a b : HQ} (h : hEq a b) : hEq b a :=
  match h with
  | .intro hw (.intro hx (.intro hy hz)) =>
    PAnd.intro (qEq_symm hw) (PAnd.intro (qEq_symm hx) (PAnd.intro (qEq_symm hy) (qEq_symm hz)))
theorem hEq_trans {a b c : HQ} (h1 : hEq a b) (h2 : hEq b c) : hEq a c :=
  match h1, h2 with
  | .intro hw1 (.intro hx1 (.intro hy1 hz1)), .intro hw2 (.intro hx2 (.intro hy2 hz2)) =>
    PAnd.intro (qEq_trans hw1 hw2)
      (PAnd.intro (qEq_trans hx1 hx2) (PAnd.intro (qEq_trans hy1 hy2) (qEq_trans hz1 hz2)))

theorem hAdd_congr {a a' b b' : HQ} (ha : hEq a a') (hb : hEq b b') : hEq (hAdd a b) (hAdd a' b') :=
  match ha, hb with
  | .intro aw (.intro ax (.intro ay az)), .intro bw (.intro bx (.intro by_ bz)) =>
    PAnd.intro (qAdd_congr aw bw) (PAnd.intro (qAdd_congr ax bx) (PAnd.intro (qAdd_congr ay by_) (qAdd_congr az bz)))

theorem hNeg_congr {a b : HQ} (h : hEq a b) : hEq (hNeg a) (hNeg b) :=
  match h with
  | .intro hw (.intro hx (.intro hy hz)) =>
    PAnd.intro (qNeg_congr hw) (PAnd.intro (qNeg_congr hx) (PAnd.intro (qNeg_congr hy) (qNeg_congr hz)))

theorem hNeg_neg (q : HQ) : hEq (hNeg (hNeg q)) q :=
  PAnd.intro (qNeg_neg q.w) (PAnd.intro (qNeg_neg q.x) (PAnd.intro (qNeg_neg q.y) (qNeg_neg q.z)))

theorem hSub_congr {a a' b b' : HQ} (ha : hEq a a') (hb : hEq b b') : hEq (hSub a b) (hSub a' b') :=
  match ha, hb with
  | .intro aw (.intro ax (.intro ay az)), .intro bw (.intro bx (.intro by_ bz)) =>
    PAnd.intro (qSub_congr aw bw) (PAnd.intro (qSub_congr ax bx) (PAnd.intro (qSub_congr ay by_) (qSub_congr az bz)))

theorem hScale_congr {s s' : Q} {a a' : HQ} (hs : qEq s s') (ha : hEq a a') : hEq (hScale s a) (hScale s' a') :=
  match ha with
  | .intro aw (.intro ax (.intro ay az)) =>
    PAnd.intro (qMul_congr hs aw) (PAnd.intro (qMul_congr hs ax) (PAnd.intro (qMul_congr hs ay) (qMul_congr hs az)))

theorem hConj_congr {a b : HQ} (h : hEq a b) : hEq (hConj a) (hConj b) :=
  match h with
  | .intro hw (.intro hx (.intro hy hz)) =>
    PAnd.intro hw (PAnd.intro (qNeg_congr hx) (PAnd.intro (qNeg_congr hy) (qNeg_congr hz)))

theorem hMul_congr {a a' b b' : HQ} (ha : hEq a a') (hb : hEq b b') : hEq (hMul a b) (hMul a' b') :=
  match ha, hb with
  | .intro aw (.intro ax (.intro ay az)), .intro bw (.intro bx (.intro by_ bz)) =>
    PAnd.intro
      (qSub_congr (qSub_congr (qSub_congr (qMul_congr aw bw) (qMul_congr ax bx)) (qMul_congr ay by_)) (qMul_congr az bz))
    (PAnd.intro
      (qSub_congr (qAdd_congr (qAdd_congr (qMul_congr aw bx) (qMul_congr ax bw)) (qMul_congr ay bz)) (qMul_congr az by_))
    (PAnd.intro
      (qAdd_congr (qSub_congr (qAdd_congr (qMul_congr aw by_) (qMul_congr ay bw)) (qMul_congr ax bz)) (qMul_congr az bx))
      (qSub_congr (qAdd_congr (qAdd_congr (qMul_congr aw bz) (qMul_congr az bw)) (qMul_congr ax by_)) (qMul_congr ay bx))))

theorem hNormSq_congr {a b : HQ} (h : hEq a b) : qEq (hNormSq a) (hNormSq b) :=
  match h with
  | .intro hw (.intro hx (.intro hy hz)) =>
    qAdd_congr (qAdd_congr (qMul_congr hw hw) (qMul_congr hx hx)) (qAdd_congr (qMul_congr hy hy) (qMul_congr hz hz))

theorem hNormSq_nonneg (q : HQ) : qNonneg (hNormSq q) :=
  qAdd_nonneg (qAdd_nonneg (qSq_nonneg q.w) (qSq_nonneg q.x)) (qAdd_nonneg (qSq_nonneg q.y) (qSq_nonneg q.z))

theorem hAdd_zero_right (q : HQ) : hEq (hAdd q hZero) q :=
  PAnd.intro (qAdd_zero_right q.w) (PAnd.intro (qAdd_zero_right q.x) (PAnd.intro (qAdd_zero_right q.y) (qAdd_zero_right q.z)))

theorem hAdd_zero_left (q : HQ) : hEq (hAdd hZero q) q :=
  PAnd.intro (qAdd_zero_left q.w) (PAnd.intro (qAdd_zero_left q.x) (PAnd.intro (qAdd_zero_left q.y) (qAdd_zero_left q.z)))

theorem hAdd_comm (a b : HQ) : hEq (hAdd a b) (hAdd b a) :=
  PAnd.intro (qAdd_comm a.w b.w) (PAnd.intro (qAdd_comm a.x b.x) (PAnd.intro (qAdd_comm a.y b.y) (qAdd_comm a.z b.z)))

theorem hAdd4 (a b c d : HQ) : hEq (hAdd (hAdd a b) (hAdd c d)) (hAdd (hAdd a c) (hAdd b d)) :=
  PAnd.intro (qAdd4 a.w b.w c.w d.w)
    (PAnd.intro (qAdd4 a.x b.x c.x d.x) (PAnd.intro (qAdd4 a.y b.y c.y d.y) (qAdd4 a.z b.z c.z d.z)))

theorem hSub_eq_hAdd_neg (a b : HQ) : hEq (hSub a b) (hAdd a (hNeg b)) :=
  PAnd.intro (qEq_refl _) (PAnd.intro (qEq_refl _) (PAnd.intro (qEq_refl _) (qEq_refl _)))

theorem hScale_add (s : Q) (a b : HQ) : hEq (hScale s (hAdd a b)) (hAdd (hScale s a) (hScale s b)) :=
  PAnd.intro (qMul_add s a.w b.w) (PAnd.intro (qMul_add s a.x b.x) (PAnd.intro (qMul_add s a.y b.y) (qMul_add s a.z b.z)))

theorem hScale_scale (a b : Q) (q : HQ) : hEq (hScale a (hScale b q)) (hScale (qMul a b) q) :=
  PAnd.intro (qEq_symm (qMul_assoc a b q.w))
    (PAnd.intro (qEq_symm (qMul_assoc a b q.x)) (PAnd.intro (qEq_symm (qMul_assoc a b q.y)) (qEq_symm (qMul_assoc a b q.z))))

theorem hScale_one_id (q : HQ) : hEq (hScale qOne q) q :=
  PAnd.intro (qMul_one_left q.w) (PAnd.intro (qMul_one_left q.x) (PAnd.intro (qMul_one_left q.y) (qMul_one_left q.z)))

theorem hScale_one_eq (s : Q) : hEq (hScale s hOne) ⟨s, qZero, qZero, qZero⟩ :=
  PAnd.intro (qMul_one_right s) (PAnd.intro (qMul_zero_right s) (PAnd.intro (qMul_zero_right s) (qMul_zero_right s)))

theorem hConj_conj (g : HQ) : hEq (hConj (hConj g)) g :=
  PAnd.intro (qEq_refl g.w) (PAnd.intro (qNeg_neg g.x) (PAnd.intro (qNeg_neg g.y) (qNeg_neg g.z)))

theorem hConj_scale (s : Q) (q : HQ) : hEq (hConj (hScale s q)) (hScale s (hConj q)) :=
  PAnd.intro (qEq_refl (qMul s q.w))
    (PAnd.intro (qEq_symm (qMul_neg_right s q.x))
      (PAnd.intro (qEq_symm (qMul_neg_right s q.y)) (qEq_symm (qMul_neg_right s q.z))))

theorem hConj_pure_eq_neg (Ω : HQ) (hPure : IsPureSpin Ω) : hEq (hConj Ω) (hNeg Ω) :=
  have hw : qEq Ω.w (qNeg Ω.w) := qEq_trans hPure (qEq_symm (qEq_trans (qNeg_congr hPure) .refl))
  PAnd.intro hw (PAnd.intro (qEq_refl (qNeg Ω.x)) (PAnd.intro (qEq_refl (qNeg Ω.y)) (qEq_refl (qNeg Ω.z))))

theorem hNormSq_conj (g : HQ) : qEq (hNormSq (hConj g)) (hNormSq g) :=
  qAdd_congr (qAdd_congr (qEq_refl (qSq g.w)) (qMul_neg_neg g.x g.x))
             (qAdd_congr (qMul_neg_neg g.y g.y) (qMul_neg_neg g.z g.z))

theorem hNormSq_neg (u : HQ) : qEq (hNormSq (hNeg u)) (hNormSq u) :=
  qAdd_congr (qAdd_congr (qMul_neg_neg u.w u.w) (qMul_neg_neg u.x u.x))
             (qAdd_congr (qMul_neg_neg u.y u.y) (qMul_neg_neg u.z u.z))

theorem hNeg_pure (u : HQ) (hu : IsPureSpin u) : IsPureSpin (hNeg u) :=
  qEq_trans (qNeg_congr hu) .refl

theorem hNormSq_scale (s : Q) (q : HQ) : qEq (hNormSq (hScale s q)) (qMul (qSq s) (hNormSq q)) :=
  have sqMul : ∀ u : Q, qEq (qSq (qMul s u)) (qMul (qSq s) (qSq u)) := fun u =>
    qEq_trans (qMul_assoc s u (qMul s u))
      (qEq_trans (qMul_congr (qEq_refl s)
        (qEq_trans (qEq_symm (qMul_assoc u s u))
          (qEq_trans (qMul_congr (qMul_comm u s) (qEq_refl u)) (qMul_assoc s u u))))
        (qEq_symm (qMul_assoc s s (qSq u))))
  qEq_trans (qAdd_congr (qAdd_congr (sqMul q.w) (sqMul q.x)) (qAdd_congr (sqMul q.y) (sqMul q.z)))
    (qEq_trans (qAdd_congr (qEq_symm (qMul_add (qSq s) (qSq q.w) (qSq q.x)))
                           (qEq_symm (qMul_add (qSq s) (qSq q.y) (qSq q.z))))
               (qEq_symm (qMul_add (qSq s) _ _)))

theorem hRe_mul_comm (a b : HQ) : qEq (hMul a b).w (hMul b a).w :=
  qSub_congr (qSub_congr (qSub_congr (qMul_comm a.w b.w) (qMul_comm a.x b.x)) (qMul_comm a.y b.y)) (qMul_comm a.z b.z)

theorem hMul_one_right (q : HQ) : hEq (hMul q hOne) q :=
  have subZ : ∀ u v : Q, qEq (qSub u (qMul v qZero)) u := fun u v =>
    qEq_trans (qSub_congr (qEq_refl u) (qMul_zero_right v)) (qAdd_zero_right u)
  have addZ : ∀ u v : Q, qEq (qAdd u (qMul v qZero)) u := fun u v =>
    qEq_trans (qAdd_congr (qEq_refl u) (qMul_zero_right v)) (qAdd_zero_right u)
  PAnd.intro (qEq_trans (subZ _ q.z) (qEq_trans (subZ _ q.y) (qEq_trans (subZ _ q.x) (qMul_one_right q.w))))
    (PAnd.intro (qEq_trans (subZ _ q.z) (qEq_trans (addZ _ q.y) (qEq_trans (qAdd_congr (qMul_zero_right q.w) (qMul_one_right q.x)) (qAdd_zero_left q.x))))
      (PAnd.intro (qEq_trans (addZ _ q.z) (qEq_trans (subZ _ q.x) (qEq_trans (qAdd_congr (qMul_zero_right q.w) (qMul_one_right q.y)) (qAdd_zero_left q.y))))
                  (qEq_trans (subZ _ q.y) (qEq_trans (addZ _ q.x) (qEq_trans (qAdd_congr (qMul_zero_right q.w) (qMul_one_right q.z)) (qAdd_zero_left q.z))))))

theorem hMul_one_left (q : HQ) : hEq (hMul hOne q) q :=
  have subZL : ∀ u v : Q, qEq (qSub u (qMul qZero v)) u := fun u v =>
    qEq_trans (qSub_congr (qEq_refl u) (qMul_zero_left v)) (qAdd_zero_right u)
  have addZL : ∀ u v : Q, qEq (qAdd u (qMul qZero v)) u := fun u v =>
    qEq_trans (qAdd_congr (qEq_refl u) (qMul_zero_left v)) (qAdd_zero_right u)
  PAnd.intro (qEq_trans (subZL _ q.z) (qEq_trans (subZL _ q.y) (qEq_trans (subZL _ q.x) (qMul_one_left q.w))))
    (PAnd.intro (qEq_trans (subZL _ q.y) (qEq_trans (addZL _ q.z) (qEq_trans (qAdd_congr (qMul_one_left q.x) (qMul_zero_left q.w)) (qAdd_zero_right q.x))))
      (PAnd.intro (qEq_trans (addZL _ q.x) (qEq_trans (subZL _ q.z) (qEq_trans (qAdd_congr (qMul_one_left q.y) (qMul_zero_left q.w)) (qAdd_zero_right q.y))))
                  (qEq_trans (subZL _ q.x) (qEq_trans (addZL _ q.y) (qEq_trans (qAdd_congr (qMul_one_left q.z) (qMul_zero_left q.w)) (qAdd_zero_right q.z))))))

theorem hMul_zero_right (q : HQ) : hEq (hMul q hZero) hZero :=
  have z4 : ∀ a b c d : Q, qEq (qSub (qSub (qSub (qMul a qZero) (qMul b qZero)) (qMul c qZero)) (qMul d qZero)) qZero := fun a b c d =>
    qEq_trans (qSub_congr (qSub_congr (qSub_congr (qMul_zero_right a) (qMul_zero_right b)) (qMul_zero_right c)) (qMul_zero_right d)) .refl
  have zA : ∀ a b c d : Q, qEq (qSub (qAdd (qAdd (qMul a qZero) (qMul b qZero)) (qMul c qZero)) (qMul d qZero)) qZero := fun a b c d =>
    qEq_trans (qSub_congr (qAdd_congr (qAdd_congr (qMul_zero_right a) (qMul_zero_right b)) (qMul_zero_right c)) (qMul_zero_right d)) .refl
  have zY : ∀ a b c d : Q, qEq (qAdd (qSub (qAdd (qMul a qZero) (qMul b qZero)) (qMul c qZero)) (qMul d qZero)) qZero := fun a b c d =>
    qEq_trans (qAdd_congr (qSub_congr (qAdd_congr (qMul_zero_right a) (qMul_zero_right b)) (qMul_zero_right c)) (qMul_zero_right d)) .refl
  PAnd.intro (z4 q.w q.x q.y q.z) (PAnd.intro (zA q.w q.x q.y q.z) (PAnd.intro (zY q.w q.y q.x q.z) (zA q.w q.z q.x q.y)))

theorem hMul_conj_eq_normSq (q : HQ) :
    hEq (hMul q (hConj q)) ⟨hNormSq q, qZero, qZero, qZero⟩ :=
  have negNegSub : ∀ u v : Q, qEq (qSub u (qMul v (qNeg v))) (qAdd u (qSq v)) := fun u v =>
    qAdd_congr (qEq_refl u) (qEq_trans (qNeg_congr (qMul_neg_right v v)) (qNeg_neg (qSq v)))
  have hw : qEq (hMul q (hConj q)).w (hNormSq q) :=
    have s1 := negNegSub (qSq q.w) q.x
    have s2 := qEq_trans (qSub_congr s1 (qEq_refl _)) (negNegSub (qAdd (qSq q.w) (qSq q.x)) q.y)
    have s3 := qEq_trans (qSub_congr s2 (qEq_refl _)) (negNegSub (qAdd (qAdd (qSq q.w) (qSq q.x)) (qSq q.y)) q.z)
    qEq_trans s3 (qAdd_assoc (qAdd (qSq q.w) (qSq q.x)) (qSq q.y) (qSq q.z))
  have cancelPair : ∀ u v : Q, qEq (qAdd (qMul u (qNeg v)) (qMul v u)) qZero := fun u v =>
    qEq_trans (qAdd_congr (qMul_neg_right u v) (qMul_comm v u)) (qNeg_add_self (qMul u v))
  have cancelSubNeg : ∀ u v : Q, qEq (qSub (qMul u (qNeg v)) (qMul v (qNeg u))) qZero := fun u v =>
    qEq_trans
      (qAdd_congr (qMul_neg_right u v) (qEq_trans (qNeg_congr (qMul_neg_right v u)) (qEq_trans (qNeg_neg (qMul v u)) (qMul_comm v u))))
      (qNeg_add_self (qMul u v))
  have hx : qEq (hMul q (hConj q)).x qZero :=
    qEq_trans (qSub_congr (qEq_trans (qAdd_congr (cancelPair q.w q.x) (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _))
              (cancelSubNeg q.y q.z)
  have hy : qEq (hMul q (hConj q)).y qZero :=
    have s1 := qEq_trans (qSub_congr (cancelPair q.w q.y) (qEq_refl _))
      (qEq_trans (qAdd_zero_left _) (qEq_trans (qNeg_congr (qMul_neg_right q.x q.z)) (qNeg_neg (qMul q.x q.z))))
    qEq_trans (qAdd_congr s1 (qEq_refl _))
      (qEq_trans (qAdd_congr (qEq_refl _) (qEq_trans (qMul_neg_right q.z q.x) (qNeg_congr (qMul_comm q.z q.x))))
        (qAdd_neg_self (qMul q.x q.z)))
  have hz : qEq (hMul q (hConj q)).z qZero :=
    qEq_trans (qSub_congr (qEq_trans (qAdd_congr (cancelPair q.w q.z) (qEq_refl _)) (qAdd_zero_left _)) (qEq_refl _))
              (cancelSubNeg q.x q.y)
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem hMul_conj_eq_scale_one (q : HQ) : hEq (hMul q (hConj q)) (hScale (hNormSq q) hOne) :=
  hEq_trans (hMul_conj_eq_normSq q) (hEq_symm (hScale_one_eq (hNormSq q)))

theorem hConj_mul_eq_scale_one (q : HQ) : hEq (hMul (hConj q) q) (hScale (hNormSq q) hOne) :=
  have s1 := hMul_congr (hEq_refl (hConj q)) (hEq_symm (hConj_conj q))
  have s2 := hMul_conj_eq_scale_one (hConj q)
  have s3 := hScale_congr (hNormSq_conj q) (hEq_refl hOne)
  hEq_trans s1 (hEq_trans s2 s3)

theorem hUnit_mul_conj (g : HQ) (hg : IsUnitSpin g) : hEq (hMul g (hConj g)) hOne :=
  match hMul_conj_eq_normSq g with
  | .intro hw (.intro hx (.intro hy hz)) =>
    PAnd.intro (qEq_trans hw hg) (PAnd.intro hx (PAnd.intro hy hz))

theorem hConj_mul_unit (g : HQ) (hg : IsUnitSpin g) : hEq (hMul (hConj g) g) hOne :=
  hEq_trans (hMul_congr (hEq_refl (hConj g)) (hEq_symm (hConj_conj g)))
            (hUnit_mul_conj (hConj g) (qEq_trans (hNormSq_conj g) hg))

-- Bilinearity + Associativity (`hMul_assoc`, 64-case basis trilinearity — 0 axioms!)
def hBasisDecomp (q : HQ) : HQ :=
  hAdd (hAdd (hScale q.w hOne) (hScale q.x hI)) (hAdd (hScale q.y hJ) (hScale q.z hK))

theorem hBasisDecomp_eq (q : HQ) : hEq (hBasisDecomp q) q :=
  have hw := qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (qMul_one_right q.w) (qMul_zero_right q.x)) (qAdd_zero_right q.w))
                                   (qEq_trans (qAdd_congr (qMul_zero_right q.y) (qMul_zero_right q.z)) (qAdd_zero_right qZero)))
                       (qAdd_zero_right q.w)
  have hx := qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (qMul_zero_right q.w) (qMul_one_right q.x)) (qAdd_zero_left q.x))
                                   (qEq_trans (qAdd_congr (qMul_zero_right q.y) (qMul_zero_right q.z)) (qAdd_zero_right qZero)))
                       (qAdd_zero_right q.x)
  have hy := qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (qMul_zero_right q.w) (qMul_zero_right q.x)) (qAdd_zero_right qZero))
                                   (qEq_trans (qAdd_congr (qMul_one_right q.y) (qMul_zero_right q.z)) (qAdd_zero_right q.y)))
                       (qAdd_zero_left q.y)
  have hz := qEq_trans (qAdd_congr (qEq_trans (qAdd_congr (qMul_zero_right q.w) (qMul_zero_right q.x)) (qAdd_zero_right qZero))
                                   (qEq_trans (qAdd_congr (qMul_zero_right q.y) (qMul_one_right q.z)) (qAdd_zero_left q.z)))
                       (qAdd_zero_left q.z)
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem hMul_add_left (a b c : HQ) : hEq (hMul (hAdd a b) c) (hAdd (hMul a c) (hMul b c)) :=
  have subDist : ∀ {x1 x2 y1 y2 : Q}, qEq (qSub (qAdd x1 x2) (qAdd y1 y2)) (qAdd (qSub x1 y1) (qSub x2 y2)) :=
    fun {x1 x2 y1 y2} => qEq_trans (qAdd_congr (qEq_refl (qAdd x1 x2)) (qNeg_add y1 y2)) (qAdd4 x1 x2 (qNeg y1) (qNeg y2))
  have hw :=
    have t1 := qEq_trans (qSub_congr (qAdd_mul_r a.w b.w c.w) (qAdd_mul_r a.x b.x c.x)) subDist
    have t2 := qEq_trans (qSub_congr t1 (qAdd_mul_r a.y b.y c.y)) subDist
    qEq_trans (qSub_congr t2 (qAdd_mul_r a.z b.z c.z)) subDist
  have hx :=
    have t1 := qEq_trans (qAdd_congr (qAdd_mul_r a.w b.w c.x) (qAdd_mul_r a.x b.x c.w)) (qAdd4 _ _ _ _)
    have t2 := qEq_trans (qAdd_congr t1 (qAdd_mul_r a.y b.y c.z)) (qAdd4 _ _ _ _)
    qEq_trans (qSub_congr t2 (qAdd_mul_r a.z b.z c.y)) subDist
  have hy :=
    have t1 := qEq_trans (qAdd_congr (qAdd_mul_r a.w b.w c.y) (qAdd_mul_r a.y b.y c.w)) (qAdd4 _ _ _ _)
    have t2 := qEq_trans (qSub_congr t1 (qAdd_mul_r a.x b.x c.z)) subDist
    qEq_trans (qAdd_congr t2 (qAdd_mul_r a.z b.z c.x)) (qAdd4 _ _ _ _)
  have hz :=
    have t1 := qEq_trans (qAdd_congr (qAdd_mul_r a.w b.w c.z) (qAdd_mul_r a.z b.z c.w)) (qAdd4 _ _ _ _)
    have t2 := qEq_trans (qAdd_congr t1 (qAdd_mul_r a.x b.x c.y)) (qAdd4 _ _ _ _)
    qEq_trans (qSub_congr t2 (qAdd_mul_r a.y b.y c.x)) subDist
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem hMul_add_right (a b c : HQ) : hEq (hMul a (hAdd b c)) (hAdd (hMul a b) (hMul a c)) :=
  have subDist : ∀ {x1 x2 y1 y2 : Q}, qEq (qSub (qAdd x1 x2) (qAdd y1 y2)) (qAdd (qSub x1 y1) (qSub x2 y2)) :=
    fun {x1 x2 y1 y2} => qEq_trans (qAdd_congr (qEq_refl (qAdd x1 x2)) (qNeg_add y1 y2)) (qAdd4 x1 x2 (qNeg y1) (qNeg y2))
  have hw :=
    have t1 := qEq_trans (qSub_congr (qMul_add a.w b.w c.w) (qMul_add a.x b.x c.x)) subDist
    have t2 := qEq_trans (qSub_congr t1 (qMul_add a.y b.y c.y)) subDist
    qEq_trans (qSub_congr t2 (qMul_add a.z b.z c.z)) subDist
  have hx :=
    have t1 := qEq_trans (qAdd_congr (qMul_add a.w b.x c.x) (qMul_add a.x b.w c.w)) (qAdd4 _ _ _ _)
    have t2 := qEq_trans (qAdd_congr t1 (qMul_add a.y b.z c.z)) (qAdd4 _ _ _ _)
    qEq_trans (qSub_congr t2 (qMul_add a.z b.y c.y)) subDist
  have hy :=
    have t1 := qEq_trans (qAdd_congr (qMul_add a.w b.y c.y) (qMul_add a.y b.w c.w)) (qAdd4 _ _ _ _)
    have t2 := qEq_trans (qSub_congr t1 (qMul_add a.x b.z c.z)) subDist
    qEq_trans (qAdd_congr t2 (qMul_add a.z b.x c.x)) (qAdd4 _ _ _ _)
  have hz :=
    have t1 := qEq_trans (qAdd_congr (qMul_add a.w b.z c.z) (qMul_add a.z b.w c.w)) (qAdd4 _ _ _ _)
    have t2 := qEq_trans (qAdd_congr t1 (qMul_add a.x b.y c.y)) (qAdd4 _ _ _ _)
    qEq_trans (qSub_congr t2 (qMul_add a.y b.x c.x)) subDist
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem hMul_scale_left (s : Q) (a b : HQ) : hEq (hMul (hScale s a) b) (hScale s (hMul a b)) :=
  have hw :=
    qEq_trans (qSub_congr (qSub_congr (qSub_congr (qMul_assoc s a.w b.w) (qMul_assoc s a.x b.x)) (qMul_assoc s a.y b.y)) (qMul_assoc s a.z b.z))
      (qEq_trans (qSub_congr (qSub_congr (qEq_symm (qMul_sub s _ _)) (qEq_refl _)) (qEq_refl _))
        (qEq_trans (qSub_congr (qEq_symm (qMul_sub s _ _)) (qEq_refl _)) (qEq_symm (qMul_sub s _ _))))
  have hx :=
    qEq_trans (qSub_congr (qAdd_congr (qAdd_congr (qMul_assoc s a.w b.x) (qMul_assoc s a.x b.w)) (qMul_assoc s a.y b.z)) (qMul_assoc s a.z b.y))
      (qEq_trans (qSub_congr (qAdd_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_refl _))
        (qEq_trans (qSub_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_symm (qMul_sub s _ _))))
  have hy :=
    qEq_trans (qAdd_congr (qSub_congr (qAdd_congr (qMul_assoc s a.w b.y) (qMul_assoc s a.y b.w)) (qMul_assoc s a.x b.z)) (qMul_assoc s a.z b.x))
      (qEq_trans (qAdd_congr (qSub_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_refl _))
        (qEq_trans (qAdd_congr (qEq_symm (qMul_sub s _ _)) (qEq_refl _)) (qEq_symm (qMul_add s _ _))))
  have hz :=
    qEq_trans (qSub_congr (qAdd_congr (qAdd_congr (qMul_assoc s a.w b.z) (qMul_assoc s a.z b.w)) (qMul_assoc s a.x b.y)) (qMul_assoc s a.y b.x))
      (qEq_trans (qSub_congr (qAdd_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_refl _))
        (qEq_trans (qSub_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_symm (qMul_sub s _ _))))
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem hMul_scale_right (s : Q) (a b : HQ) : hEq (hMul a (hScale s b)) (hScale s (hMul a b)) :=
  have pull : ∀ x y : Q, qEq (qMul x (qMul s y)) (qMul s (qMul x y)) := fun x y =>
    qEq_trans (qEq_symm (qMul_assoc x s y)) (qEq_trans (qMul_congr (qMul_comm x s) (qEq_refl y)) (qMul_assoc s x y))
  have hw :=
    qEq_trans (qSub_congr (qSub_congr (qSub_congr (pull a.w b.w) (pull a.x b.x)) (pull a.y b.y)) (pull a.z b.z))
      (qEq_trans (qSub_congr (qSub_congr (qEq_symm (qMul_sub s _ _)) (qEq_refl _)) (qEq_refl _))
        (qEq_trans (qSub_congr (qEq_symm (qMul_sub s _ _)) (qEq_refl _)) (qEq_symm (qMul_sub s _ _))))
  have hx :=
    qEq_trans (qSub_congr (qAdd_congr (qAdd_congr (pull a.w b.x) (pull a.x b.w)) (pull a.y b.z)) (pull a.z b.y))
      (qEq_trans (qSub_congr (qAdd_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_refl _))
        (qEq_trans (qSub_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_symm (qMul_sub s _ _))))
  have hy :=
    qEq_trans (qAdd_congr (qSub_congr (qAdd_congr (pull a.w b.y) (pull a.y b.w)) (pull a.x b.z)) (pull a.z b.x))
      (qEq_trans (qAdd_congr (qSub_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_refl _))
        (qEq_trans (qAdd_congr (qEq_symm (qMul_sub s _ _)) (qEq_refl _)) (qEq_symm (qMul_add s _ _))))
  have hz :=
    qEq_trans (qSub_congr (qAdd_congr (qAdd_congr (pull a.w b.z) (pull a.z b.w)) (pull a.x b.y)) (pull a.y b.x))
      (qEq_trans (qSub_congr (qAdd_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_refl _))
        (qEq_trans (qSub_congr (qEq_symm (qMul_add s _ _)) (qEq_refl _)) (qEq_symm (qMul_sub s _ _))))
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem hMul_neg_right (a b : HQ) : hEq (hMul a (hNeg b)) (hNeg (hMul a b)) :=
  have hSN : ∀ q : HQ, hEq (hNeg q) (hScale qNegOne q) := fun q =>
    have f : ∀ t : Q, qEq (qNeg t) (qMul qNegOne t) := fun t =>
      qEq_symm (qEq_trans (qMul_neg_left qOne t) (qNeg_congr (qMul_one_left t)))
    PAnd.intro (f q.w) (PAnd.intro (f q.x) (PAnd.intro (f q.y) (f q.z)))
  hEq_trans (hMul_congr (hEq_refl a) (hSN b))
    (hEq_trans (hMul_scale_right qNegOne a b) (hEq_symm (hSN (hMul a b))))

theorem hMul_neg_left (a b : HQ) : hEq (hMul (hNeg a) b) (hNeg (hMul a b)) :=
  have hSN : ∀ q : HQ, hEq (hNeg q) (hScale qNegOne q) := fun q =>
    have f : ∀ t : Q, qEq (qNeg t) (qMul qNegOne t) := fun t =>
      qEq_symm (qEq_trans (qMul_neg_left qOne t) (qNeg_congr (qMul_one_left t)))
    PAnd.intro (f q.w) (PAnd.intro (f q.x) (PAnd.intro (f q.y) (f q.z)))
  hEq_trans (hMul_congr (hSN a) (hEq_refl b))
    (hEq_trans (hMul_scale_left qNegOne a b) (hEq_symm (hSN (hMul a b))))

theorem hMul_sub_left (a b c : HQ) : hEq (hMul (hSub a b) c) (hSub (hMul a c) (hMul b c)) :=
  hEq_trans (hMul_congr (hSub_eq_hAdd_neg a b) (hEq_refl c))
    (hEq_trans (hMul_add_left a (hNeg b) c)
      (hEq_trans (hAdd_congr (hEq_refl (hMul a c)) (hMul_neg_left b c))
                 (hEq_symm (hSub_eq_hAdd_neg (hMul a c) (hMul b c)))))

theorem hMul_sub_right (a b c : HQ) : hEq (hMul a (hSub b c)) (hSub (hMul a b) (hMul a c)) :=
  hEq_trans (hMul_congr (hEq_refl a) (hSub_eq_hAdd_neg b c))
    (hEq_trans (hMul_add_right a b (hNeg c))
      (hEq_trans (hAdd_congr (hEq_refl (hMul a b)) (hMul_neg_right a c))
                 (hEq_symm (hSub_eq_hAdd_neg (hMul a b) (hMul a c)))))

inductive HBasis : Type where | b1 | bi | bj | bk

def hBasisVal : HBasis → HQ
  | .b1 => hOne | .bi => hI | .bj => hJ | .bk => hK

theorem hMul_assoc_basis (u v w : HBasis) :
    hEq (hMul (hMul (hBasisVal u) (hBasisVal v)) (hBasisVal w))
        (hMul (hBasisVal u) (hMul (hBasisVal v) (hBasisVal w))) :=
  match u with
  | .b1 => match v with
    | .b1 => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bi => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bj => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bk => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
  | .bi => match v with
    | .b1 => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bi => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bj => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bk => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
  | .bj => match v with
    | .b1 => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bi => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bj => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bk => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
  | .bk => match v with
    | .b1 => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bi => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bj => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _
    | .bk => match w with | .b1 => hEq_refl _ | .bi => hEq_refl _ | .bj => hEq_refl _ | .bk => hEq_refl _

theorem hMul_assoc_lift3 (u v : HQ)
    (h1 : hEq (hMul (hMul u v) hOne) (hMul u (hMul v hOne)))
    (hi : hEq (hMul (hMul u v) hI) (hMul u (hMul v hI)))
    (hj : hEq (hMul (hMul u v) hJ) (hMul u (hMul v hJ)))
    (hk : hEq (hMul (hMul u v) hK) (hMul u (hMul v hK))) (c : HQ) :
    hEq (hMul (hMul u v) c) (hMul u (hMul v c)) :=
  have liftAdd : ∀ {x y : HQ},
      hEq (hMul (hMul u v) x) (hMul u (hMul v x)) → hEq (hMul (hMul u v) y) (hMul u (hMul v y)) →
      hEq (hMul (hMul u v) (hAdd x y)) (hMul u (hMul v (hAdd x y))) := fun hx hy =>
    hEq_trans (hMul_add_right (hMul u v) _ _)
      (hEq_trans (hAdd_congr hx hy)
        (hEq_trans (hEq_symm (hMul_add_right u _ _)) (hMul_congr (hEq_refl u) (hEq_symm (hMul_add_right v _ _)))))
  have liftScale : ∀ (s : Q) {x : HQ},
      hEq (hMul (hMul u v) x) (hMul u (hMul v x)) →
      hEq (hMul (hMul u v) (hScale s x)) (hMul u (hMul v (hScale s x))) := fun s {_} hx =>
    hEq_trans (hMul_scale_right s (hMul u v) _)
      (hEq_trans (hScale_congr (qEq_refl s) hx)
        (hEq_trans (hEq_symm (hMul_scale_right s u _)) (hMul_congr (hEq_refl u) (hEq_symm (hMul_scale_right s v _)))))
  have hD := liftAdd (liftAdd (liftScale c.w h1) (liftScale c.x hi)) (liftAdd (liftScale c.y hj) (liftScale c.z hk))
  hEq_trans (hMul_congr (hEq_refl (hMul u v)) (hEq_symm (hBasisDecomp_eq c)))
    (hEq_trans hD (hMul_congr (hEq_refl u) (hMul_congr (hEq_refl v) (hBasisDecomp_eq c))))

theorem hMul_assoc_lift2 (u : HQ)
    (h1 : (c : HQ) → hEq (hMul (hMul u hOne) c) (hMul u (hMul hOne c)))
    (hi : (c : HQ) → hEq (hMul (hMul u hI) c) (hMul u (hMul hI c)))
    (hj : (c : HQ) → hEq (hMul (hMul u hJ) c) (hMul u (hMul hJ c)))
    (hk : (c : HQ) → hEq (hMul (hMul u hK) c) (hMul u (hMul hK c))) (b c : HQ) :
    hEq (hMul (hMul u b) c) (hMul u (hMul b c)) :=
  have liftAdd : ∀ {x y : HQ},
      hEq (hMul (hMul u x) c) (hMul u (hMul x c)) → hEq (hMul (hMul u y) c) (hMul u (hMul y c)) →
      hEq (hMul (hMul u (hAdd x y)) c) (hMul u (hMul (hAdd x y) c)) := fun hx hy =>
    hEq_trans (hMul_congr (hMul_add_right u _ _) (hEq_refl c))
      (hEq_trans (hMul_add_left _ _ c)
        (hEq_trans (hAdd_congr hx hy)
          (hEq_trans (hEq_symm (hMul_add_right u _ _)) (hMul_congr (hEq_refl u) (hEq_symm (hMul_add_left _ _ c))))))
  have liftScale : ∀ (s : Q) {x : HQ},
      hEq (hMul (hMul u x) c) (hMul u (hMul x c)) →
      hEq (hMul (hMul u (hScale s x)) c) (hMul u (hMul (hScale s x) c)) := fun s {_} hx =>
    hEq_trans (hMul_congr (hMul_scale_right s u _) (hEq_refl c))
      (hEq_trans (hMul_scale_left s _ c)
        (hEq_trans (hScale_congr (qEq_refl s) hx)
          (hEq_trans (hEq_symm (hMul_scale_right s u _)) (hMul_congr (hEq_refl u) (hEq_symm (hMul_scale_left s _ c))))))
  have hD := liftAdd (liftAdd (liftScale b.w (h1 c)) (liftScale b.x (hi c))) (liftAdd (liftScale b.y (hj c)) (liftScale b.z (hk c)))
  hEq_trans (hMul_congr (hMul_congr (hEq_refl u) (hEq_symm (hBasisDecomp_eq b))) (hEq_refl c))
    (hEq_trans hD (hMul_congr (hEq_refl u) (hMul_congr (hBasisDecomp_eq b) (hEq_refl c))))

theorem hMul_assoc_lift1
    (h1 : (b c : HQ) → hEq (hMul (hMul hOne b) c) (hMul hOne (hMul b c)))
    (hi : (b c : HQ) → hEq (hMul (hMul hI b) c) (hMul hI (hMul b c)))
    (hj : (b c : HQ) → hEq (hMul (hMul hJ b) c) (hMul hJ (hMul b c)))
    (hk : (b c : HQ) → hEq (hMul (hMul hK b) c) (hMul hK (hMul b c))) (a b c : HQ) :
    hEq (hMul (hMul a b) c) (hMul a (hMul b c)) :=
  have liftAdd : ∀ {x y : HQ},
      hEq (hMul (hMul x b) c) (hMul x (hMul b c)) → hEq (hMul (hMul y b) c) (hMul y (hMul b c)) →
      hEq (hMul (hMul (hAdd x y) b) c) (hMul (hAdd x y) (hMul b c)) := fun hx hy =>
    hEq_trans (hMul_congr (hMul_add_left _ _ b) (hEq_refl c))
      (hEq_trans (hMul_add_left _ _ c) (hEq_trans (hAdd_congr hx hy) (hEq_symm (hMul_add_left _ _ (hMul b c)))))
  have liftScale : ∀ (s : Q) {x : HQ},
      hEq (hMul (hMul x b) c) (hMul x (hMul b c)) →
      hEq (hMul (hMul (hScale s x) b) c) (hMul (hScale s x) (hMul b c)) := fun s {_} hx =>
    hEq_trans (hMul_congr (hMul_scale_left s _ b) (hEq_refl c))
      (hEq_trans (hMul_scale_left s _ c) (hEq_trans (hScale_congr (qEq_refl s) hx) (hEq_symm (hMul_scale_left s _ (hMul b c)))))
  have hD := liftAdd (liftAdd (liftScale a.w (h1 b c)) (liftScale a.x (hi b c))) (liftAdd (liftScale a.y (hj b c)) (liftScale a.z (hk b c)))
  hEq_trans (hMul_congr (hMul_congr (hEq_symm (hBasisDecomp_eq a)) (hEq_refl b)) (hEq_refl c))
    (hEq_trans hD (hMul_congr (hBasisDecomp_eq a) (hEq_refl (hMul b c))))

theorem hMul_assoc (a b c : HQ) : hEq (hMul (hMul a b) c) (hMul a (hMul b c)) :=
  let forU (u : HBasis) : (b c : HQ) → hEq (hMul (hMul (hBasisVal u) b) c) (hMul (hBasisVal u) (hMul b c)) :=
    hMul_assoc_lift2 (hBasisVal u)
      (hMul_assoc_lift3 (hBasisVal u) hOne (hMul_assoc_basis u .b1 .b1) (hMul_assoc_basis u .b1 .bi) (hMul_assoc_basis u .b1 .bj) (hMul_assoc_basis u .b1 .bk))
      (hMul_assoc_lift3 (hBasisVal u) hI   (hMul_assoc_basis u .bi .b1) (hMul_assoc_basis u .bi .bi) (hMul_assoc_basis u .bi .bj) (hMul_assoc_basis u .bi .bk))
      (hMul_assoc_lift3 (hBasisVal u) hJ   (hMul_assoc_basis u .bj .b1) (hMul_assoc_basis u .bj .bi) (hMul_assoc_basis u .bj .bj) (hMul_assoc_basis u .bj .bk))
      (hMul_assoc_lift3 (hBasisVal u) hK   (hMul_assoc_basis u .bk .b1) (hMul_assoc_basis u .bk .bi) (hMul_assoc_basis u .bk .bj) (hMul_assoc_basis u .bk .bk))
  hMul_assoc_lift1 (forU .b1) (forU .bi) (forU .bj) (forU .bk) a b c

-- Anti-involution `(a * b)† = b† * a†` & Euler's 4-Square Identity `‖a * b‖² = ‖a‖² * ‖b‖²`!
theorem hConj_mul (a b : HQ) : hEq (hConj (hMul a b)) (hMul (hConj b) (hConj a)) :=
  have hw :=
    qSub_congr
      (qSub_congr
        (qSub_congr (qMul_comm a.w b.w) (qEq_trans (qMul_comm a.x b.x) (qEq_symm (qMul_neg_neg b.x a.x))))
        (qEq_trans (qMul_comm a.y b.y) (qEq_symm (qMul_neg_neg b.y a.y))))
      (qEq_trans (qMul_comm a.z b.z) (qEq_symm (qMul_neg_neg b.z a.z)))
  have negSub : ∀ u v : Q, qEq (qNeg (qSub u v)) (qAdd (qNeg u) v) := fun u v =>
    qEq_trans (qNeg_add u (qNeg v)) (qAdd_congr (qEq_refl (qNeg u)) (qNeg_neg v))
  have mulN1 : ∀ u v : Q, qEq (qNeg (qMul u v)) (qMul v (qNeg u)) := fun u v =>
    qEq_trans (qNeg_congr (qMul_comm u v)) (qEq_symm (qMul_neg_right v u))
  have mulN2 : ∀ u v : Q, qEq (qNeg (qMul u v)) (qMul (qNeg v) u) := fun u v =>
    qEq_trans (qNeg_congr (qMul_comm u v)) (qEq_symm (qMul_neg_left v u))
  have mulNN : ∀ u v : Q, qEq (qMul u v) (qMul (qNeg v) (qNeg u)) := fun u v =>
    qEq_trans (qMul_comm u v) (qEq_symm (qMul_neg_neg v u))
  have hx :=
    have s1 := negSub (qAdd (qAdd (qMul a.w b.x) (qMul a.x b.w)) (qMul a.y b.z)) (qMul a.z b.y)
    have s2 := qAdd_congr
      (qEq_trans (qNeg_add _ _) (qAdd_congr (qEq_trans (qNeg_add _ _)
        (qEq_trans (qAdd_comm _ _) (qAdd_congr (mulN1 a.x b.w) (mulN2 a.w b.x)))) (qEq_refl _)))
      (qEq_refl _)
    have s3 := qEq_trans (qAdd_assoc _ (qNeg (qMul a.y b.z)) (qMul a.z b.y))
      (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_comm _ _)) (qEq_symm (qAdd_assoc _ (qMul a.z b.y) (qNeg (qMul a.y b.z)))))
    qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qSub_congr (qAdd_congr (qEq_refl _) (mulNN a.z b.y)) (mulNN a.y b.z))))
  have hy :=
    have s1 := qNeg_add (qSub (qAdd (qMul a.w b.y) (qMul a.y b.w)) (qMul a.x b.z)) (qMul a.z b.x)
    have s2 := qAdd_congr
      (qEq_trans (negSub _ _) (qAdd_congr (qEq_trans (qNeg_add _ _)
        (qEq_trans (qAdd_comm _ _) (qAdd_congr (mulN1 a.y b.w) (mulN2 a.w b.y)))) (qEq_refl _)))
      (qEq_refl _)
    have s3 := qEq_trans (qAdd_assoc _ (qMul a.x b.z) (qNeg (qMul a.z b.x)))
      (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_comm _ _)) (qEq_symm (qAdd_assoc _ (qNeg (qMul a.z b.x)) (qMul a.x b.z))))
    qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qAdd_congr (qSub_congr (qEq_refl _) (mulNN a.z b.x)) (mulNN a.x b.z))))
  have hz :=
    have s1 := negSub (qAdd (qAdd (qMul a.w b.z) (qMul a.z b.w)) (qMul a.x b.y)) (qMul a.y b.x)
    have s2 := qAdd_congr
      (qEq_trans (qNeg_add _ _) (qAdd_congr (qEq_trans (qNeg_add _ _)
        (qEq_trans (qAdd_comm _ _) (qAdd_congr (mulN1 a.z b.w) (mulN2 a.w b.z)))) (qEq_refl _)))
      (qEq_refl _)
    have s3 := qEq_trans (qAdd_assoc _ (qNeg (qMul a.x b.y)) (qMul a.y b.x))
      (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_comm _ _)) (qEq_symm (qAdd_assoc _ (qMul a.y b.x) (qNeg (qMul a.x b.y)))))
    qEq_trans s1 (qEq_trans s2 (qEq_trans s3 (qSub_congr (qAdd_congr (qEq_refl _) (mulNN a.y b.x)) (mulNN a.x b.y))))
  PAnd.intro hw (PAnd.intro hx (PAnd.intro hy hz))

theorem hNormSq_mul (a b : HQ) : qEq (hNormSq (hMul a b)) (qMul (hNormSq a) (hNormSq b)) :=
  have s1 := hMul_congr (hEq_refl (hMul a b)) (hConj_mul a b)
  have s2 := hEq_trans (hMul_assoc a b (hMul (hConj b) (hConj a)))
               (hMul_congr (hEq_refl a) (hEq_symm (hMul_assoc b (hConj b) (hConj a))))
  have s3a := hEq_trans (hMul_congr (hMul_conj_eq_scale_one b) (hEq_refl (hConj a)))
                (hEq_trans (hMul_scale_left (hNormSq b) hOne (hConj a))
                  (hScale_congr (qEq_refl (hNormSq b)) (hMul_one_left (hConj a))))
  have s3 := hEq_trans (hMul_congr (hEq_refl a) s3a) (hMul_scale_right (hNormSq b) a (hConj a))
  have s4 := hScale_congr (qEq_refl (hNormSq b)) (hMul_conj_eq_scale_one a)
  have hw0 := qEq_symm (hEq_w (hMul_conj_eq_normSq (hMul a b)))
  have hw1 := hEq_w (hEq_trans s1 (hEq_trans s2 (hEq_trans s3 s4)))
  have hw2 : qEq (qMul (hNormSq b) (qMul (hNormSq a) qOne)) (qMul (hNormSq a) (hNormSq b)) :=
    qEq_trans (qMul_congr (qEq_refl (hNormSq b)) (qMul_one_right (hNormSq a))) (qMul_comm (hNormSq b) (hNormSq a))
  qEq_trans hw0 (qEq_trans hw1 hw2)

theorem hRe_conj_invariant (g W : HQ) (hg : IsUnitSpin g) :
    qEq (hMul (hMul g W) (hConj g)).w W.w :=
  qEq_trans (hRe_mul_comm (hMul g W) (hConj g))
    (qEq_trans (hEq_w (hEq_symm (hMul_assoc (hConj g) g W)))
      (qEq_trans (hEq_w (hMul_congr (hConj_mul_unit g hg) (hEq_refl W))) (hEq_w (hMul_one_left W))))

-- Wilson Action Identity `‖W - 1‖² = 2 * (1 - Re W)` and Positivity `0 ≤ S_YM(W)`!
theorem wilson_dist_sq_eq_two_action (W : HQ) (hW : IsUnitSpin W) :
    qEq (hNormSq (hSub W hOne)) (qMul qTwo (wilsonAction W)) :=
  have sub0 : ∀ u : Q, qEq (qSub u qZero) u := fun u => qAdd_zero_right u
  have sqSub1 : ∀ u : Q, qEq (qSq (qSub u qOne)) (qAdd (qSub (qSq u) (qMul qTwo u)) qOne) := fun u =>
    have e1 := qMul_sub (qSub u qOne) u qOne
    have e2 := qEq_trans (qAdd_mul_r u qNegOne u)
                 (qAdd_congr (qEq_refl (qSq u)) (qEq_trans (qMul_neg_left qOne u) (qNeg_congr (qMul_one_left u))))
    have e3 := qEq_trans (qNeg_congr (qMul_one_right (qSub u qOne)))
                 (qEq_trans (qNeg_add u qNegOne) (qAdd_congr (qEq_refl (qNeg u)) (qNeg_neg qOne)))
    have e4 := qEq_trans (qAdd_congr e2 e3)
                 (qEq_trans (qAdd_assoc (qSq u) (qNeg u) (qAdd (qNeg u) qOne))
                   (qEq_trans (qAdd_congr (qEq_refl (qSq u)) (qEq_symm (qAdd_assoc (qNeg u) (qNeg u) qOne)))
                     (qEq_symm (qAdd_assoc (qSq u) (qAdd (qNeg u) (qNeg u)) qOne))))
    have eTwoU : qEq (qMul qTwo u) (qAdd u u) :=
      qEq_trans (qAdd_mul_r qOne qOne u) (qAdd_congr (qMul_one_left u) (qMul_one_left u))
    have eNegTwo : qEq (qAdd (qNeg u) (qNeg u)) (qNeg (qMul qTwo u)) :=
      qEq_trans (qEq_symm (qNeg_add u u)) (qNeg_congr (qEq_symm eTwoU))
    qEq_trans e1 (qEq_trans e4 (qAdd_congr (qAdd_congr (qEq_refl (qSq u)) eNegTwo) (qEq_refl qOne)))
  have sXYZ := qAdd_congr (qAdd_congr (sqSub1 W.w) (qMul_congr (sub0 W.x) (sub0 W.x)))
                          (qAdd_congr (qMul_congr (sub0 W.y) (sub0 W.y)) (qMul_congr (sub0 W.z) (sub0 W.z)))
  have sw1 : qEq (qAdd (qAdd (qSub (qSq W.w) (qMul qTwo W.w)) qOne) (qSq W.x))
                 (qAdd (qAdd (qSq W.w) (qSq W.x)) (qSub qOne (qMul qTwo W.w))) :=
    have t3 := qAdd_congr (qEq_trans (qAdd_assoc (qSq W.w) (qNeg (qMul qTwo W.w)) qOne)
                            (qAdd_congr (qEq_refl _) (qAdd_comm _ qOne))) (qEq_refl (qSq W.x))
    qEq_trans t3 (qEq_trans (qAdd_assoc _ _ _)
      (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_comm _ (qSq W.x))) (qEq_symm (qAdd_assoc _ _ _))))
  have sw2 : qEq (qAdd (qAdd (qAdd (qSq W.w) (qSq W.x)) (qSub qOne (qMul qTwo W.w))) (qAdd (qSq W.y) (qSq W.z)))
                 (qAdd (hNormSq W) (qSub qOne (qMul qTwo W.w))) :=
    qEq_trans (qAdd_assoc _ _ _)
      (qEq_trans (qAdd_congr (qEq_refl _) (qAdd_comm _ _)) (qEq_symm (qAdd_assoc _ _ _)))
  have sw3 : qEq (qAdd (hNormSq W) (qSub qOne (qMul qTwo W.w))) (qMul qTwo (wilsonAction W)) :=
    have p1 := qAdd_congr hW (qEq_refl _)
    have p2 := qEq_symm (qAdd_assoc qOne qOne (qNeg (qMul qTwo W.w)))
    have p3 := qAdd_congr (qEq_trans (qEq_refl qTwo) (qEq_symm (qMul_one_right qTwo))) (qEq_refl _)
    qEq_trans p1 (qEq_trans p2 (qEq_trans p3 (qEq_symm (qMul_sub qTwo qOne W.w))))
  qEq_trans sXYZ (qEq_trans (qAdd_congr sw1 (qEq_refl _)) (qEq_trans sw2 sw3))

theorem wilson_action_nonneg (W : HQ) (hW : IsUnitSpin W) : qNonneg (wilsonAction W) :=
  have hDist : qLe (qMul qTwo qZero) (qMul qTwo (wilsonAction W)) :=
    qLe_trans (qLe_of_eq (qMul_zero_right qTwo))
      (qLe_trans (hNormSq_nonneg (hSub W hOne)) (qLe_of_eq (wilson_dist_sq_eq_two_action W hW)))
  qLe_mul_pos_cancel_left qPos_two hDist

-- ============================================================================
-- 7. Canonical 24-Cell Hurwitz Unit, Hurwitz Primes (`p=3`, `p=5`) & Prime Waves!
-- ============================================================================

def hUnitSum : HQ := ⟨qOne, qOne, qOne, qOne⟩
def hurwitzHalf : HQ := hScale qHalf hUnitSum

theorem qSq_half_mul_four : qEq (qMul (qSq qHalf) qFour) qOne :=
  have s1 : qEq (qMul (qMul qHalf qHalf) (qMul qTwo qTwo)) (qMul (qMul qHalf qTwo) (qMul qHalf qTwo)) :=
    qEq_trans (qMul_assoc qHalf qHalf (qMul qTwo qTwo))
      (qEq_trans (qMul_congr (qEq_refl qHalf)
        (qEq_trans (qEq_symm (qMul_assoc qHalf qTwo qTwo))
          (qEq_trans (qMul_congr (qMul_comm qHalf qTwo) (qEq_refl qTwo)) (qMul_assoc qTwo qHalf qTwo))))
        (qEq_symm (qMul_assoc qHalf qTwo (qMul qHalf qTwo))))
  qEq_trans s1 (qEq_trans (qMul_congr qMul_half_two qMul_half_two) (qMul_one_right qOne))

theorem hurwitz_half_spin_is_unit : IsUnitSpin hurwitzHalf :=
  have hSum4 : qEq (hNormSq hUnitSum) qFour := .refl
  qEq_trans (hNormSq_scale qHalf hUnitSum)
    (qEq_trans (qMul_congr (qEq_refl (qSq qHalf)) hSum4) qSq_half_mul_four)

theorem hurwitz_conj_helper (u v : HQ) (h4 : hEq (hMul (hMul hUnitSum u) (hConj hUnitSum)) (hScale qFour v)) :
    hEq (hMul (hMul hurwitzHalf u) (hConj hurwitzHalf)) v :=
  have s1 := hEq_trans (hMul_congr (hMul_scale_left qHalf hUnitSum u) (hConj_scale qHalf hUnitSum))
    (hEq_trans (hMul_scale_left qHalf (hMul hUnitSum u) (hScale qHalf (hConj hUnitSum)))
      (hEq_trans (hScale_congr (qEq_refl qHalf) (hMul_scale_right qHalf (hMul hUnitSum u) (hConj hUnitSum)))
        (hScale_scale qHalf qHalf _)))
  hEq_trans s1
    (hEq_trans (hScale_congr (qEq_refl (qSq qHalf)) h4)
      (hEq_trans (hScale_scale (qSq qHalf) qFour v)
        (hEq_trans (hScale_congr qSq_half_mul_four (hEq_refl v)) (hScale_one_id v))))

theorem hurwitz_cycles_i_to_j : hEq (hMul (hMul hurwitzHalf hI) (hConj hurwitzHalf)) hJ :=
  hurwitz_conj_helper hI hJ (PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl)))
theorem hurwitz_cycles_j_to_k : hEq (hMul (hMul hurwitzHalf hJ) (hConj hurwitzHalf)) hK :=
  hurwitz_conj_helper hJ hK (PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl)))
theorem hurwitz_cycles_k_to_i : hEq (hMul (hMul hurwitzHalf hK) (hConj hurwitzHalf)) hI :=
  hurwitz_conj_helper hK hI (PAnd.intro .refl (PAnd.intro .refl (PAnd.intro .refl .refl)))

-- Canonical `p = 3` Tetrahedral Hurwitz Primes (`α₁..₄`, norm 3) & `p = 5` LPS Primes (`β₁..₆`, norm 5):
def alpha1 : HQ := ⟨qZero, qOne, qOne, qOne⟩
def alpha2 : HQ := ⟨qZero, qOne, qNegOne, qNegOne⟩
def alpha3 : HQ := ⟨qZero, qNegOne, qOne, qNegOne⟩
def alpha4 : HQ := ⟨qZero, qNegOne, qNegOne, qOne⟩

def beta1 : HQ := ⟨qOne, qTwo, qZero, qZero⟩
def beta2 : HQ := ⟨qOne, qNegTwo, qZero, qZero⟩
def beta3 : HQ := ⟨qOne, qZero, qTwo, qZero⟩
def beta4 : HQ := ⟨qOne, qZero, qNegTwo, qZero⟩
def beta5 : HQ := ⟨qOne, qZero, qZero, qTwo⟩
def beta6 : HQ := ⟨qOne, qZero, qZero, qNegTwo⟩

theorem alpha1_norm_three : qEq (hNormSq alpha1) qThree := .refl
theorem beta1_norm_five : qEq (hNormSq beta1) qFive := .refl

theorem hurwitz_primes_do_not_commute : PNot (hEq (hMul alpha1 beta1) (hMul beta1 alpha1)) :=
  fun h =>
    match h with
    | .intro _ (.intro _ (.intro hy _)) =>
      let isOne : N → Prop | .zero => PFalse | .succ .zero => PTrue | .succ (.succ _) => PFalse
      PFalse.elim (PEq.subst (P := isOne) hy.symm PTrue.intro)

-- Hurwitz Prime Waves `R_π(v) = (1/p) π v π†` (Lossless individually, Functorial under composition!)
structure PrimeWave : Type where
  pi : HQ
  normP : PosQ
  norm_eq : qEq (hNormSq pi) (qOfPos normP)

def primeWave_act (w : PrimeWave) (v : HQ) : HQ :=
  hScale (qInvPos w.normP) (hMul (hMul w.pi v) (hConj w.pi))

def primeWave_comp (w2 w1 : PrimeWave) : PrimeWave :=
  { pi := hMul w2.pi w1.pi
    normP := posMul w2.normP w1.normP
    norm_eq := qEq_trans (hNormSq_mul w2.pi w1.pi)
                 (qEq_trans (qMul_congr w2.norm_eq w1.norm_eq) (qEq_symm (qOfPos_mul w2.normP w1.normP))) }

theorem prime_wave_preserves_normSq (w : PrimeWave) (v : HQ) :
    qEq (hNormSq (primeWave_act w v)) (hNormSq v) :=
  have hInv : qEq (qMul (qInvPos w.normP) (qOfPos w.normP)) qOne :=
    qEq_trans (qMul_comm _ _)
      (qEq_trans (qEq_symm (qOfPos_mul w.normP (posInv w.normP))) (qEq_of_posEq (posInv_cancel w.normP)))
  have hInner : qEq (hNormSq (hMul (hMul w.pi v) (hConj w.pi))) (qMul (qSq (qOfPos w.normP)) (hNormSq v)) :=
    have s1 := hNormSq_mul (hMul w.pi v) (hConj w.pi)
    have s2 := qMul_congr (qEq_trans (hNormSq_mul w.pi v) (qMul_congr w.norm_eq (qEq_refl _)))
                          (qEq_trans (hNormSq_conj w.pi) w.norm_eq)
    have s3 : qEq (qMul (qMul (qOfPos w.normP) (hNormSq v)) (qOfPos w.normP)) (qMul (qSq (qOfPos w.normP)) (hNormSq v)) :=
      qEq_trans (qMul_assoc (qOfPos w.normP) (hNormSq v) (qOfPos w.normP))
        (qEq_trans (qMul_congr (qEq_refl _) (qMul_comm (hNormSq v) (qOfPos w.normP)))
                   (qEq_symm (qMul_assoc (qOfPos w.normP) (qOfPos w.normP) (hNormSq v))))
    qEq_trans s1 (qEq_trans s2 s3)
  let a := qInvPos w.normP; let b := qOfPos w.normP
  have hCancel : qEq (qMul (qSq a) (qSq b)) qOne :=
    have s1 : qEq (qMul (qMul a a) (qMul b b)) (qMul (qMul a b) (qMul a b)) :=
      qEq_trans (qMul_assoc a a (qMul b b))
        (qEq_trans (qMul_congr (qEq_refl a)
          (qEq_trans (qEq_symm (qMul_assoc a b b))
            (qEq_trans (qMul_congr (qMul_comm a b) (qEq_refl b)) (qMul_assoc b a b))))
          (qEq_symm (qMul_assoc a b (qMul a b))))
    qEq_trans s1 (qEq_trans (qMul_congr hInv hInv) (qMul_one_right qOne))
  qEq_trans (hNormSq_scale a _)
    (qEq_trans (qMul_congr (qEq_refl _) hInner)
      (qEq_trans (qEq_symm (qMul_assoc (qSq a) (qSq b) (hNormSq v)))
        (qEq_trans (qMul_congr hCancel (qEq_refl (hNormSq v))) (qMul_one_left (hNormSq v)))))

theorem prime_wave_comp_functorial (w2 w1 : PrimeWave) (v : HQ) :
    hEq (primeWave_act (primeWave_comp w2 w1) v) (primeWave_act w2 (primeWave_act w1 v)) :=
  have hConjProd :=
    hEq_trans (hMul_congr (hMul_assoc w2.pi w1.pi v) (hConj_mul w2.pi w1.pi))
      (hEq_trans (hEq_symm (hMul_assoc (hMul w2.pi (hMul w1.pi v)) (hConj w1.pi) (hConj w2.pi)))
                 (hMul_congr (hMul_assoc w2.pi (hMul w1.pi v) (hConj w1.pi)) (hEq_refl (hConj w2.pi))))
  have hInvProd : qEq (qInvPos (posMul w2.normP w1.normP)) (qMul (qInvPos w2.normP) (qInvPos w1.normP)) :=
    qEq_trans (qEq_of_posEq (posEq_refl (posInv (posMul w2.normP w1.normP))))
              (qOfPos_mul (posInv w2.normP) (posInv w1.normP))
  have hRHS :=
    hEq_trans (hScale_congr (qEq_refl _)
      (hEq_trans (hMul_congr (hMul_scale_right (qInvPos w1.normP) w2.pi _) (hEq_refl (hConj w2.pi)))
                 (hMul_scale_left (qInvPos w1.normP) _ (hConj w2.pi))))
      (hScale_scale (qInvPos w2.normP) (qInvPos w1.normP) _)
  hEq_trans (hScale_congr hInvProd hConjProd) (hEq_symm hRHS)

end ToN
