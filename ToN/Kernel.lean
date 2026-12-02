prelude
import Init.Meta
import Lean.Elab.Command

/-!
# Theory of N — Single-File Zero-Axiom Kernel (`Kernel.lean`)

ONE file. Zero third-party dependencies. Zero Mathlib. Zero Lean axioms (`[]`).
Every verified mathematical claim compiles to an actual zero-axiom `Reduces`
annihilation certificate in `Type` — zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorryAx`.

Unified Interaction Machine & Proof-by-Balance-Sheets Core:
  1. Proof by Annihilation (`=`): net balance is `0` (`Balanced`, `Annihilation`)
  2. Proof by Surplus (`≤`, `≥`, `<`, `>`): solvent, backed by explicit reserve `+s`
  3. Proof by Deficit (`≠`, `≰`, `≱`): bankrupt / apart by explicit shortfall `-d`
  4. Exact Split (`∣`, `ExactSplit`, `Divides`) + `State` `*`
  5. 3D/4D Hurwitz Spins (`Spin`, `i`, `j`, `k`, `+`, unary/binary `-`, `*`, `conj`, `norm2`)
  6. Balanced binary encoding (`posUnitsBin`, `negUnitsBin`, `repeatStateBin`) so large
     integers (e.g. `99`, `100000`, `1000000 + 234567 = 1234567`) compile in `O(log n)` depth.
-/

/-! ## 1. Interaction Machine & Universal Zero-Axiom Normalizer -/

inductive State : Type where
  | empty : State
  | unit  : State
  | flip  : State → State
  | join  : State → State → State

inductive Step : State → State → Type where
  | cancel_right (a : State) : Step (State.join a (State.flip a)) State.empty
  | cancel_left  (a : State) : Step (State.join (State.flip a) a) State.empty
  | drop_left    (a : State) : Step (State.join State.empty a) a
  | pad_left     (a : State) : Step a (State.join State.empty a)
  | drop_right   (a : State) : Step (State.join a State.empty) a
  | flip_empty               : Step (State.flip State.empty) State.empty
  | flip_flip    (a : State) : Step (State.flip (State.flip a)) a
  | flip_join    (a b : State) :
      Step (State.flip (State.join a b)) (State.join (State.flip b) (State.flip a))
  | assoc_lr     (a b c : State) :
      Step (State.join (State.join a b) c) (State.join a (State.join b c))
  | assoc_rl     (a b c : State) :
      Step (State.join a (State.join b c)) (State.join (State.join a b) c)
  | swap         (a b : State) :
      Step (State.join a b) (State.join b a)
  | cong_left    {a a' : State} (b : State) : Step a a' → Step (State.join a b) (State.join a' b)
  | cong_right   (a : State) {b b' : State} : Step b b' → Step (State.join a b) (State.join a b')
  | cong_flip    {a a' : State} : Step a a' → Step (State.flip a) (State.flip a')

inductive Reduces : State → State → Type where
  | done (a : State) : Reduces a a
  | next {a b c : State} : Step a b → Reduces b c → Reduces a c

/-- Proof by Annihilation (`a = b`): `a + (-b)` reduces completely to `empty`. -/
def Balanced (a b : State) : Type :=
  Reduces (State.join a (State.flip b)) State.empty

abbrev Annihilation (a b : State) : Type := Balanced a b

noncomputable def chain {a b c : State} (h1 : Reduces a b) (h2 : Reduces b c) : Reduces a c :=
  @Reduces.rec
    (fun x y _ => Reduces y c → Reduces x c)
    (fun _ h => h)
    (fun s _ ih h => Reduces.next s (ih h))
    a b h1 h2

noncomputable def liftLeft {a a' : State} (b : State) (h : Reduces a a') :
    Reduces (State.join a b) (State.join a' b) :=
  @Reduces.rec
    (fun x y _ => Reduces (State.join x b) (State.join y b))
    (fun x => Reduces.done (State.join x b))
    (fun s _ ih => Reduces.next (Step.cong_left b s) ih)
    a a' h

noncomputable def liftRight (a : State) {b b' : State} (h : Reduces b b') :
    Reduces (State.join a b) (State.join a b') :=
  @Reduces.rec
    (fun x y _ => Reduces (State.join a x) (State.join a y))
    (fun x => Reduces.done (State.join a x))
    (fun s _ ih => Reduces.next (Step.cong_right a s) ih)
    b b' h

noncomputable def liftFlip {a a' : State} (h : Reduces a a') :
    Reduces (State.flip a) (State.flip a') :=
  @Reduces.rec
    (fun x y _ => Reduces (State.flip x) (State.flip y))
    (fun x => Reduces.done (State.flip x))
    (fun s _ ih => Reduces.next (Step.cong_flip s) ih)
    a a' h

def step1 {a b : State} (s : Step a b) : Reduces a b :=
  Reduces.next s (Reduces.done b)

def balanceSelf (a : State) : Balanced a a :=
  step1 (Step.cancel_right a)

def posUnits : Nat → State
  | 0 => State.empty
  | Nat.succ n => State.join (posUnits n) State.unit

def negUnits : Nat → State
  | 0 => State.empty
  | Nat.succ n => State.join (negUnits n) (State.flip State.unit)

/-- Balanced binary-depth `State` representation of `n` (depth `≤ 2 * log₂ n`). -/
def posUnitsBinAux : Nat → Nat → State
  | 0, _ => State.empty
  | Nat.succ fuel, n =>
    match n with
    | 0 => State.empty
    | 1 => State.unit
    | _ =>
      let half := posUnitsBinAux fuel (Nat.div n 2)
      let dbl  := State.join half half
      match Nat.mod n 2 with
      | 0 => dbl
      | _ => State.join dbl State.unit

def posUnitsBin (n : Nat) : State :=
  posUnitsBinAux n n

/-- Balanced binary-depth `State` representation of `-n` (depth `≤ 2 * log₂ n`). -/
def negUnitsBinAux : Nat → Nat → State
  | 0, _ => State.empty
  | Nat.succ fuel, n =>
    match n with
    | 0 => State.empty
    | 1 => State.flip State.unit
    | _ =>
      let half := negUnitsBinAux fuel (Nat.div n 2)
      let dbl  := State.join half half
      match Nat.mod n 2 with
      | 0 => dbl
      | _ => State.join dbl (State.flip State.unit)

def negUnitsBin (n : Nat) : State :=
  negUnitsBinAux n n

inductive Signed : Type where
  | pos : Nat → Signed
  | neg : Nat → Signed   -- `neg k` represents `-(k + 1)` units

def Signed.toState : Signed → State
  | Signed.pos n => posUnitsBin n
  | Signed.neg k => negUnitsBin (Nat.succ k)

def Signed.toUnaryState : Signed → State
  | Signed.pos n => posUnits n
  | Signed.neg k => negUnits (Nat.succ k)

def Signed.flip : Signed → Signed
  | Signed.pos 0 => Signed.pos 0
  | Signed.pos (Nat.succ k) => Signed.neg k
  | Signed.neg k => Signed.pos (Nat.succ k)

/-- Zero-axiom Type-level identity (avoids `Init.Eq` / `Prop` / `propext` completely). -/
inductive Same {α : Type} : α → α → Type where
  | refl (a : α) : Same a a

noncomputable def Same.subst {α : Type} {a b : α} (P : α → Type) (h : Same a b) (pa : P a) : P b :=
  @Same.rec α a (fun x _ => P x) pa b h

noncomputable def Same.symm {α : Type} {a b : α} (h : Same a b) : Same b a :=
  @Same.rec α a (fun x _ => Same x a) (Same.refl a) b h

noncomputable def Same.trans {α : Type} {a b c : α} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  @Same.rec α b (fun x _ => Same a x) h1 c h2

noncomputable def Same.cong {α β : Type} (f : α → β) {a b : α} (h : Same a b) : Same (f a) (f b) :=
  @Same.rec α a (fun x _ => Same (f a) (f x)) (Same.refl (f a)) b h

noncomputable def Same.cong2 {α β γ : Type} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (ha : Same a1 a2) (hb : Same b1 b2) : Same (f a1 b1) (f a2 b2) :=
  Same.trans (Same.cong (fun x => f x b1) ha) (Same.cong (fun y => f a2 y) hb)

noncomputable def natAdd_zero_l : (a : Nat) → Same (Nat.add 0 a) a
  | 0 => Same.refl 0
  | Nat.succ k => Same.cong Nat.succ (natAdd_zero_l k)

noncomputable def natAdd_succ_l (a : Nat) : (b : Nat) → Same (Nat.add (Nat.succ a) b) (Nat.succ (Nat.add a b))
  | 0 => Same.refl (Nat.succ a)
  | Nat.succ k => Same.cong Nat.succ (natAdd_succ_l a k)

noncomputable def natAdd_comm (a : Nat) : (b : Nat) → Same (Nat.add a b) (Nat.add b a)
  | 0 => Same.symm (natAdd_zero_l a)
  | Nat.succ k => Same.trans (Same.cong Nat.succ (natAdd_comm a k)) (Same.symm (natAdd_succ_l k a))

noncomputable def natAdd_assoc (a b : Nat) : (c : Nat) → Same (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c))
  | 0 => Same.refl _
  | Nat.succ k => Same.cong Nat.succ (natAdd_assoc a b k)

noncomputable def natMul_zero_l : (a : Nat) → Same (Nat.mul 0 a) 0
  | 0 => Same.refl 0
  | Nat.succ k => natMul_zero_l k

noncomputable def natMul_succ_l (a : Nat) : (b : Nat) → Same (Nat.mul (Nat.succ a) b) (Nat.add (Nat.mul a b) b)
  | 0 => Same.refl 0
  | Nat.succ k =>
    let ih := natMul_succ_l a k
    let r1 := Same.cong (fun x => Nat.add x (Nat.succ a)) ih
    let r2 := Same.cong Nat.succ (Same.trans (natAdd_assoc (Nat.mul a k) k a)
                (Same.trans (Same.cong (fun x => Nat.add (Nat.mul a k) x) (natAdd_comm k a))
                            (Same.symm (natAdd_assoc (Nat.mul a k) a k))))
    Same.trans r1 r2

noncomputable def natMul_comm (a : Nat) : (b : Nat) → Same (Nat.mul a b) (Nat.mul b a)
  | 0 => Same.symm (natMul_zero_l a)
  | Nat.succ k => Same.trans (Same.cong (fun x => Nat.add x a) (natMul_comm a k)) (Same.symm (natMul_succ_l k a))

noncomputable def natMul_distrib_l (a b : Nat) : (c : Nat) →
    Same (Nat.mul a (Nat.add b c)) (Nat.add (Nat.mul a b) (Nat.mul a c))
  | 0 => Same.refl _
  | Nat.succ k =>
    let ih := natMul_distrib_l a b k
    Same.trans (Same.cong (fun x => Nat.add x a) ih) (natAdd_assoc (Nat.mul a b) (Nat.mul a k) a)

noncomputable def natMul_distrib_r (a b c : Nat) :
    Same (Nat.mul (Nat.add a b) c) (Nat.add (Nat.mul a c) (Nat.mul b c)) :=
  Same.trans (natMul_comm (Nat.add a b) c)
    (Same.trans (natMul_distrib_l c a b)
      (Same.cong2 Nat.add (natMul_comm c a) (natMul_comm c b)))

noncomputable def natMul_assoc (a b : Nat) : (c : Nat) → Same (Nat.mul (Nat.mul a b) c) (Nat.mul a (Nat.mul b c))
  | 0 => Same.refl 0
  | Nat.succ k =>
    let ih := natMul_assoc a b k
    Same.trans (Same.cong (fun x => Nat.add x (Nat.mul a b)) ih) (Same.symm (natMul_distrib_l a (Nat.mul b k) b))

noncomputable def natMul_one_l (a : Nat) : Same (Nat.mul 1 a) a :=
  Same.trans (natMul_succ_l 0 a) (Same.trans (Same.cong (fun x => Nat.add x a) (natMul_zero_l a)) (natAdd_zero_l a))

noncomputable def natMul_one_r (a : Nat) : Same (Nat.mul a 1) a :=
  natAdd_zero_l a

noncomputable def sub_succ_succ (a : Nat) : (b : Nat) → Same (Nat.sub (Nat.succ a) (Nat.succ b)) (Nat.sub a b)
  | 0 => Same.refl a
  | Nat.succ b => Same.cong Nat.pred (sub_succ_succ a b)

noncomputable def zero_sub : (n : Nat) → Same (Nat.sub 0 n) 0
  | 0 => Same.refl 0
  | Nat.succ k => Same.cong Nat.pred (zero_sub k)

/-- GMP-fast signed difference `m - n` in O(1) Lean kernel `Nat.sub` ops. -/
def subSigned (m n : Nat) : Signed :=
  match Nat.sub n m with
  | 0          => Signed.pos (Nat.sub m n)
  | Nat.succ d => Signed.neg d

/-- GMP-fast signed addition (O(1) kernel `Nat.add`/`Nat.sub`, zero recursion overhead). -/
def Signed.plus : Signed → Signed → Signed
  | Signed.pos m, Signed.pos n => Signed.pos (Nat.add m n)
  | Signed.neg j, Signed.neg k => Signed.neg (Nat.add (Nat.succ j) k)
  | Signed.pos m, Signed.neg k => subSigned m (Nat.succ k)
  | Signed.neg j, Signed.pos n => subSigned n (Nat.succ j)

def Signed.sub (a b : Signed) : Signed := Signed.plus a (Signed.flip b)

def Signed.mul : Signed → Signed → Signed
  | Signed.pos m, Signed.pos n => Signed.pos (Nat.mul m n)
  | Signed.neg j, Signed.neg k => Signed.pos (Nat.mul (Nat.succ j) (Nat.succ k))
  | Signed.pos m, Signed.neg k =>
    match Nat.mul m (Nat.succ k) with
    | 0 => Signed.pos 0
    | Nat.succ p => Signed.neg p
  | Signed.neg j, Signed.pos n =>
    match Nat.mul (Nat.succ j) n with
    | 0 => Signed.pos 0
    | Nat.succ p => Signed.neg p

def Signed.eval : State → Signed
  | State.empty    => Signed.pos 0
  | State.unit     => Signed.pos 1
  | State.flip a   => Signed.flip (Signed.eval a)
  | State.join a b => Signed.plus (Signed.eval a) (Signed.eval b)

/-- Scale any state by a nonnegative count in balanced binary depth (`≤ 2 * log₂ n`). -/
def repeatStateBinAux : Nat → Nat → State → State
  | 0, _, _ => State.empty
  | Nat.succ fuel, n, a =>
    match n with
    | 0 => State.empty
    | 1 => a
    | _ =>
      let half := repeatStateBinAux fuel (Nat.div n 2) a
      let dbl  := State.join half half
      match Nat.mod n 2 with
      | 0 => dbl
      | _ => State.join dbl a

def repeatStateBin (n : Nat) (a : State) : State :=
  repeatStateBinAux n n a

abbrev repeatState (n : Nat) (a : State) : State :=
  repeatStateBin n a

def scaleState : Signed → State → State
  | Signed.pos n, a => repeatStateBin n a
  | Signed.neg k, a => State.flip (repeatStateBin (Nat.succ k) a)

def stateMul (a b : State) : State :=
  scaleState (Signed.eval a) b

noncomputable def add_pos_red (m : Nat) : (n : Nat) →
    Reduces (State.join (posUnits m) (posUnits n)) (posUnits (Nat.add m n))
  | 0 => step1 (Step.drop_right (posUnits m))
  | Nat.succ k =>
    let r1 := step1 (Step.assoc_rl (posUnits m) (posUnits k) State.unit)
    let r2 := liftLeft State.unit (add_pos_red m k)
    chain r1 r2

noncomputable def add_neg_red (j : Nat) : (k : Nat) →
    Reduces (State.join (negUnits (Nat.succ j)) (negUnits (Nat.succ k)))
            (negUnits (Nat.succ (Nat.add (Nat.succ j) k)))
  | 0 =>
    liftRight (negUnits (Nat.succ j)) (step1 (Step.drop_left (State.flip State.unit)))
  | Nat.succ k' =>
    let r1 := step1 (Step.assoc_rl (negUnits (Nat.succ j)) (negUnits (Nat.succ k')) (State.flip State.unit))
    let r2 := liftLeft (State.flip State.unit) (add_neg_red j k')
    chain r1 r2

noncomputable def subSigned_succ_eq (m n : Nat) :
    Same (subSigned (Nat.succ m) (Nat.succ n)) (subSigned m n) :=
  let h1 := sub_succ_succ n m
  let h2 := sub_succ_succ m n
  Same.subst (fun x => Same (match x with | 0 => Signed.pos (Nat.sub (Nat.succ m) (Nat.succ n)) | Nat.succ d => Signed.neg d)
                            (subSigned m n))
    (Same.symm h1)
    (Same.subst (fun y => Same (match Nat.sub n m with | 0 => Signed.pos y | Nat.succ d => Signed.neg d)
                               (subSigned m n))
      (Same.symm h2)
      (Same.refl (subSigned m n)))

noncomputable def cancelTopUnit (a b : State) :
    Reduces (State.join (State.join a State.unit) (State.join b (State.flip State.unit)))
            (State.join a b) :=
  let r1 := step1 (Step.assoc_lr a State.unit (State.join b (State.flip State.unit)))
  let r2 := liftRight a (step1 (Step.assoc_rl State.unit b (State.flip State.unit)))
  let r3 := liftRight a (liftLeft (State.flip State.unit) (step1 (Step.swap State.unit b)))
  let r4 := liftRight a (step1 (Step.assoc_lr b State.unit (State.flip State.unit)))
  let r5 := liftRight a (liftRight b (step1 (Step.cancel_right State.unit)))
  let r6 := liftRight a (step1 (Step.drop_right b))
  chain r1 (chain r2 (chain r3 (chain r4 (chain r5 r6))))

noncomputable def subSigned_zero_right (m : Nat) : Same (subSigned m 0) (Signed.pos m) :=
  Same.subst (fun x => Same (match x with | 0 => Signed.pos (Nat.sub m 0) | Nat.succ d => Signed.neg d)
                            (Signed.pos m))
    (Same.symm (zero_sub m))
    (Same.refl (Signed.pos m))

noncomputable def subSigned_red : (m n : Nat) →
    Reduces (State.join (posUnits m) (negUnits n)) (subSigned m n).toUnaryState
  | 0, 0 => step1 (Step.drop_left State.empty)
  | 0, Nat.succ k => step1 (Step.drop_left (negUnits (Nat.succ k)))
  | Nat.succ m, 0 =>
    let base : Reduces (State.join (posUnits (Nat.succ m)) (negUnits 0)) (Signed.pos (Nat.succ m)).toUnaryState :=
      step1 (Step.drop_right (posUnits (Nat.succ m)))
    Same.subst (fun s => Reduces (State.join (posUnits (Nat.succ m)) (negUnits 0)) s.toUnaryState)
      (Same.symm (subSigned_zero_right (Nat.succ m)))
      base
  | Nat.succ m, Nat.succ n =>
    let r1 := cancelTopUnit (posUnits m) (negUnits n)
    let r2 := subSigned_red m n
    Same.subst (fun s => Reduces (State.join (posUnits (Nat.succ m)) (negUnits (Nat.succ n))) s.toUnaryState)
      (Same.symm (subSigned_succ_eq m n))
      (chain r1 r2)

noncomputable def plus_red : (a b : Signed) →
    Reduces (State.join a.toUnaryState b.toUnaryState) (Signed.plus a b).toUnaryState
  | Signed.pos m, Signed.pos n => add_pos_red m n
  | Signed.neg j, Signed.neg k => add_neg_red j k
  | Signed.pos m, Signed.neg k => subSigned_red m (Nat.succ k)
  | Signed.neg j, Signed.pos n =>
    chain (step1 (Step.swap (negUnits (Nat.succ j)) (posUnits n)))
          (subSigned_red n (Nat.succ j))

noncomputable def flip_pos_red : (n : Nat) → Reduces (State.flip (posUnits n)) (negUnits n)
  | 0 => step1 Step.flip_empty
  | Nat.succ k =>
    let r1 := step1 (Step.flip_join (posUnits k) State.unit)
    let r2 := liftRight (State.flip State.unit) (flip_pos_red k)
    let r3 := step1 (Step.swap (State.flip State.unit) (negUnits k))
    chain r1 (chain r2 r3)

noncomputable def flip_neg_red : (n : Nat) → Reduces (State.flip (negUnits n)) (posUnits n)
  | 0 => step1 Step.flip_empty
  | Nat.succ k =>
    let r1 := step1 (Step.flip_join (negUnits k) (State.flip State.unit))
    let r2 := liftLeft (State.flip (negUnits k)) (step1 (Step.flip_flip State.unit))
    let r3 := liftRight State.unit (flip_neg_red k)
    let r4 := step1 (Step.swap State.unit (posUnits k))
    chain r1 (chain r2 (chain r3 r4))

noncomputable def flip_signed_red : (s : Signed) →
    Reduces (State.flip s.toUnaryState) (Signed.flip s).toUnaryState
  | Signed.pos 0 => step1 Step.flip_empty
  | Signed.pos (Nat.succ k) => flip_pos_red (Nat.succ k)
  | Signed.neg k => flip_neg_red (Nat.succ k)

noncomputable def normalize : (s : State) → Reduces s (Signed.eval s).toUnaryState
  | State.empty    => Reduces.done State.empty
  | State.unit     => step1 (Step.pad_left State.unit)
  | State.flip a   => chain (liftFlip (normalize a)) (flip_signed_red (Signed.eval a))
  | State.join a b =>
    chain (liftLeft b (normalize a))
      (chain (liftRight (Signed.eval a).toUnaryState (normalize b))
             (plus_red (Signed.eval a) (Signed.eval b)))

noncomputable def cancelByEval (a b : State) :
    Reduces (State.join a (State.flip b)) (Signed.eval (State.join a (State.flip b))).toUnaryState :=
  normalize (State.join a (State.flip b))

/-! ### Signed Algebra & Interaction-Machine Invariance (Zero Axioms) -/

noncomputable def subSigned_add_cancel (a b : Nat) : (k : Nat) →
    Same (subSigned (Nat.add a k) (Nat.add b k)) (subSigned a b)
  | 0 => Same.refl _
  | Nat.succ k => Same.trans (subSigned_succ_eq (Nat.add a k) (Nat.add b k)) (subSigned_add_cancel a b k)

noncomputable def subSigned_eq_of_cross (a1 a2 b1 b2 : Nat)
    (h : Same (Nat.add a1 b2) (Nat.add b1 a2)) : Same (subSigned a1 a2) (subSigned b1 b2) :=
  let r1 := Same.symm (subSigned_add_cancel a1 a2 b2)
  let r2 := Same.cong (fun x => subSigned x (Nat.add a2 b2)) h
  let r3 := Same.cong (fun y => subSigned (Nat.add b1 a2) y) (natAdd_comm a2 b2)
  let r4 := subSigned_add_cancel b1 b2 a2
  Same.trans r1 (Same.trans r2 (Same.trans r3 r4))

def Signed.posPart : Signed → Nat
  | Signed.pos n => n
  | Signed.neg _ => 0

def Signed.negPart : Signed → Nat
  | Signed.pos _ => 0
  | Signed.neg k => Nat.succ k

noncomputable def signed_eq_subSigned : (s : Signed) → Same s (subSigned s.posPart s.negPart)
  | Signed.pos n => Same.symm (subSigned_zero_right n)
  | Signed.neg _ => Same.refl _

inductive NatDiff (m n : Nat) : Type where
  | ge (k : Nat) (h : Same m (Nat.add n k)) : NatDiff m n
  | lt (k : Nat) (h : Same (Nat.add m (Nat.succ k)) n) : NatDiff m n

noncomputable def natDiff : (m n : Nat) → NatDiff m n
  | m, 0 => NatDiff.ge m (Same.symm (natAdd_zero_l m))
  | 0, Nat.succ k => NatDiff.lt k (natAdd_zero_l (Nat.succ k))
  | Nat.succ m', Nat.succ n' =>
    match natDiff m' n' with
    | NatDiff.ge k h =>
      NatDiff.ge k (Same.trans (Same.cong Nat.succ h) (Same.symm (natAdd_succ_l n' k)))
    | NatDiff.lt k h =>
      NatDiff.lt k (Same.trans (natAdd_succ_l m' (Nat.succ k)) (Same.cong Nat.succ h))

noncomputable def subSigned_of_ge (m n k : Nat) (h : Same m (Nat.add n k)) :
    Same (subSigned m n) (Signed.pos k) :=
  let hCross : Same (Nat.add m 0) (Nat.add k n) := Same.trans h (natAdd_comm n k)
  Same.trans (subSigned_eq_of_cross m n k 0 hCross) (subSigned_zero_right k)

noncomputable def subSigned_of_lt (m n k : Nat) (h : Same (Nat.add m (Nat.succ k)) n) :
    Same (subSigned m n) (Signed.neg k) :=
  let hCross : Same (Nat.add m (Nat.succ k)) (Nat.add 0 n) := Same.trans h (Same.symm (natAdd_zero_l n))
  subSigned_eq_of_cross m n 0 (Nat.succ k) hCross

noncomputable def subSigned_flip (a1 a2 : Nat) :
    Same (Signed.flip (subSigned a1 a2)) (subSigned a2 a1) :=
  match natDiff a1 a2 with
  | NatDiff.ge 0 h =>
    let r1 := Same.cong Signed.flip (subSigned_of_ge a1 a2 0 h)
    let r2 := Same.symm (subSigned_of_ge a2 a1 0 (Same.symm h))
    Same.trans r1 r2
  | NatDiff.ge (Nat.succ k) h =>
    let r1 := Same.cong Signed.flip (subSigned_of_ge a1 a2 (Nat.succ k) h)
    let r2 := Same.symm (subSigned_of_lt a2 a1 k (Same.symm h))
    Same.trans r1 r2
  | NatDiff.lt k h =>
    let r1 := Same.cong Signed.flip (subSigned_of_lt a1 a2 k h)
    let r2 := Same.symm (subSigned_of_ge a2 a1 (Nat.succ k) (Same.symm h))
    Same.trans r1 r2

noncomputable def signedPlus_subSigned_pos (a1 a2 n : Nat) :
    Same (Signed.plus (subSigned a1 a2) (Signed.pos n)) (subSigned (Nat.add a1 n) a2) :=
  match natDiff a1 a2 with
  | NatDiff.ge k h =>
    let r1 := Same.cong (fun x => Signed.plus x (Signed.pos n)) (subSigned_of_ge a1 a2 k h)
    let hEq : Same (Nat.add a1 n) (Nat.add a2 (Nat.add k n)) :=
      Same.trans (Same.cong (fun x => Nat.add x n) h) (natAdd_assoc a2 k n)
    let r2 := Same.symm (subSigned_of_ge (Nat.add a1 n) a2 (Nat.add k n) hEq)
    Same.trans r1 r2
  | NatDiff.lt k h =>
    let r1 := Same.cong (fun x => Signed.plus x (Signed.pos n)) (subSigned_of_lt a1 a2 k h)
    let hCross : Same (Nat.add n a2) (Nat.add (Nat.add a1 n) (Nat.succ k)) :=
      Same.trans (Same.cong (Nat.add n) (Same.symm h))
        (Same.trans (Same.symm (natAdd_assoc n a1 (Nat.succ k)))
                    (Same.cong (fun x => Nat.add x (Nat.succ k)) (natAdd_comm n a1)))
    let r2 := subSigned_eq_of_cross n (Nat.succ k) (Nat.add a1 n) a2 hCross
    Same.trans r1 r2

noncomputable def signedPlus_subSigned_neg (a1 a2 j : Nat) :
    Same (Signed.plus (subSigned a1 a2) (Signed.neg j)) (subSigned a1 (Nat.add a2 (Nat.succ j))) :=
  match natDiff a1 a2 with
  | NatDiff.ge k h =>
    let r1 := Same.cong (fun x => Signed.plus x (Signed.neg j)) (subSigned_of_ge a1 a2 k h)
    let hCross : Same (Nat.add k (Nat.add a2 (Nat.succ j))) (Nat.add a1 (Nat.succ j)) :=
      Same.trans (Same.symm (natAdd_assoc k a2 (Nat.succ j)))
        (Same.cong (fun x => Nat.add x (Nat.succ j)) (Same.trans (natAdd_comm k a2) (Same.symm h)))
    let r2 := subSigned_eq_of_cross k (Nat.succ j) a1 (Nat.add a2 (Nat.succ j)) hCross
    Same.trans r1 r2
  | NatDiff.lt k h =>
    let r1 := Same.cong (fun x => Signed.plus x (Signed.neg j)) (subSigned_of_lt a1 a2 k h)
    let hCross : Same (Nat.add 0 (Nat.add a2 (Nat.succ j))) (Nat.add a1 (Nat.succ (Nat.add (Nat.succ k) j))) :=
      Same.trans (natAdd_zero_l (Nat.add a2 (Nat.succ j)))
        (Same.trans (Same.cong (fun x => Nat.add x (Nat.succ j)) (Same.symm h))
                    (natAdd_assoc a1 (Nat.succ k) (Nat.succ j)))
    let r2 := subSigned_eq_of_cross 0 (Nat.succ (Nat.add (Nat.succ k) j)) a1 (Nat.add a2 (Nat.succ j)) hCross
    Same.trans r1 r2

noncomputable def signedPlus_subSigned (a1 a2 b1 b2 : Nat) :
    Same (Signed.plus (subSigned a1 a2) (subSigned b1 b2)) (subSigned (Nat.add a1 b1) (Nat.add a2 b2)) :=
  match natDiff b1 b2 with
  | NatDiff.ge k h =>
    let r1 := Same.cong (Signed.plus (subSigned a1 a2)) (subSigned_of_ge b1 b2 k h)
    let r2 := signedPlus_subSigned_pos a1 a2 k
    let hCross : Same (Nat.add (Nat.add a1 k) (Nat.add a2 b2)) (Nat.add (Nat.add a1 b1) a2) :=
      let p1 := natAdd_assoc a1 k (Nat.add a2 b2)
      let p2 := Same.cong (Nat.add a1) (Same.trans (natAdd_comm k (Nat.add a2 b2)) (Same.trans (natAdd_assoc a2 b2 k) (Same.cong (Nat.add a2) (Same.symm h))))
      let p3 := Same.cong (Nat.add a1) (natAdd_comm a2 b1)
      let p4 := Same.symm (natAdd_assoc a1 b1 a2)
      Same.trans p1 (Same.trans p2 (Same.trans p3 p4))
    Same.trans r1 (Same.trans r2 (subSigned_eq_of_cross (Nat.add a1 k) a2 (Nat.add a1 b1) (Nat.add a2 b2) hCross))
  | NatDiff.lt k h =>
    let r1 := Same.cong (Signed.plus (subSigned a1 a2)) (subSigned_of_lt b1 b2 k h)
    let r2 := signedPlus_subSigned_neg a1 a2 k
    let hCross : Same (Nat.add a1 (Nat.add a2 b2)) (Nat.add (Nat.add a1 b1) (Nat.add a2 (Nat.succ k))) :=
      let p1 := Same.cong (fun x => Nat.add a1 (Nat.add a2 x)) (Same.symm h)
      let p2 := Same.cong (Nat.add a1) (Same.symm (natAdd_assoc a2 b1 (Nat.succ k)))
      let p3 := Same.cong (fun x => Nat.add a1 (Nat.add x (Nat.succ k))) (natAdd_comm a2 b1)
      let p4 := Same.symm (natAdd_assoc a1 (Nat.add b1 a2) (Nat.succ k))
      let p5 := Same.cong (fun x => Nat.add x (Nat.succ k)) (Same.symm (natAdd_assoc a1 b1 a2))
      let p6 := natAdd_assoc (Nat.add a1 b1) a2 (Nat.succ k)
      Same.trans p1 (Same.trans p2 (Same.trans p3 (Same.trans p4 (Same.trans p5 p6))))
    Same.trans r1 (Same.trans r2 (subSigned_eq_of_cross a1 (Nat.add a2 (Nat.succ k)) (Nat.add a1 b1) (Nat.add a2 b2) hCross))

noncomputable def signedPlus_pos_l (a : Signed) : Same (Signed.plus (Signed.pos 0) a) a :=
  let ha := signed_eq_subSigned a
  let r1 := Same.cong (Signed.plus (subSigned 0 0)) ha
  let r2 := signedPlus_subSigned 0 0 a.posPart a.negPart
  let r3 := Same.cong2 subSigned (natAdd_zero_l a.posPart) (natAdd_zero_l a.negPart)
  Same.trans r1 (Same.trans r2 (Same.trans r3 (Same.symm ha)))

noncomputable def signedPlus_pos_r (a : Signed) : Same (Signed.plus a (Signed.pos 0)) a :=
  let ha := signed_eq_subSigned a
  let r1 := Same.cong (fun x => Signed.plus x (subSigned 0 0)) ha
  let r2 := signedPlus_subSigned a.posPart a.negPart 0 0
  Same.trans r1 (Same.trans r2 (Same.symm ha))

noncomputable def signedFlip_flip (a : Signed) : Same (Signed.flip (Signed.flip a)) a :=
  let ha := signed_eq_subSigned a
  let r1 := Same.cong (fun x => Signed.flip (Signed.flip x)) ha
  let r2 := Same.cong Signed.flip (subSigned_flip a.posPart a.negPart)
  let r3 := subSigned_flip a.negPart a.posPart
  Same.trans r1 (Same.trans r2 (Same.trans r3 (Same.symm ha)))

noncomputable def signedPlus_comm (a b : Signed) : Same (Signed.plus a b) (Signed.plus b a) :=
  let ha := signed_eq_subSigned a
  let hb := signed_eq_subSigned b
  let r1 := Same.cong2 Signed.plus ha hb
  let r2 := signedPlus_subSigned a.posPart a.negPart b.posPart b.negPart
  let r3 := Same.cong2 subSigned (natAdd_comm a.posPart b.posPart) (natAdd_comm a.negPart b.negPart)
  let r4 := Same.symm (signedPlus_subSigned b.posPart b.negPart a.posPart a.negPart)
  let r5 := Same.symm (Same.cong2 Signed.plus hb ha)
  Same.trans r1 (Same.trans r2 (Same.trans r3 (Same.trans r4 r5)))

noncomputable def signedPlus_assoc (a b c : Signed) :
    Same (Signed.plus (Signed.plus a b) c) (Signed.plus a (Signed.plus b c)) :=
  let ha := signed_eq_subSigned a
  let hb := signed_eq_subSigned b
  let hc := signed_eq_subSigned c
  let lhs1 := Same.cong (fun x => Signed.plus x c) (Same.trans (Same.cong2 Signed.plus ha hb) (signedPlus_subSigned a.posPart a.negPart b.posPart b.negPart))
  let lhs2 := Same.cong (Signed.plus (subSigned (Nat.add a.posPart b.posPart) (Nat.add a.negPart b.negPart))) hc
  let lhs3 := signedPlus_subSigned (Nat.add a.posPart b.posPart) (Nat.add a.negPart b.negPart) c.posPart c.negPart
  let mid := Same.cong2 subSigned (natAdd_assoc a.posPart b.posPart c.posPart) (natAdd_assoc a.negPart b.negPart c.negPart)
  let rhs3 := Same.symm (signedPlus_subSigned a.posPart a.negPart (Nat.add b.posPart c.posPart) (Nat.add b.negPart c.negPart))
  let rhs2 := Same.cong (Signed.plus (subSigned a.posPart a.negPart)) (Same.symm (signedPlus_subSigned b.posPart b.negPart c.posPart c.negPart))
  let rhs1 := Same.symm (Same.cong2 Signed.plus ha (Same.cong2 Signed.plus hb hc))
  Same.trans lhs1 (Same.trans lhs2 (Same.trans lhs3 (Same.trans mid (Same.trans rhs3 (Same.trans rhs2 rhs1)))))

noncomputable def signedFlip_plus (a b : Signed) :
    Same (Signed.flip (Signed.plus a b)) (Signed.plus (Signed.flip b) (Signed.flip a)) :=
  let ha := signed_eq_subSigned a
  let hb := signed_eq_subSigned b
  let lhs1 := Same.cong Signed.flip (Same.trans (Same.cong2 Signed.plus ha hb) (signedPlus_subSigned a.posPart a.negPart b.posPart b.negPart))
  let lhs2 := subSigned_flip (Nat.add a.posPart b.posPart) (Nat.add a.negPart b.negPart)
  let mid := Same.cong2 subSigned (natAdd_comm a.negPart b.negPart) (natAdd_comm a.posPart b.posPart)
  let rhs2 := Same.symm (signedPlus_subSigned b.negPart b.posPart a.negPart a.posPart)
  let rhs1 := Same.symm (Same.cong2 Signed.plus (Same.trans (Same.cong Signed.flip hb) (subSigned_flip b.posPart b.negPart))
                                                (Same.trans (Same.cong Signed.flip ha) (subSigned_flip a.posPart a.negPart)))
  Same.trans lhs1 (Same.trans lhs2 (Same.trans mid (Same.trans rhs2 rhs1)))

noncomputable def signedPlus_cancel_r (a : Signed) : Same (Signed.plus a (Signed.flip a)) (Signed.pos 0) :=
  let ha := signed_eq_subSigned a
  let hfa := Same.trans (Same.cong Signed.flip ha) (subSigned_flip a.posPart a.negPart)
  let r1 := Same.cong2 Signed.plus ha hfa
  let r2 := signedPlus_subSigned a.posPart a.negPart a.negPart a.posPart
  let r3 := subSigned_eq_of_cross (Nat.add a.posPart a.negPart) (Nat.add a.negPart a.posPart) 0 0
              (Same.trans (natAdd_comm a.posPart a.negPart)
                          (Same.symm (natAdd_zero_l (Nat.add a.negPart a.posPart))))
  Same.trans r1 (Same.trans r2 (Same.trans r3 (subSigned_zero_right 0)))

noncomputable def signedPlus_cancel_l (a : Signed) : Same (Signed.plus (Signed.flip a) a) (Signed.pos 0) :=
  Same.trans (signedPlus_comm (Signed.flip a) a) (signedPlus_cancel_r a)

noncomputable def eval_of_step : {a b : State} → Step a b → Same (Signed.eval a) (Signed.eval b)
  | _, _, Step.cancel_right a => signedPlus_cancel_r (Signed.eval a)
  | _, _, Step.cancel_left a  => signedPlus_cancel_l (Signed.eval a)
  | _, _, Step.drop_left a    => signedPlus_pos_l (Signed.eval a)
  | _, _, Step.pad_left a     => Same.symm (signedPlus_pos_l (Signed.eval a))
  | _, _, Step.drop_right a   => signedPlus_pos_r (Signed.eval a)
  | _, _, Step.flip_empty     => Same.refl (Signed.pos 0)
  | _, _, Step.flip_flip a    => signedFlip_flip (Signed.eval a)
  | _, _, Step.flip_join a b  => signedFlip_plus (Signed.eval a) (Signed.eval b)
  | _, _, Step.assoc_lr a b c => signedPlus_assoc (Signed.eval a) (Signed.eval b) (Signed.eval c)
  | _, _, Step.assoc_rl a b c => Same.symm (signedPlus_assoc (Signed.eval a) (Signed.eval b) (Signed.eval c))
  | _, _, Step.swap a b       => signedPlus_comm (Signed.eval a) (Signed.eval b)
  | _, _, Step.cong_left b s  => Same.cong (fun x => Signed.plus x (Signed.eval b)) (eval_of_step s)
  | _, _, Step.cong_right a s => Same.cong (Signed.plus (Signed.eval a)) (eval_of_step s)
  | _, _, Step.cong_flip s    => Same.cong Signed.flip (eval_of_step s)

noncomputable def eval_of_reduces {a b : State} (h : Reduces a b) :
    Same (Signed.eval a) (Signed.eval b) :=
  @Reduces.rec
    (fun x y _ => Same (Signed.eval x) (Signed.eval y))
    (fun x => Same.refl (Signed.eval x))
    (fun s _ ih => Same.trans (eval_of_step s) ih)
    a b h

noncomputable def balanced_of_eval {a b : State}
    (h : Same (Signed.eval (State.join a (State.flip b))) (Signed.pos 0)) : Balanced a b :=
  @Same.rec Signed (Signed.eval (State.join a (State.flip b)))
    (fun s _ => Reduces (State.join a (State.flip b)) s.toUnaryState)
    (cancelByEval a b) (Signed.pos 0) h

noncomputable def balanceOfReduces {a b : State} (h : Reduces a b) : Balanced a b :=
  chain (liftLeft (State.flip b) h) (step1 (Step.cancel_right b))

noncomputable def balanceSymm {a b : State} (h : Balanced a b) : Balanced b a :=
  let hev : Same (Signed.plus (Signed.eval a) (Signed.flip (Signed.eval b))) (Signed.pos 0) :=
    eval_of_reduces h
  let hFlip : Same (Signed.flip (Signed.plus (Signed.eval a) (Signed.flip (Signed.eval b)))) (Signed.pos 0) :=
    Same.cong Signed.flip hev
  let hFlip2 : Same (Signed.plus (Signed.flip (Signed.flip (Signed.eval b))) (Signed.flip (Signed.eval a))) (Signed.pos 0) :=
    Same.trans (Same.symm (signedFlip_plus (Signed.eval a) (Signed.flip (Signed.eval b)))) hFlip
  let hRes : Same (Signed.eval (State.join b (State.flip a))) (Signed.pos 0) :=
    Same.trans (Same.cong (fun x => Signed.plus x (Signed.flip (Signed.eval a))) (Same.symm (signedFlip_flip (Signed.eval b)))) hFlip2
  balanced_of_eval hRes

noncomputable def balanceTrans {a b c : State} (h1 : Balanced a b) (h2 : Balanced b c) : Balanced a c :=
  let hev1 : Same (Signed.plus (Signed.eval a) (Signed.flip (Signed.eval b))) (Signed.pos 0) := eval_of_reduces h1
  let hev2 : Same (Signed.plus (Signed.eval b) (Signed.flip (Signed.eval c))) (Signed.pos 0) := eval_of_reduces h2
  let sum1 := Same.cong2 Signed.plus hev1 hev2
  -- ((ea + -eb) + (eb + -ec)) = 0
  let s1 := signedPlus_assoc (Signed.eval a) (Signed.flip (Signed.eval b)) (Signed.plus (Signed.eval b) (Signed.flip (Signed.eval c)))
  let s2 := Same.cong (Signed.plus (Signed.eval a))
              (Same.symm (signedPlus_assoc (Signed.flip (Signed.eval b)) (Signed.eval b) (Signed.flip (Signed.eval c))))
  let s3 := Same.cong (fun x => Signed.plus (Signed.eval a) (Signed.plus x (Signed.flip (Signed.eval c))))
              (signedPlus_cancel_l (Signed.eval b))
  let s4 := Same.cong (Signed.plus (Signed.eval a)) (signedPlus_pos_l (Signed.flip (Signed.eval c)))
  let hRes := Same.trans (Same.symm s4) (Same.trans (Same.symm s3) (Same.trans (Same.symm s2) (Same.trans (Same.symm s1) sum1)))
  balanced_of_eval hRes

noncomputable def balanceJoin {a1 a2 b1 b2 : State} (h1 : Balanced a1 b1) (h2 : Balanced a2 b2) :
    Balanced (State.join a1 a2) (State.join b1 b2) :=
  let r1 := liftRight (State.join a1 a2) (step1 (Step.flip_join b1 b2))
  let r2 := step1 (Step.assoc_rl (State.join a1 a2) (State.flip b2) (State.flip b1))
  let r3 := liftLeft (State.flip b1) (step1 (Step.assoc_lr a1 a2 (State.flip b2)))
  let r4 := liftLeft (State.flip b1) (liftRight a1 h2)
  let r5 := liftLeft (State.flip b1) (step1 (Step.drop_right a1))
  chain r1 (chain r2 (chain r3 (chain r4 (chain r5 h1))))

noncomputable def balanceFlip {a b : State} (h : Balanced a b) :
    Balanced (State.flip a) (State.flip b) :=
  let r1 := liftRight (State.flip a) (step1 (Step.flip_flip b))
  let r2 := step1 (Step.swap (State.flip a) b)
  chain r1 (chain r2 (balanceSymm h))

/-! ## 2. Balance-Sheet Proofs: Surplus (`≤`, `≥`, `<`, `>`) & Deficit (`≠`, `≰`, `≱`) & Exact Split (`∣`) -/

/-- Proof by Solvency / Surplus (`a ≤ b`): `b` covers `a` with nonnegative reserve `surplus`. -/
structure AtMost (a b : State) : Type where
  surplus : Nat
  witness : Balanced (State.join a (posUnitsBin surplus)) b

abbrev Solvency (a b : State) : Type := AtMost a b
abbrev Surplus (a b : State) : Type := AtMost a b
abbrev AtLeast (a b : State) : Type := AtMost b a

/-- Proof by Strict Surplus (`a < b`): `b` exceeds `a` by `surplus + 1` units. -/
structure LessThan (a b : State) : Type where
  surplus : Nat
  witness : Balanced (State.join a (posUnitsBin (Nat.succ surplus))) b

abbrev StrictSurplus (a b : State) : Type := LessThan a b
abbrev GreaterThan (a b : State) : Type := LessThan b a

/-- Proof by Deficit / Bankruptcy (`a ≰ b`): `a` exceeds `b` by unpayable debt `debt + 1`. -/
abbrev Deficit (a b : State) : Type := LessThan b a
abbrev NotAtLeast (a b : State) : Type := LessThan a b

/-- Constructive Imbalance (`a ≠ b`): either `a < b` (shortfall) or `b < a` (excess). -/
inductive Apart (a b : State) : Type where
  | shortfall (h : LessThan a b) : Apart a b
  | excess    (h : LessThan b a) : Apart a b

/-- Exact Split (`d ∣ n`): `n` pays in exact `$d` bills with ZERO leftover change. -/
structure ExactSplit (d n : State) : Type where
  bills   : Signed
  witness : Balanced (scaleState bills d) n

abbrev Divides (d n : State) : Type := ExactSplit d n

def surplusOf (a b : State) : Nat :=
  match Signed.eval (State.join b (State.flip a)) with
  | Signed.pos n => n
  | Signed.neg _ => 0

def strictSurplusOf (a b : State) : Nat :=
  match Signed.eval (State.join b (State.flip a)) with
  | Signed.pos n =>
    match n with
    | 0 => 0
    | Nat.succ k => k
  | Signed.neg _ => 0

def signedDiv (b a : Signed) : Signed :=
  match b with
  | Signed.pos bn =>
    match a with
    | Signed.pos an => Signed.pos (Nat.div bn an)
    | Signed.neg ak =>
      match Nat.div bn (Nat.succ ak) with
      | 0 => Signed.pos 0
      | Nat.succ q => Signed.neg q
  | Signed.neg bk =>
    match a with
    | Signed.neg ak => Signed.pos (Nat.div (Nat.succ bk) (Nat.succ ak))
    | Signed.pos an =>
      match Nat.div (Nat.succ bk) an with
      | 0 => Signed.pos 0
      | Nat.succ q => Signed.neg q

def quotientOf (d n : State) : Signed :=
  signedDiv (Signed.eval n) (Signed.eval d)

noncomputable def proveAtMost (a b : State) :
    Reduces (State.join (State.join a (posUnitsBin (surplusOf a b))) (State.flip b))
            (Signed.eval (State.join (State.join a (posUnitsBin (surplusOf a b))) (State.flip b))).toUnaryState :=
  normalize _

noncomputable def proveLessThan (a b : State) :
    Reduces (State.join (State.join a (posUnitsBin (Nat.succ (strictSurplusOf a b)))) (State.flip b))
            (Signed.eval (State.join (State.join a (posUnitsBin (Nat.succ (strictSurplusOf a b)))) (State.flip b))).toUnaryState :=
  normalize _

noncomputable def proveExactSplit (d n : State) :
    Reduces (State.join (scaleState (quotientOf d n) d) (State.flip n))
            (Signed.eval (State.join (scaleState (quotientOf d n) d) (State.flip n))).toUnaryState :=
  normalize _

/-! ## 3. 3D / 4D Hurwitz Quaternions (`Spin`) -/

structure Spin : Type where
  w : Signed
  x : Signed
  y : Signed
  z : Signed

def Spin.zero : Spin := ⟨Signed.pos 0, Signed.pos 0, Signed.pos 0, Signed.pos 0⟩
def Spin.one  : Spin := ⟨Signed.pos 1, Signed.pos 0, Signed.pos 0, Signed.pos 0⟩
def Spin.scalar (n : Signed) : Spin := ⟨n, Signed.pos 0, Signed.pos 0, Signed.pos 0⟩
def Spin.axisI : Spin := ⟨Signed.pos 0, Signed.pos 1, Signed.pos 0, Signed.pos 0⟩
def Spin.axisJ : Spin := ⟨Signed.pos 0, Signed.pos 0, Signed.pos 1, Signed.pos 0⟩
def Spin.axisK : Spin := ⟨Signed.pos 0, Signed.pos 0, Signed.pos 0, Signed.pos 1⟩

def Spin.add (a b : Spin) : Spin :=
  ⟨Signed.plus a.w b.w, Signed.plus a.x b.x, Signed.plus a.y b.y, Signed.plus a.z b.z⟩

def Spin.neg (a : Spin) : Spin :=
  ⟨Signed.flip a.w, Signed.flip a.x, Signed.flip a.y, Signed.flip a.z⟩

def Spin.sub (a b : Spin) : Spin :=
  Spin.add a (Spin.neg b)

def Spin.conj (a : Spin) : Spin :=
  ⟨a.w, Signed.flip a.x, Signed.flip a.y, Signed.flip a.z⟩

def Spin.mul (a b : Spin) : Spin :=
  { w := Signed.sub (Signed.sub (Signed.sub (Signed.mul a.w b.w) (Signed.mul a.x b.x))
                                (Signed.mul a.y b.y))
                    (Signed.mul a.z b.z)
    x := Signed.sub (Signed.plus (Signed.plus (Signed.mul a.w b.x) (Signed.mul a.x b.w))
                                 (Signed.mul a.y b.z))
                    (Signed.mul a.z b.y)
    y := Signed.plus (Signed.plus (Signed.sub (Signed.mul a.w b.y) (Signed.mul a.x b.z))
                                  (Signed.mul a.y b.w))
                     (Signed.mul a.z b.x)
    z := Signed.plus (Signed.sub (Signed.plus (Signed.mul a.w b.z) (Signed.mul a.x b.y))
                                 (Signed.mul a.y b.x))
                     (Signed.mul a.z b.w) }

def Spin.norm2Signed (a : Spin) : Signed :=
  Signed.plus (Signed.plus (Signed.plus (Signed.mul a.w a.w) (Signed.mul a.x a.x))
                           (Signed.mul a.y a.y))
              (Signed.mul a.z a.z)

def Spin.norm2 (a : Spin) : State :=
  (Spin.norm2Signed a).toState

structure SpinBalanced (a b : Spin) : Type where
  bw  : Balanced a.w.toState b.w.toState
  bx  : Balanced a.x.toState b.x.toState
  by_ : Balanced a.y.toState b.y.toState
  bz  : Balanced a.z.toState b.z.toState

inductive SpinApart (a b : Spin) : Type where
  | dw (h : Apart a.w.toState b.w.toState) : SpinApart a b
  | dx (h : Apart a.x.toState b.x.toState) : SpinApart a b
  | dy (h : Apart a.y.toState b.y.toState) : SpinApart a b
  | dz (h : Apart a.z.toState b.z.toState) : SpinApart a b

noncomputable def spinSelf (a : Spin) : SpinBalanced a a :=
  ⟨balanceSelf _, balanceSelf _, balanceSelf _, balanceSelf _⟩

/-! ## 4. Symbolic Zero-Axiom Laws (`[]` Axioms, Flat 2-Level Matches) -/

noncomputable def addComm (a b : State) : Balanced (State.join a b) (State.join b a) :=
  balanceOfReduces (step1 (Step.swap a b))

noncomputable def addAssoc (a b c : State) :
    Balanced (State.join (State.join a b) c) (State.join a (State.join b c)) :=
  balanceOfReduces (step1 (Step.assoc_lr a b c))

noncomputable def cancelOpposite (a : State) : Balanced (State.join a (State.flip a)) State.empty :=
  balanceOfReduces (step1 (Step.cancel_right a))

noncomputable def noFreeLunch (inflow outflow : State) (h : Balanced inflow outflow) :
    Balanced (State.join inflow (State.flip outflow)) State.empty :=
  let r1 := step1 (Step.flip_empty)
  let r2 := liftRight (State.join inflow (State.flip outflow)) r1
  let r3 := step1 (Step.drop_right (State.join inflow (State.flip outflow)))
  chain r2 (chain r3 h)

-- Verified zero-axiom `Signed` polynomial normalizer (`SPoly`) for `Spin` laws

noncomputable def subSigned_zero_left : (n : Nat) →
    Same (match n with | 0 => Signed.pos 0 | Nat.succ p => Signed.neg p) (subSigned 0 n)
  | 0 => Same.symm (subSigned_zero_right 0)
  | Nat.succ _ => Same.refl _

noncomputable def signedMul_subSigned_pos (a1 a2 n : Nat) :
    Same (Signed.mul (subSigned a1 a2) (Signed.pos n)) (subSigned (Nat.mul a1 n) (Nat.mul a2 n)) :=
  match natDiff a1 a2 with
  | NatDiff.ge k h =>
    Same.trans (Same.cong (fun x => Signed.mul x (Signed.pos n)) (subSigned_of_ge a1 a2 k h))
      (Same.symm (subSigned_of_ge (Nat.mul a1 n) (Nat.mul a2 n) (Nat.mul k n)
        (Same.trans (Same.cong (fun x => Nat.mul x n) h) (natMul_distrib_r a2 k n))))
  | NatDiff.lt k h =>
    let r1 := Same.cong (fun x => Signed.mul x (Signed.pos n)) (subSigned_of_lt a1 a2 k h)
    let r2 := subSigned_zero_left (Nat.mul (Nat.succ k) n)
    let hCross := Same.trans (natAdd_zero_l (Nat.mul a2 n))
                    (Same.trans (Same.cong (fun x => Nat.mul x n) (Same.symm h)) (natMul_distrib_r a1 (Nat.succ k) n))
    Same.trans r1 (Same.trans r2 (subSigned_eq_of_cross 0 (Nat.mul (Nat.succ k) n) (Nat.mul a1 n) (Nat.mul a2 n) hCross))

noncomputable def signedMul_subSigned_neg (a1 a2 j : Nat) :
    Same (Signed.mul (subSigned a1 a2) (Signed.neg j))
         (subSigned (Nat.mul a2 (Nat.succ j)) (Nat.mul a1 (Nat.succ j))) :=
  match natDiff a1 a2 with
  | NatDiff.ge k h =>
    let r1 := Same.cong (fun x => Signed.mul x (Signed.neg j)) (subSigned_of_ge a1 a2 k h)
    let r2 := subSigned_zero_left (Nat.mul k (Nat.succ j))
    let hCross := Same.trans (natAdd_zero_l (Nat.mul a1 (Nat.succ j)))
                    (Same.trans (Same.cong (fun x => Nat.mul x (Nat.succ j)) h) (natMul_distrib_r a2 k (Nat.succ j)))
    Same.trans r1 (Same.trans r2 (subSigned_eq_of_cross 0 (Nat.mul k (Nat.succ j)) (Nat.mul a2 (Nat.succ j)) (Nat.mul a1 (Nat.succ j)) hCross))
  | NatDiff.lt k h =>
    Same.trans (Same.cong (fun x => Signed.mul x (Signed.neg j)) (subSigned_of_lt a1 a2 k h))
      (Same.symm (subSigned_of_ge (Nat.mul a2 (Nat.succ j)) (Nat.mul a1 (Nat.succ j)) (Nat.mul (Nat.succ k) (Nat.succ j))
        (Same.trans (Same.cong (fun x => Nat.mul x (Nat.succ j)) (Same.symm h)) (natMul_distrib_r a1 (Nat.succ k) (Nat.succ j)))))

noncomputable def signedMul_subSigned (a1 a2 b1 b2 : Nat) :
    Same (Signed.mul (subSigned a1 a2) (subSigned b1 b2))
         (subSigned (Nat.add (Nat.mul a1 b1) (Nat.mul a2 b2))
                    (Nat.add (Nat.mul a1 b2) (Nat.mul a2 b1))) :=
  match natDiff b1 b2 with
  | NatDiff.ge k h =>
    let r1 := Same.cong (Signed.mul (subSigned a1 a2)) (subSigned_of_ge b1 b2 k h)
    let r2 := signedMul_subSigned_pos a1 a2 k
    let hb1 := Same.trans (Same.cong (Nat.mul a1) h) (natMul_distrib_l a1 b2 k)
    let hb2 := Same.trans (Same.cong (Nat.mul a2) h) (natMul_distrib_l a2 b2 k)
    let lhs := Same.cong (fun x => Nat.add (Nat.mul a1 k) (Nat.add (Nat.mul a1 b2) x)) hb2
    let l1 := Same.cong (Nat.add (Nat.mul a1 k)) (Same.symm (natAdd_assoc (Nat.mul a1 b2) (Nat.mul a2 b2) (Nat.mul a2 k)))
    let l2 := Same.symm (natAdd_assoc (Nat.mul a1 k) (Nat.add (Nat.mul a1 b2) (Nat.mul a2 b2)) (Nat.mul a2 k))
    let l3 := Same.cong (fun x => Nat.add x (Nat.mul a2 k))
                (Same.trans (natAdd_comm (Nat.mul a1 k) (Nat.add (Nat.mul a1 b2) (Nat.mul a2 b2)))
                  (Same.trans (natAdd_assoc (Nat.mul a1 b2) (Nat.mul a2 b2) (Nat.mul a1 k))
                    (Same.trans (Same.cong (Nat.add (Nat.mul a1 b2)) (natAdd_comm (Nat.mul a2 b2) (Nat.mul a1 k)))
                      (Same.trans (Same.symm (natAdd_assoc (Nat.mul a1 b2) (Nat.mul a1 k) (Nat.mul a2 b2)))
                                  (Same.cong (fun y => Nat.add y (Nat.mul a2 b2)) (Same.symm hb1))))))
    let hCross := Same.trans lhs (Same.trans l1 (Same.trans l2 l3))
    Same.trans r1 (Same.trans r2 (subSigned_eq_of_cross (Nat.mul a1 k) (Nat.mul a2 k)
                                  (Nat.add (Nat.mul a1 b1) (Nat.mul a2 b2))
                                  (Nat.add (Nat.mul a1 b2) (Nat.mul a2 b1)) hCross))
  | NatDiff.lt k h =>
    let r1 := Same.cong (Signed.mul (subSigned a1 a2)) (subSigned_of_lt b1 b2 k h)
    let r2 := signedMul_subSigned_neg a1 a2 k
    let sk := Nat.succ k
    let hb1 := Same.trans (Same.cong (Nat.mul a1) (Same.symm h)) (natMul_distrib_l a1 b1 sk)
    let hb2 := Same.trans (Same.cong (Nat.mul a2) (Same.symm h)) (natMul_distrib_l a2 b1 sk)
    let lhs := Same.cong (fun x => Nat.add (Nat.mul a2 sk) (Nat.add x (Nat.mul a2 b1))) hb1
    let l1 := Same.cong (Nat.add (Nat.mul a2 sk))
                (Same.trans (natAdd_assoc (Nat.mul a1 b1) (Nat.mul a1 sk) (Nat.mul a2 b1))
                  (Same.cong (Nat.add (Nat.mul a1 b1)) (natAdd_comm (Nat.mul a1 sk) (Nat.mul a2 b1))))
    let l2 := Same.cong (Nat.add (Nat.mul a2 sk)) (Same.symm (natAdd_assoc (Nat.mul a1 b1) (Nat.mul a2 b1) (Nat.mul a1 sk)))
    let l3 := Same.symm (natAdd_assoc (Nat.mul a2 sk) (Nat.add (Nat.mul a1 b1) (Nat.mul a2 b1)) (Nat.mul a1 sk))
    let l4 := Same.cong (fun x => Nat.add x (Nat.mul a1 sk))
                (Same.trans (natAdd_comm (Nat.mul a2 sk) (Nat.add (Nat.mul a1 b1) (Nat.mul a2 b1)))
                  (Same.trans (natAdd_assoc (Nat.mul a1 b1) (Nat.mul a2 b1) (Nat.mul a2 sk))
                              (Same.cong (Nat.add (Nat.mul a1 b1)) (Same.symm hb2))))
    let hCross := Same.trans lhs (Same.trans l1 (Same.trans l2 (Same.trans l3 l4)))
    Same.trans r1 (Same.trans r2 (subSigned_eq_of_cross (Nat.mul a2 (Nat.succ k)) (Nat.mul a1 (Nat.succ k))
                                  (Nat.add (Nat.mul a1 b1) (Nat.mul a2 b2))
                                  (Nat.add (Nat.mul a1 b2) (Nat.mul a2 b1)) hCross))

noncomputable def signedMul_zero_l (a : Signed) : Same (Signed.mul (Signed.pos 0) a) (Signed.pos 0) :=
  let ha := signed_eq_subSigned a
  let r1 := Same.cong (Signed.mul (subSigned 0 0)) ha
  let r2 := signedMul_subSigned 0 0 a.posPart a.negPart
  let r3 := Same.cong2 subSigned (Same.cong2 Nat.add (natMul_zero_l a.posPart) (natMul_zero_l a.negPart))
                                 (Same.cong2 Nat.add (natMul_zero_l a.negPart) (natMul_zero_l a.posPart))
  Same.trans r1 (Same.trans r2 (Same.trans r3 (subSigned_zero_right 0)))

noncomputable def signedMul_one_l (a : Signed) : Same (Signed.mul (Signed.pos 1) a) a :=
  let ha := signed_eq_subSigned a
  let r1 := Same.cong (Signed.mul (subSigned 1 0)) ha
  let r2 := signedMul_subSigned 1 0 a.posPart a.negPart
  let r3 := Same.cong2 subSigned (Same.cong2 Nat.add (natMul_one_l a.posPart) (natMul_zero_l a.negPart))
                                 (Same.cong2 Nat.add (natMul_one_l a.negPart) (natMul_zero_l a.posPart))
  Same.trans r1 (Same.trans r2 (Same.trans r3 (Same.symm ha)))

noncomputable def signedMul_comm (a b : Signed) : Same (Signed.mul a b) (Signed.mul b a) :=
  let ha := signed_eq_subSigned a
  let hb := signed_eq_subSigned b
  let r1 := Same.cong2 Signed.mul ha hb
  let r2 := signedMul_subSigned a.posPart a.negPart b.posPart b.negPart
  let mid := Same.cong2 subSigned
    (Same.cong2 Nat.add (natMul_comm a.posPart b.posPart) (natMul_comm a.negPart b.negPart))
    (Same.trans (natAdd_comm (Nat.mul a.posPart b.negPart) (Nat.mul a.negPart b.posPart))
                (Same.cong2 Nat.add (natMul_comm a.negPart b.posPart) (natMul_comm a.posPart b.negPart)))
  let r3 := Same.symm (signedMul_subSigned b.posPart b.negPart a.posPart a.negPart)
  let r4 := Same.symm (Same.cong2 Signed.mul hb ha)
  Same.trans r1 (Same.trans r2 (Same.trans mid (Same.trans r3 r4)))

noncomputable def signedMul_distrib_r (a b c : Signed) :
    Same (Signed.mul (Signed.plus a b) c) (Signed.plus (Signed.mul a c) (Signed.mul b c)) :=
  let ha := signed_eq_subSigned a
  let hb := signed_eq_subSigned b
  let hc := signed_eq_subSigned c
  let p1 := Same.trans (Same.cong (fun x => Signed.mul x c) (Same.trans (Same.cong2 Signed.plus ha hb) (signedPlus_subSigned a.posPart a.negPart b.posPart b.negPart)))
              (Same.trans (Same.cong (Signed.mul (subSigned (Nat.add a.posPart b.posPart) (Nat.add a.negPart b.negPart))) hc)
                          (signedMul_subSigned (Nat.add a.posPart b.posPart) (Nat.add a.negPart b.negPart) c.posPart c.negPart))
  let q1 := Same.trans (Same.cong2 Signed.plus
                          (Same.trans (Same.cong2 Signed.mul ha hc) (signedMul_subSigned a.posPart a.negPart c.posPart c.negPart))
                          (Same.trans (Same.cong2 Signed.mul hb hc) (signedMul_subSigned b.posPart b.negPart c.posPart c.negPart)))
              (signedPlus_subSigned
                (Nat.add (Nat.mul a.posPart c.posPart) (Nat.mul a.negPart c.negPart))
                (Nat.add (Nat.mul a.posPart c.negPart) (Nat.mul a.negPart c.posPart))
                (Nat.add (Nat.mul b.posPart c.posPart) (Nat.mul b.negPart c.negPart))
                (Nat.add (Nat.mul b.posPart c.negPart) (Nat.mul b.negPart c.posPart)))
  let d1 := Same.cong2 Nat.add (natMul_distrib_r a.posPart b.posPart c.posPart) (natMul_distrib_r a.negPart b.negPart c.negPart)
  let d2 := Same.cong2 Nat.add (natMul_distrib_r a.posPart b.posPart c.negPart) (natMul_distrib_r a.negPart b.negPart c.posPart)
  let swap4 (w x y z : Nat) : Same (Nat.add (Nat.add w x) (Nat.add y z)) (Nat.add (Nat.add w y) (Nat.add x z)) :=
    Same.trans (natAdd_assoc w x (Nat.add y z))
      (Same.trans (Same.cong (Nat.add w) (Same.symm (natAdd_assoc x y z)))
        (Same.trans (Same.cong (fun t => Nat.add w (Nat.add t z)) (natAdd_comm x y))
          (Same.trans (Same.cong (Nat.add w) (natAdd_assoc y x z))
                      (Same.symm (natAdd_assoc w y (Nat.add x z))))))
  let mid := Same.cong2 subSigned
    (Same.trans d1 (swap4 (Nat.mul a.posPart c.posPart) (Nat.mul b.posPart c.posPart) (Nat.mul a.negPart c.negPart) (Nat.mul b.negPart c.negPart)))
    (Same.trans d2 (swap4 (Nat.mul a.posPart c.negPart) (Nat.mul b.posPart c.negPart) (Nat.mul a.negPart c.posPart) (Nat.mul b.negPart c.posPart)))
  Same.trans p1 (Same.trans mid (Same.symm q1))

noncomputable def signedMul_distrib_l (a b c : Signed) :
    Same (Signed.mul a (Signed.plus b c)) (Signed.plus (Signed.mul a b) (Signed.mul a c)) :=
  Same.trans (signedMul_comm a (Signed.plus b c))
    (Same.trans (signedMul_distrib_r b c a)
      (Same.cong2 Signed.plus (signedMul_comm b a) (signedMul_comm c a)))

noncomputable def signedMul_assoc (a b c : Signed) :
    Same (Signed.mul (Signed.mul a b) c) (Signed.mul a (Signed.mul b c)) :=
  let ha := signed_eq_subSigned a
  let hb := signed_eq_subSigned b
  let hc := signed_eq_subSigned c
  let p1 := Same.trans (Same.cong (fun x => Signed.mul x c) (Same.trans (Same.cong2 Signed.mul ha hb) (signedMul_subSigned a.posPart a.negPart b.posPart b.negPart)))
              (Same.trans (Same.cong (Signed.mul (subSigned (Nat.add (Nat.mul a.posPart b.posPart) (Nat.mul a.negPart b.negPart))
                                                             (Nat.add (Nat.mul a.posPart b.negPart) (Nat.mul a.negPart b.posPart)))) hc)
                          (signedMul_subSigned
                            (Nat.add (Nat.mul a.posPart b.posPart) (Nat.mul a.negPart b.negPart))
                            (Nat.add (Nat.mul a.posPart b.negPart) (Nat.mul a.negPart b.posPart))
                            c.posPart c.negPart))
  let q1 := Same.trans (Same.cong (Signed.mul a) (Same.trans (Same.cong2 Signed.mul hb hc) (signedMul_subSigned b.posPart b.negPart c.posPart c.negPart)))
              (Same.trans (Same.cong (fun x => Signed.mul x (subSigned (Nat.add (Nat.mul b.posPart c.posPart) (Nat.mul b.negPart c.negPart))
                                                                       (Nat.add (Nat.mul b.posPart c.negPart) (Nat.mul b.negPart c.posPart)))) ha)
                          (signedMul_subSigned a.posPart a.negPart
                            (Nat.add (Nat.mul b.posPart c.posPart) (Nat.mul b.negPart c.negPart))
                            (Nat.add (Nat.mul b.posPart c.negPart) (Nat.mul b.negPart c.posPart))))
  let dr := natMul_distrib_r
  let dl := natMul_distrib_l
  let ma := natMul_assoc
  let ap := a.posPart; let an := a.negPart
  let bp := b.posPart; let bn := b.negPart
  let cp := c.posPart; let cn := c.negPart
  let l1 := Same.cong2 Nat.add
    (Same.trans (dr (Nat.mul ap bp) (Nat.mul an bn) cp) (Same.cong2 Nat.add (ma ap bp cp) (ma an bn cp)))
    (Same.trans (dr (Nat.mul ap bn) (Nat.mul an bp) cn) (Same.cong2 Nat.add (ma ap bn cn) (ma an bp cn)))
  let r1 := Same.cong2 Nat.add
    (dl ap (Nat.mul bp cp) (Nat.mul bn cn))
    (dl an (Nat.mul bp cn) (Nat.mul bn cp))
  let l2 := Same.cong2 Nat.add
    (Same.trans (dr (Nat.mul ap bp) (Nat.mul an bn) cn) (Same.cong2 Nat.add (ma ap bp cn) (ma an bn cn)))
    (Same.trans (dr (Nat.mul ap bn) (Nat.mul an bp) cp) (Same.cong2 Nat.add (ma ap bn cp) (ma an bp cp)))
  let r2 := Same.cong2 Nat.add
    (dl ap (Nat.mul bp cn) (Nat.mul bn cp))
    (dl an (Nat.mul bp cp) (Nat.mul bn cn))
  let rearr (t1 t2 t3 t4 : Nat) : Same (Nat.add (Nat.add t1 t2) (Nat.add t3 t4)) (Nat.add (Nat.add t1 t3) (Nat.add t2 t4)) :=
    Same.trans (natAdd_assoc t1 t2 (Nat.add t3 t4))
      (Same.trans (Same.cong (Nat.add t1) (Same.symm (natAdd_assoc t2 t3 t4)))
        (Same.trans (Same.cong (fun x => Nat.add t1 (Nat.add x t4)) (natAdd_comm t2 t3))
          (Same.trans (Same.cong (Nat.add t1) (natAdd_assoc t3 t2 t4))
                      (Same.symm (natAdd_assoc t1 t3 (Nat.add t2 t4))))))
  let h1 := Same.trans l1 (Same.trans (rearr _ _ _ _) (Same.trans (Same.cong (Nat.add _) (natAdd_comm _ _)) (Same.symm r1)))
  let h2 := Same.trans l2 (Same.trans (rearr _ _ _ _) (Same.trans (Same.cong (Nat.add _) (natAdd_comm _ _)) (Same.symm r2)))
  Same.trans p1 (Same.trans (Same.cong2 subSigned h1 h2) (Same.symm q1))

noncomputable def signedFlip_mul_l (a b : Signed) :
    Same (Signed.mul (Signed.flip a) b) (Signed.flip (Signed.mul a b)) :=
  let ha := signed_eq_subSigned a
  let hb := signed_eq_subSigned b
  let r1 := Same.trans (Same.cong2 Signed.mul (Same.trans (Same.cong Signed.flip ha) (subSigned_flip a.posPart a.negPart)) hb)
                       (signedMul_subSigned a.negPart a.posPart b.posPart b.negPart)
  let r2 := Same.trans (Same.cong Signed.flip (Same.trans (Same.cong2 Signed.mul ha hb) (signedMul_subSigned a.posPart a.negPart b.posPart b.negPart)))
                       (subSigned_flip (Nat.add (Nat.mul a.posPart b.posPart) (Nat.mul a.negPart b.negPart))
                                       (Nat.add (Nat.mul a.posPart b.negPart) (Nat.mul a.negPart b.posPart)))
  let mid := Same.cong2 subSigned
    (natAdd_comm (Nat.mul a.negPart b.posPart) (Nat.mul a.posPart b.negPart))
    (natAdd_comm (Nat.mul a.negPart b.negPart) (Nat.mul a.posPart b.posPart))
  Same.trans r1 (Same.trans mid (Same.symm r2))

inductive NatCmp : Type where | lt | eq | gt

def natCmp : Nat → Nat → NatCmp
  | 0, 0 => NatCmp.eq
  | 0, Nat.succ _ => NatCmp.lt
  | Nat.succ _, 0 => NatCmp.gt
  | Nat.succ a, Nat.succ b => natCmp a b

inductive NatCmpView (a b : Nat) : NatCmp → Type where
  | lt : NatCmpView a b NatCmp.lt
  | eq (h : Same a b) : NatCmpView a b NatCmp.eq
  | gt : NatCmpView a b NatCmp.gt

noncomputable def natCmpView : (a b : Nat) → NatCmpView a b (natCmp a b)
  | 0, 0 => NatCmpView.eq (Same.refl 0)
  | 0, Nat.succ _ => NatCmpView.lt
  | Nat.succ _, 0 => NatCmpView.gt
  | Nat.succ a, Nat.succ b =>
    @NatCmpView.rec a b (fun c _ => NatCmpView (Nat.succ a) (Nat.succ b) c)
      NatCmpView.lt (fun h => NatCmpView.eq (Same.cong Nat.succ h)) NatCmpView.gt
      (natCmp a b) (natCmpView a b)

noncomputable def onNatCmp (a b : Nat) (P : NatCmp → Type)
    (hlt : P NatCmp.lt) (heq : Same a b → P NatCmp.eq) (hgt : P NatCmp.gt) : P (natCmp a b) :=
  @NatCmpView.rec a b (fun c _ => P c) hlt heq hgt (natCmp a b) (natCmpView a b)

def insertVar (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws =>
    match natCmp v w with
    | NatCmp.gt => w :: insertVar v ws
    | NatCmp.lt => v :: w :: ws
    | NatCmp.eq => v :: w :: ws

def mergeVars : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertVar x (mergeVars xs ys)

def cmpVars : List Nat → List Nat → NatCmp
  | [], [] => NatCmp.eq
  | [], _ :: _ => NatCmp.lt
  | _ :: _, [] => NatCmp.gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | NatCmp.lt => NatCmp.lt
    | NatCmp.gt => NatCmp.gt
    | NatCmp.eq => cmpVars xs ys

inductive CmpVarsView (xs ys : List Nat) : NatCmp → Type where
  | lt : CmpVarsView xs ys NatCmp.lt
  | eq (h : Same xs ys) : CmpVarsView xs ys NatCmp.eq
  | gt : CmpVarsView xs ys NatCmp.gt

noncomputable def cmpVarsView : (xs ys : List Nat) → CmpVarsView xs ys (cmpVars xs ys)
  | [], [] => CmpVarsView.eq (Same.refl [])
  | [], _ :: _ => CmpVarsView.lt
  | _ :: _, [] => CmpVarsView.gt
  | x :: xs, y :: ys =>
    onNatCmp x y (fun c => CmpVarsView (x :: xs) (y :: ys)
      (match c with | NatCmp.lt => NatCmp.lt | NatCmp.gt => NatCmp.gt | NatCmp.eq => cmpVars xs ys))
      CmpVarsView.lt
      (fun hxy =>
        @CmpVarsView.rec xs ys (fun c _ => CmpVarsView (x :: xs) (y :: ys) c)
          CmpVarsView.lt (fun hxs => CmpVarsView.eq (Same.cong2 List.cons hxy hxs)) CmpVarsView.gt
          (cmpVars xs ys) (cmpVarsView xs ys))
      CmpVarsView.gt

noncomputable def onCmpVars (xs ys : List Nat) (P : NatCmp → Type)
    (hlt : P NatCmp.lt) (heq : Same xs ys → P NatCmp.eq) (hgt : P NatCmp.gt) : P (cmpVars xs ys) :=
  @CmpVarsView.rec xs ys (fun c _ => P c) hlt heq hgt (cmpVars xs ys) (cmpVarsView xs ys)

abbrev SPoly := List (List Nat × Signed)

def dropZeroHead (m : List Nat) (s : Signed) (rest : SPoly) : SPoly :=
  match s with
  | Signed.pos 0 => rest
  | Signed.pos (Nat.succ k) => (m, Signed.pos (Nat.succ k)) :: rest
  | Signed.neg k => (m, Signed.neg k) :: rest

def insertSTerm (m : List Nat) (c : Signed) : SPoly → SPoly
  | [] => dropZeroHead m c []
  | (m', c') :: rest =>
    match cmpVars m m' with
    | NatCmp.lt => dropZeroHead m c ((m', c') :: rest)
    | NatCmp.eq => dropZeroHead m (Signed.plus c c') rest
    | NatCmp.gt => (m', c') :: insertSTerm m c rest

def addSPoly : SPoly → SPoly → SPoly
  | [], p2 => p2
  | (m, c) :: rest, p2 => insertSTerm m c (addSPoly rest p2)

def negSPoly : SPoly → SPoly
  | [] => []
  | (m, c) :: rest => (m, Signed.flip c) :: negSPoly rest

def mulTermSPoly (m : List Nat) (c : Signed) : SPoly → SPoly
  | [] => []
  | (m', c') :: rest => insertSTerm (mergeVars m m') (Signed.mul c c') (mulTermSPoly m c rest)

def mulSPoly : SPoly → SPoly → SPoly
  | [], _ => []
  | (m, c) :: rest, p2 => addSPoly (mulTermSPoly m c p2) (mulSPoly rest p2)

inductive SignedExpr : Type where
  | zero : SignedExpr
  | var  (x : Nat) : SignedExpr
  | neg  (a : SignedExpr) : SignedExpr
  | add  (a b : SignedExpr) : SignedExpr
  | sub  (a b : SignedExpr) : SignedExpr
  | mul  (a b : SignedExpr) : SignedExpr

def normSExpr : SignedExpr → SPoly
  | SignedExpr.zero    => []
  | SignedExpr.var x   => [([x], Signed.pos 1)]
  | SignedExpr.neg a   => negSPoly (normSExpr a)
  | SignedExpr.add a b => addSPoly (normSExpr a) (normSExpr b)
  | SignedExpr.sub a b => addSPoly (normSExpr a) (negSPoly (normSExpr b))
  | SignedExpr.mul a b => mulSPoly (normSExpr a) (normSExpr b)

def evalSMonom (env : Nat → Signed) : List Nat → Signed
  | [] => Signed.pos 1
  | v :: vs => Signed.mul (env v) (evalSMonom env vs)

def evalSPoly (env : Nat → Signed) : SPoly → Signed
  | [] => Signed.pos 0
  | (m, c) :: rest => Signed.plus (Signed.mul c (evalSMonom env m)) (evalSPoly env rest)

def evalSignedExpr (env : Nat → Signed) : SignedExpr → Signed
  | SignedExpr.zero    => Signed.pos 0
  | SignedExpr.var x   => env x
  | SignedExpr.neg a   => Signed.flip (evalSignedExpr env a)
  | SignedExpr.add a b => Signed.plus (evalSignedExpr env a) (evalSignedExpr env b)
  | SignedExpr.sub a b => Signed.sub  (evalSignedExpr env a) (evalSignedExpr env b)
  | SignedExpr.mul a b => Signed.mul  (evalSignedExpr env a) (evalSignedExpr env b)

noncomputable def eval_insertVar (env : Nat → Signed) (v : Nat) : (ws : List Nat) →
    Same (evalSMonom env (insertVar v ws)) (Signed.mul (env v) (evalSMonom env ws))
  | [] => Same.refl _
  | w :: ws =>
    onNatCmp v w (fun c => Same (evalSMonom env (match c with | NatCmp.gt => w :: insertVar v ws | NatCmp.lt => v :: w :: ws | NatCmp.eq => v :: w :: ws)) (Signed.mul (env v) (evalSMonom env (w :: ws))))
      (Same.refl _)
      (fun _ => Same.refl _)
      (let ih := eval_insertVar env v ws
       let r1 := Same.cong (Signed.mul (env w)) ih
       let r2 := Same.symm (signedMul_assoc (env w) (env v) (evalSMonom env ws))
       let r3 := Same.cong (fun x => Signed.mul x (evalSMonom env ws)) (signedMul_comm (env w) (env v))
       let r4 := signedMul_assoc (env v) (env w) (evalSMonom env ws)
       Same.trans r1 (Same.trans r2 (Same.trans r3 r4)))

noncomputable def eval_mergeVars (env : Nat → Signed) : (xs ys : List Nat) →
    Same (evalSMonom env (mergeVars xs ys)) (Signed.mul (evalSMonom env xs) (evalSMonom env ys))
  | [], ys => Same.symm (signedMul_one_l (evalSMonom env ys))
  | x :: xs, ys =>
    let ih := eval_mergeVars env xs ys
    let r1 := eval_insertVar env x (mergeVars xs ys)
    let r2 := Same.cong (Signed.mul (env x)) ih
    let r3 := Same.symm (signedMul_assoc (env x) (evalSMonom env xs) (evalSMonom env ys))
    Same.trans r1 (Same.trans r2 r3)

noncomputable def eval_dropZeroHead (env : Nat → Signed) (m : List Nat) (rest : SPoly) : (s : Signed) →
    Same (evalSPoly env (dropZeroHead m s rest))
         (Signed.plus (Signed.mul s (evalSMonom env m)) (evalSPoly env rest))
  | Signed.pos 0 =>
    Same.symm (Same.trans (Same.cong (fun x => Signed.plus x (evalSPoly env rest)) (signedMul_zero_l (evalSMonom env m)))
                          (signedPlus_pos_l (evalSPoly env rest)))
  | Signed.pos (Nat.succ _) => Same.refl _
  | Signed.neg _ => Same.refl _

noncomputable def eval_insertSTerm (env : Nat → Signed) (m : List Nat) (c : Signed) : (p : SPoly) →
    Same (evalSPoly env (insertSTerm m c p)) (Signed.plus (Signed.mul c (evalSMonom env m)) (evalSPoly env p))
  | [] =>
    Same.trans (eval_dropZeroHead env m [] c)
      (Same.refl _)
  | (m', c') :: rest =>
    onCmpVars m m' (fun cmp => Same (evalSPoly env (match cmp with
      | NatCmp.lt => dropZeroHead m c ((m', c') :: rest)
      | NatCmp.eq => dropZeroHead m (Signed.plus c c') rest
      | NatCmp.gt => (m', c') :: insertSTerm m c rest))
      (Signed.plus (Signed.mul c (evalSMonom env m)) (evalSPoly env ((m', c') :: rest))))
      (eval_dropZeroHead env m ((m', c') :: rest) c)
      (fun hm =>
        let r0 := eval_dropZeroHead env m rest (Signed.plus c c')
        let r1 := Same.cong (fun x => Signed.plus x (evalSPoly env rest)) (signedMul_distrib_r c c' (evalSMonom env m))
        let r2 := signedPlus_assoc (Signed.mul c (evalSMonom env m)) (Signed.mul c' (evalSMonom env m)) (evalSPoly env rest)
        let r3 := Same.cong (fun mm => Signed.plus (Signed.mul c (evalSMonom env m)) (Signed.plus (Signed.mul c' (evalSMonom env mm)) (evalSPoly env rest))) hm
        Same.trans r0 (Same.trans r1 (Same.trans r2 r3)))
      (let ih := eval_insertSTerm env m c rest
       let r1 := Same.cong (Signed.plus (Signed.mul c' (evalSMonom env m'))) ih
       let r2 := Same.symm (signedPlus_assoc (Signed.mul c' (evalSMonom env m')) (Signed.mul c (evalSMonom env m)) (evalSPoly env rest))
       let r3 := Same.cong (fun x => Signed.plus x (evalSPoly env rest)) (signedPlus_comm (Signed.mul c' (evalSMonom env m')) (Signed.mul c (evalSMonom env m)))
       let r4 := signedPlus_assoc (Signed.mul c (evalSMonom env m)) (Signed.mul c' (evalSMonom env m')) (evalSPoly env rest)
       Same.trans r1 (Same.trans r2 (Same.trans r3 r4)))

noncomputable def eval_addSPoly (env : Nat → Signed) : (p1 p2 : SPoly) →
    Same (evalSPoly env (addSPoly p1 p2)) (Signed.plus (evalSPoly env p1) (evalSPoly env p2))
  | [], p2 => Same.symm (signedPlus_pos_l (evalSPoly env p2))
  | (m, c) :: rest, p2 =>
    let r1 := eval_insertSTerm env m c (addSPoly rest p2)
    let ih := eval_addSPoly env rest p2
    let r2 := Same.cong (Signed.plus (Signed.mul c (evalSMonom env m))) ih
    let r3 := Same.symm (signedPlus_assoc (Signed.mul c (evalSMonom env m)) (evalSPoly env rest) (evalSPoly env p2))
    Same.trans r1 (Same.trans r2 r3)

noncomputable def eval_negSPoly (env : Nat → Signed) : (p : SPoly) →
    Same (evalSPoly env (negSPoly p)) (Signed.flip (evalSPoly env p))
  | [] => Same.refl (Signed.pos 0)
  | (m, c) :: rest =>
    let ih := eval_negSPoly env rest
    let r1 := Same.cong2 Signed.plus (signedFlip_mul_l c (evalSMonom env m)) ih
    let r2 := signedPlus_comm (Signed.flip (Signed.mul c (evalSMonom env m))) (Signed.flip (evalSPoly env rest))
    let r3 := Same.symm (signedFlip_plus (Signed.mul c (evalSMonom env m)) (evalSPoly env rest))
    Same.trans r1 (Same.trans r2 r3)

noncomputable def eval_mulTermSPoly (env : Nat → Signed) (m : List Nat) (c : Signed) : (p : SPoly) →
    Same (evalSPoly env (mulTermSPoly m c p)) (Signed.mul (Signed.mul c (evalSMonom env m)) (evalSPoly env p))
  | [] => Same.symm (Same.trans (signedMul_comm (Signed.mul c (evalSMonom env m)) (Signed.pos 0)) (signedMul_zero_l _))
  | (m', c') :: rest =>
    let r1 := eval_insertSTerm env (mergeVars m m') (Signed.mul c c') (mulTermSPoly m c rest)
    let ih := eval_mulTermSPoly env m c rest
    let hM := eval_mergeVars env m m'
    let t1 := Same.cong (Signed.mul (Signed.mul c c')) hM
    let t2 := signedMul_assoc c c' (Signed.mul (evalSMonom env m) (evalSMonom env m'))
    let t3 := Same.cong (Signed.mul c) (Same.symm (signedMul_assoc c' (evalSMonom env m) (evalSMonom env m')))
    let t4 := Same.cong (fun x => Signed.mul c (Signed.mul x (evalSMonom env m'))) (signedMul_comm c' (evalSMonom env m))
    let t5 := Same.cong (Signed.mul c) (signedMul_assoc (evalSMonom env m) c' (evalSMonom env m'))
    let t6 := Same.symm (signedMul_assoc c (evalSMonom env m) (Signed.mul c' (evalSMonom env m')))
    let hTerm := Same.trans t1 (Same.trans t2 (Same.trans t3 (Same.trans t4 (Same.trans t5 t6))))
    let r2 := Same.cong2 Signed.plus hTerm ih
    let r3 := Same.symm (signedMul_distrib_l (Signed.mul c (evalSMonom env m)) (Signed.mul c' (evalSMonom env m')) (evalSPoly env rest))
    Same.trans r1 (Same.trans r2 r3)

noncomputable def eval_mulSPoly (env : Nat → Signed) : (p1 p2 : SPoly) →
    Same (evalSPoly env (mulSPoly p1 p2)) (Signed.mul (evalSPoly env p1) (evalSPoly env p2))
  | [], p2 => Same.symm (signedMul_zero_l (evalSPoly env p2))
  | (m, c) :: rest, p2 =>
    let r1 := eval_addSPoly env (mulTermSPoly m c p2) (mulSPoly rest p2)
    let r2 := Same.cong2 Signed.plus (eval_mulTermSPoly env m c p2) (eval_mulSPoly env rest p2)
    let r3 := Same.symm (signedMul_distrib_r (Signed.mul c (evalSMonom env m)) (evalSPoly env rest) (evalSPoly env p2))
    Same.trans r1 (Same.trans r2 r3)

noncomputable def eval_normSExpr (env : Nat → Signed) : (e : SignedExpr) →
    Same (evalSPoly env (normSExpr e)) (evalSignedExpr env e)
  | SignedExpr.zero    => Same.refl (Signed.pos 0)
  | SignedExpr.var x   =>
    let r1 := Same.cong (fun t => Signed.plus t (Signed.pos 0))
                (Same.trans (signedMul_one_l (Signed.mul (env x) (Signed.pos 1)))
                            (Same.trans (signedMul_comm (env x) (Signed.pos 1)) (signedMul_one_l (env x))))
    Same.trans r1 (signedPlus_pos_r (env x))
  | SignedExpr.neg a   => Same.trans (eval_negSPoly env (normSExpr a)) (Same.cong Signed.flip (eval_normSExpr env a))
  | SignedExpr.add a b => Same.trans (eval_addSPoly env (normSExpr a) (normSExpr b)) (Same.cong2 Signed.plus (eval_normSExpr env a) (eval_normSExpr env b))
  | SignedExpr.sub a b =>
    Same.trans (eval_addSPoly env (normSExpr a) (negSPoly (normSExpr b)))
      (Same.cong2 Signed.plus (eval_normSExpr env a) (Same.trans (eval_negSPoly env (normSExpr b)) (Same.cong Signed.flip (eval_normSExpr env b))))
  | SignedExpr.mul a b => Same.trans (eval_mulSPoly env (normSExpr a) (normSExpr b)) (Same.cong2 Signed.mul (eval_normSExpr env a) (eval_normSExpr env b))

noncomputable def same_of_normSPoly (env : Nat → Signed) (e1 e2 : SignedExpr)
    (hNorm : Same (normSExpr e1) (normSExpr e2)) :
    Same (evalSignedExpr env e1) (evalSignedExpr env e2) :=
  Same.trans (Same.symm (eval_normSExpr env e1))
    (Same.trans (Same.cong (evalSPoly env) hNorm) (eval_normSExpr env e2))

noncomputable def balanced_of_sameSigned {s1 s2 : Signed} (h : Same s1 s2) :
    Balanced s1.toState s2.toState :=
  Same.subst (fun x => Balanced s1.toState x.toState) h (balanceSelf s1.toState)

def spinEnv1 (a : Spin) : Nat → Signed
  | 0 => a.w
  | 1 => a.x
  | 2 => a.y
  | _ => a.z

def spinEnv2 (a b : Spin) : Nat → Signed
  | 0 => a.w
  | 1 => a.x
  | 2 => a.y
  | 3 => a.z
  | 4 => b.w
  | 5 => b.x
  | 6 => b.y
  | _ => b.z

def sExprMul (aw ax ay az bw bx by_ bz : SignedExpr) : SignedExpr × SignedExpr × SignedExpr × SignedExpr :=
  ( SignedExpr.sub (SignedExpr.sub (SignedExpr.sub (SignedExpr.mul aw bw) (SignedExpr.mul ax bx))
                                   (SignedExpr.mul ay by_))
                   (SignedExpr.mul az bz)
  , SignedExpr.sub (SignedExpr.add (SignedExpr.add (SignedExpr.mul aw bx) (SignedExpr.mul ax bw))
                                   (SignedExpr.mul ay bz))
                   (SignedExpr.mul az by_)
  , SignedExpr.add (SignedExpr.add (SignedExpr.sub (SignedExpr.mul aw by_) (SignedExpr.mul ax bz))
                                   (SignedExpr.mul ay bw))
                   (SignedExpr.mul az bx)
  , SignedExpr.add (SignedExpr.sub (SignedExpr.add (SignedExpr.mul aw bz) (SignedExpr.mul ax by_))
                                   (SignedExpr.mul ay bx))
                   (SignedExpr.mul az bw) )

def sExprNorm2 (w x y z : SignedExpr) : SignedExpr :=
  SignedExpr.add (SignedExpr.add (SignedExpr.add (SignedExpr.mul w w) (SignedExpr.mul x x))
                                 (SignedExpr.mul y y))
                 (SignedExpr.mul z z)

noncomputable def spinConjSelf (a : Spin) :
    SpinBalanced (Spin.mul a (Spin.conj a)) (Spin.scalar (Spin.norm2Signed a)) :=
  let aw := SignedExpr.var 0
  let ax := SignedExpr.var 1
  let ay := SignedExpr.var 2
  let az := SignedExpr.var 3
  let prod := sExprMul aw ax ay az aw (SignedExpr.neg ax) (SignedExpr.neg ay) (SignedExpr.neg az)
  let norm := sExprNorm2 aw ax ay az
  let hw := same_of_normSPoly (spinEnv1 a) prod.1 norm (Same.refl _)
  let hx := same_of_normSPoly (spinEnv1 a) prod.2.1 SignedExpr.zero (Same.refl _)
  let hy := same_of_normSPoly (spinEnv1 a) prod.2.2.1 SignedExpr.zero (Same.refl _)
  let hz := same_of_normSPoly (spinEnv1 a) prod.2.2.2 SignedExpr.zero (Same.refl _)
  ⟨balanced_of_sameSigned hw, balanced_of_sameSigned hx,
   balanced_of_sameSigned hy, balanced_of_sameSigned hz⟩

def spinNormLHS : SignedExpr :=
  let prod := sExprMul (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
  sExprNorm2 prod.1 prod.2.1 prod.2.2.1 prod.2.2.2

def spinNormRHS : SignedExpr :=
  SignedExpr.mul (sExprNorm2 (.var 0) (.var 1) (.var 2) (.var 3))
                 (sExprNorm2 (.var 4) (.var 5) (.var 6) (.var 7))

def spinNormCheck : Same (normSExpr spinNormLHS) (normSExpr spinNormRHS) :=
  Same.refl _

noncomputable def spinNormMul (a b : Spin) :
    Balanced (Spin.norm2 (Spin.mul a b))
             (Signed.mul (Spin.norm2Signed a) (Spin.norm2Signed b)).toState :=
  balanced_of_sameSigned (same_of_normSPoly (spinEnv2 a b) spinNormLHS spinNormRHS spinNormCheck)

/-! ## 5. Typeclass Surface (`State` & `Spin`) -/

@[default_instance high]
instance (n : Nat) : OfNat State n where
  ofNat := posUnitsBin n

instance : OfNat Spin (nat_lit 0) where
  ofNat := Spin.zero

def stateSub (a b : State) : State := State.join a (State.flip b)

class AddOp (α : Type) : Type where
  add : α → α → α

instance : AddOp State where add := State.join
instance : AddOp Spin  where add := Spin.add

class SubOp (α : Type) : Type where
  sub : α → α → α

instance : SubOp State where sub := stateSub
instance : SubOp Spin  where sub := Spin.sub

class NegOp (α : Type) : Type where
  neg : α → α

instance : NegOp State where neg := State.flip
instance : NegOp Spin  where neg := Spin.neg

class MulOp (α : Type) : Type where
  mul : α → α → α

instance : MulOp State where mul := stateMul
instance : MulOp Spin  where mul := Spin.mul

class Equiv (α : Type) : Type 1 where
  Rel : α → α → Type

instance : Equiv State where Rel := Balanced
instance : Equiv Spin  where Rel := SpinBalanced

class ApartOp (α : Type) : Type 1 where
  apart : α → α → Type

instance : ApartOp State where apart := Apart
instance : ApartOp Spin  where apart := SpinApart

abbrev i : Spin := Spin.axisI
abbrev j : Spin := Spin.axisJ
abbrev k : Spin := Spin.axisK

/-! ## 6. Elaborator & Human-Readable Diagnostics (`namespace ToN.Elab`) -/

namespace ToN.Elab
open Lean Elab Command Meta

def decodeNatLit (e : Expr) : MetaM (Option Nat) := do
  let e ← Meta.whnf e
  match e.rawNatLit? with
  | some n => pure (some n)
  | none =>
    if e.isConstOf ``Nat.zero then pure (some 0)
    else pure none

def decodeSignedExpr (sExpr : Expr) : MetaM (Option Signed) := do
  let s ← Meta.whnf sExpr
  if s.isAppOfArity ``_root_.Signed.pos 1 then
    match ← decodeNatLit (s.getArg! 0) with
    | some n => pure (some (Signed.pos n))
    | none => pure none
  else if s.isAppOfArity ``_root_.Signed.neg 1 then
    match ← decodeNatLit (s.getArg! 0) with
    | some k => pure (some (Signed.neg k))
    | none => pure none
  else
    pure none

def decodeState (e : Expr) : MetaM (Option Signed) :=
  decodeSignedExpr (mkApp (mkConst ``_root_.Signed.eval) e)

def decodeSpin (e : Expr) : MetaM (Option (Signed × Signed × Signed × Signed)) := do
  let some w ← decodeSignedExpr (mkApp (mkConst ``_root_.Spin.w) e) | pure none
  let some x ← decodeSignedExpr (mkApp (mkConst ``_root_.Spin.x) e) | pure none
  let some y ← decodeSignedExpr (mkApp (mkConst ``_root_.Spin.y) e) | pure none
  let some z ← decodeSignedExpr (mkApp (mkConst ``_root_.Spin.z) e) | pure none
  pure (some (w, x, y, z))

def fmtSigned : Signed → String
  | Signed.pos n => s!"{n}"
  | Signed.neg k => s!"-{Nat.add k 1}"

def fmtSpin (q : Signed × Signed × Signed × Signed) : String :=
  s!"({fmtSigned q.1}, {fmtSigned q.2.1}, {fmtSigned q.2.2.1}, {fmtSigned q.2.2.2})"

def signedIsNonNeg : Signed → Bool
  | Signed.pos _ => true
  | Signed.neg _ => false

def signedIsPos : Signed → Bool
  | Signed.pos (Nat.succ _) => true
  | _ => false

def signedAbs : Signed → Nat
  | Signed.pos n => n
  | Signed.neg k => Nat.add k 1

/-- Euclidean `(q, r)` with `0 ≤ r < |d|` such that `n = d * q + r`. -/
def euclidDivRem (n d : Signed) : Signed × Nat :=
  let dAbs := signedAbs d
  match n with
  | Signed.pos nv =>
    let qNat := Nat.div nv dAbs
    let r    := Nat.mod nv dAbs
    let q    := if signedIsNonNeg d then Signed.pos qNat else
                  match qNat with | 0 => Signed.pos 0 | Nat.succ p => Signed.neg p
    (q, r)
  | Signed.neg nk =>
    let nv   := Nat.add nk 1
    let rRaw := Nat.mod nv dAbs
    let qAbs := match rRaw with | 0 => Nat.div nv dAbs | _ => Nat.add (Nat.div nv dAbs) 1
    let r    := match rRaw with | 0 => 0 | _ => Nat.sub dAbs rRaw
    let q    := if signedIsNonNeg d then
                  match qAbs with | 0 => Signed.pos 0 | Nat.succ p => Signed.neg p
                else Signed.pos qAbs
    (q, r)

def elabStatePair (a b : TSyntax `term) : TermElabM (Expr × Expr) := do
  let stTy := mkConst ``_root_.State
  let ea ← Term.elabTermEnsuringType a stTy
  let eb ← Term.elabTermEnsuringType b stTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let ea ← instantiateMVars ea
  let eb ← instantiateMVars eb
  if !(← Core.getMessageLog).hasErrors then
    let tyA ← instantiateMVars (← Meta.inferType ea)
    let tyB ← instantiateMVars (← Meta.inferType eb)
    if !(← Meta.withNewMCtxDepth (Meta.isDefEq tyA stTy)) then
      throwError "Type mismatch: expected `State`, got `{tyA}`"
    if !(← Meta.withNewMCtxDepth (Meta.isDefEq tyB stTy)) then
      throwError "Type mismatch: expected `State`, got `{tyB}`"
  pure (ea, eb)

def elabEquivOrApartPair (a b : TSyntax `term) : TermElabM (Expr × Expr × Bool) := do
  let initMsgs ← Core.getMessageLog
  let s ← saveState
  let res? ←
    try
      Core.resetMessageLog
      let ea ← Term.elabTerm a none
      Term.synthesizeSyntheticMVarsNoPostponing
      let ea ← instantiateMVars ea
      if (← Core.getMessageLog).hasErrors then
        restoreState s
        pure none
      else
        let tyA ← instantiateMVars (← Meta.inferType ea)
        let isSpin ← Meta.withNewMCtxDepth (Meta.isDefEq tyA (mkConst ``_root_.Spin))
        let isState ← if isSpin then pure false else Meta.withNewMCtxDepth (Meta.isDefEq tyA (mkConst ``_root_.State))
        if !(isSpin || isState) then
          restoreState s
          pure none
        else
          let eb ← Term.elabTermEnsuringType b tyA
          Term.synthesizeSyntheticMVarsNoPostponing
          let ea ← instantiateMVars ea
          let eb ← instantiateMVars eb
          let tyB ← instantiateMVars (← Meta.inferType eb)
          let eqTy ← Meta.withNewMCtxDepth (Meta.isDefEq tyA tyB)
          if (← Core.getMessageLog).hasErrors || !eqTy then
            restoreState s
            pure none
          else
            let msgs ← Core.getMessageLog
            Core.setMessageLog (initMsgs ++ msgs)
            pure (some (ea, eb, isSpin))
    catch _ =>
      restoreState s
      pure none
  match res? with
  | some r => pure r
  | none =>
    let eb ← Term.elabTerm b none
    Term.synthesizeSyntheticMVarsNoPostponing
    let eb ← instantiateMVars eb
    if (← Core.getMessageLog).hasErrors then
      pure (eb, eb, false)
    else
      let tyB ← instantiateMVars (← Meta.inferType eb)
      let isSpin ← Meta.withNewMCtxDepth (Meta.isDefEq tyB (mkConst ``_root_.Spin))
      let isState ← if isSpin then pure false else Meta.withNewMCtxDepth (Meta.isDefEq tyB (mkConst ``_root_.State))
      if !(isSpin || isState) then
        let stTy := mkConst ``_root_.State
        let eb ← Term.ensureHasType (some stTy) eb
        let ea ← Term.elabTermEnsuringType a stTy
        Term.synthesizeSyntheticMVarsNoPostponing
        let ea ← instantiateMVars ea
        let eb ← instantiateMVars eb
        pure (ea, eb, false)
      else
        let ea ← Term.elabTermEnsuringType a tyB
        Term.synthesizeSyntheticMVarsNoPostponing
        let ea ← instantiateMVars ea
        let eb ← instantiateMVars eb
        if !(← Core.getMessageLog).hasErrors then
          let tyA ← instantiateMVars (← Meta.inferType ea)
          if !(← Meta.withNewMCtxDepth (Meta.isDefEq tyA tyB)) then
            throwError "Type mismatch: left has type `{tyA}`, right has type `{tyB}`"
        pure (ea, eb, isSpin)

def checkElabClean (ea eb : Expr) : TermElabM Bool := do
  if (← Core.getMessageLog).hasErrors then
    pure false
  else if ea.hasSorry || eb.hasSorry then
    throwError "Cannot verify claim containing `sorry`"
  else if ea.hasMVar || eb.hasMVar then
    throwError "Cannot verify claim with unassigned placeholder (`_`)"
  else
    pure true

def verifyAndAdd (name? : Option (TSyntax `ident)) (ty val : Expr) : CommandElabM Bool := do
  let (ok, ty, val) ← liftTermElabM do
    let ty ← instantiateMVars ty
    let val ← instantiateMVars val
    let s ← saveState
    let ok ←
      try
        Meta.withTransparency TransparencyMode.all do
          Meta.check val
          let valTy ← Meta.inferType val
          Meta.isDefEq valTy ty
      catch _ =>
        restoreState s
        pure false
    pure (ok, ty, val)
  if !ok then
    pure false
  else
    match name? with
    | some id =>
      let ns ← getCurrNamespace
      let declName := ns ++ id.getId
      if (← getEnv).contains declName then
        throwError "Declaration `{declName}` already exists"
      liftTermElabM do
        let decl := Declaration.defnDecl {
          name := declName
          levelParams := []
          type := ty
          value := val
          hints := ReducibilityHints.regular 0
          safety := DefinitionSafety.safe
        }
        Lean.addDecl decl
        Term.addTermInfo' id (mkConst declName) (isBinder := true)
      pure true
    | none =>
      withoutModifyingEnv do
        liftTermElabM do
          let decl := Declaration.defnDecl {
            name := `_ton_anon
            levelParams := []
            type := ty
            value := val
            hints := ReducibilityHints.regular 0
            safety := DefinitionSafety.safe
          }
          Lean.addDecl decl
      pure true

def failEq (ea eb : Expr) (isSpin : Bool) : TermElabM α := do
  if isSpin then
    match ← decodeSpin ea, ← decodeSpin eb with
    | some qa, some qb =>
      let gap := (Signed.sub qa.1 qb.1, Signed.sub qa.2.1 qb.2.1,
                  Signed.sub qa.2.2.1 qb.2.2.1, Signed.sub qa.2.2.2 qb.2.2.2)
      throwError "Spin annihilation failed: left = {fmtSpin qa}, right = {fmtSpin qb}, gap = {fmtSpin gap}"
    | _, _ =>
      throwError "Spin annihilation failed: could not balance `{← Meta.ppExpr ea}` and `{← Meta.ppExpr eb}`"
  else
    match ← decodeState ea, ← decodeState eb with
    | some l, some r =>
      let gap := Signed.sub l r
      match gap with
      | Signed.neg k =>
        let defMag := Nat.add k 1
        throwError "Annihilation failed: left = {fmtSigned l}, right = {fmtSigned r}, gap = -{defMag} (deficit of {defMag})"
      | Signed.pos sur =>
        throwError "Annihilation failed: left = {fmtSigned l}, right = {fmtSigned r}, gap = +{sur} (surplus of {sur})"
    | _, _ =>
      throwError "Annihilation failed: could not balance `{← Meta.ppExpr ea}` and `{← Meta.ppExpr eb}`"

def failNeq (ea eb : Expr) (isSpin : Bool) : TermElabM α := do
  if isSpin then
    match ← decodeSpin ea, ← decodeSpin eb with
    | some qa, some qb =>
      throwError "Spin apartness check (≠) failed: left = {fmtSpin qa} equals right = {fmtSpin qb} (gap = (0, 0, 0, 0))"
    | _, _ =>
      throwError "Spin apartness check (≠) failed: `{← Meta.ppExpr ea}` and `{← Meta.ppExpr eb}` are balanced"
  else
    match ← decodeState ea, ← decodeState eb with
    | some l, some r =>
      throwError "Apartness check (≠) failed: left = {fmtSigned l} equals right = {fmtSigned r} (gap = 0)"
    | _, _ =>
      throwError "Apartness check (≠) failed: `{← Meta.ppExpr ea}` and `{← Meta.ppExpr eb}` are balanced"

def elabEqCmd (name? : Option (TSyntax `ident)) (a b : TSyntax `term) : CommandElabM Unit := do
  let res? ← liftTermElabM do
    let (ea, eb, isSpin) ← elabEquivOrApartPair a b
    if !(← checkElabClean ea eb) then
      pure none
    else if isSpin then
      let ty := mkApp2 (mkConst ``_root_.SpinBalanced) ea eb
      let c (proj : Name) :=
        mkApp2 (mkConst ``_root_.cancelByEval)
          (mkApp (mkConst ``_root_.Signed.toState) (mkApp (mkConst proj) ea))
          (mkApp (mkConst ``_root_.Signed.toState) (mkApp (mkConst proj) eb))
      let val := mkAppN (mkConst ``_root_.SpinBalanced.mk)
        #[ea, eb, c ``_root_.Spin.w, c ``_root_.Spin.x, c ``_root_.Spin.y, c ``_root_.Spin.z]
      pure (some (ea, eb, true, ty, val))
    else
      let ty := mkApp2 (mkConst ``_root_.Balanced) ea eb
      let val := mkApp2 (mkConst ``_root_.cancelByEval) ea eb
      pure (some (ea, eb, false, ty, val))
  let some (ea, eb, isSpin, ty, val) := res? | return
  if !(← verifyAndAdd name? ty val) then
    liftTermElabM (failEq ea eb isSpin)

def elabNeqCmd (name? : Option (TSyntax `ident)) (a b : TSyntax `term) : CommandElabM Unit := do
  let res? ← liftTermElabM do
    let (ea, eb, isSpin) ← elabEquivOrApartPair a b
    if !(← checkElabClean ea eb) then
      pure none
    else if isSpin then
      let ty := mkApp2 (mkConst ``_root_.SpinApart) ea eb
      let tryProj (proj ctor : Name) : MetaM (Option Expr) := do
        let sa := mkApp (mkConst ``_root_.Signed.toState) (mkApp (mkConst proj) ea)
        let sb := mkApp (mkConst ``_root_.Signed.toState) (mkApp (mkConst proj) eb)
        let d1 ← decodeState sa
        let d2 ← decodeState sb
        match d1, d2 with
        | some l, some r =>
          let diffLR := Signed.sub r l
          if signedIsPos diffLR then
            let inner := mkAppN (mkConst ``_root_.LessThan.mk)
              #[sa, sb, mkApp2 (mkConst ``_root_.strictSurplusOf) sa sb,
                mkApp2 (mkConst ``_root_.proveLessThan) sa sb]
            let apart := mkApp3 (mkConst ``_root_.Apart.shortfall) sa sb inner
            pure (some (mkApp3 (mkConst ctor) ea eb apart))
          else
            let diffRL := Signed.sub l r
            if signedIsPos diffRL then
              let inner := mkAppN (mkConst ``_root_.LessThan.mk)
                #[sb, sa, mkApp2 (mkConst ``_root_.strictSurplusOf) sb sa,
                  mkApp2 (mkConst ``_root_.proveLessThan) sb sa]
              let apart := mkApp3 (mkConst ``_root_.Apart.excess) sa sb inner
              pure (some (mkApp3 (mkConst ctor) ea eb apart))
            else pure none
        | _, _ => pure none
      let mut found : Option Expr := none
      for (proj, ctor) in [(``_root_.Spin.w, ``_root_.SpinApart.dw),
                           (``_root_.Spin.x, ``_root_.SpinApart.dx),
                           (``_root_.Spin.y, ``_root_.SpinApart.dy),
                           (``_root_.Spin.z, ``_root_.SpinApart.dz)] do
        if found.isNone then
          found ← tryProj proj ctor
      pure (some (ea, eb, true, ty, found))
    else
      let ty := mkApp2 (mkConst ``_root_.Apart) ea eb
      let d1 ← decodeState ea
      let d2 ← decodeState eb
      let val? ← match d1, d2 with
        | some l, some r =>
          if signedIsPos (Signed.sub r l) then
            let inner := mkAppN (mkConst ``_root_.LessThan.mk)
              #[ea, eb, mkApp2 (mkConst ``_root_.strictSurplusOf) ea eb,
                mkApp2 (mkConst ``_root_.proveLessThan) ea eb]
            pure (some (mkApp3 (mkConst ``_root_.Apart.shortfall) ea eb inner))
          else if signedIsPos (Signed.sub l r) then
            let inner := mkAppN (mkConst ``_root_.LessThan.mk)
              #[eb, ea, mkApp2 (mkConst ``_root_.strictSurplusOf) eb ea,
                mkApp2 (mkConst ``_root_.proveLessThan) eb ea]
            pure (some (mkApp3 (mkConst ``_root_.Apart.excess) ea eb inner))
          else
            pure none
        | _, _ => pure none
      pure (some (ea, eb, false, ty, val?))
  let some (ea, eb, isSpin, ty, val?) := res? | return
  match val? with
  | some val =>
    if !(← verifyAndAdd name? ty val) then
      liftTermElabM (failNeq ea eb isSpin)
  | none =>
    liftTermElabM (failNeq ea eb isSpin)

def elabAtMostCmd (name? : Option (TSyntax `ident)) (a b : TSyntax `term) (isGe : Bool) : CommandElabM Unit := do
  let res? ← liftTermElabM do
    let (ea, eb) ← elabStatePair a b
    if !(← checkElabClean ea eb) then
      pure none
    else
      let (lo, hi) := if isGe then (eb, ea) else (ea, eb)
      let ty := mkApp2 (mkConst ``_root_.AtMost) lo hi
      let val := mkAppN (mkConst ``_root_.AtMost.mk)
        #[lo, hi, mkApp2 (mkConst ``_root_.surplusOf) lo hi, mkApp2 (mkConst ``_root_.proveAtMost) lo hi]
      pure (some (ea, eb, ty, val))
  let some (ea, eb, ty, val) := res? | return
  if !(← verifyAndAdd name? ty val) then
    liftTermElabM do
      match ← decodeState ea, ← decodeState eb with
      | some l, some r =>
        if isGe then
          let defMag := signedAbs (Signed.sub r l)
          throwError "Surplus check (≥) failed: left = {fmtSigned l} is below right = {fmtSigned r} by deficit = {defMag}"
        else
          let defMag := signedAbs (Signed.sub l r)
          throwError "Surplus check (≤) failed: left = {fmtSigned l} exceeds right = {fmtSigned r} by deficit = {defMag}"
      | _, _ =>
        throwError "Surplus check failed: `{← Meta.ppExpr ea}` vs `{← Meta.ppExpr eb}`"

inductive StrictKind : Type where
  | lt | gt | notLe | notGe

def elabLessThanCmd (name? : Option (TSyntax `ident)) (a b : TSyntax `term) (kind : StrictKind) : CommandElabM Unit := do
  let res? ← liftTermElabM do
    let (ea, eb) ← elabStatePair a b
    if !(← checkElabClean ea eb) then
      pure none
    else
      let (lo, hi) := match kind with
        | StrictKind.lt    => (ea, eb)
        | StrictKind.gt    => (eb, ea)
        | StrictKind.notLe => (eb, ea)
        | StrictKind.notGe => (ea, eb)
      let ty := mkApp2 (mkConst ``_root_.LessThan) lo hi
      let val := mkAppN (mkConst ``_root_.LessThan.mk)
        #[lo, hi, mkApp2 (mkConst ``_root_.strictSurplusOf) lo hi, mkApp2 (mkConst ``_root_.proveLessThan) lo hi]
      pure (some (ea, eb, ty, val))
  let some (ea, eb, ty, val) := res? | return
  if !(← verifyAndAdd name? ty val) then
    liftTermElabM do
      match ← decodeState ea, ← decodeState eb with
      | some l, some r =>
        match kind with
        | StrictKind.lt =>
          let defMag := Nat.add (signedAbs (Signed.sub l r)) 1
          throwError "Strict surplus check (<) failed: left = {fmtSigned l} is not strictly less than right = {fmtSigned r} (deficit = {defMag})"
        | StrictKind.gt =>
          let defMag := Nat.add (signedAbs (Signed.sub r l)) 1
          throwError "Strict surplus check (>) failed: left = {fmtSigned l} is not strictly greater than right = {fmtSigned r} (deficit = {defMag})"
        | StrictKind.notLe =>
          let sur := signedAbs (Signed.sub r l)
          throwError "Deficit check (≰) failed: left = {fmtSigned l} is covered by right = {fmtSigned r} with surplus = {sur}"
        | StrictKind.notGe =>
          let sur := signedAbs (Signed.sub l r)
          throwError "Deficit check (≱) failed: left = {fmtSigned l} covers right = {fmtSigned r} with surplus = {sur}"
      | _, _ =>
        throwError "Strict comparison failed: `{← Meta.ppExpr ea}` vs `{← Meta.ppExpr eb}`"

def elabDividesCmd (name? : Option (TSyntax `ident)) (d n : TSyntax `term) : CommandElabM Unit := do
  let res? ← liftTermElabM do
    let (ed, en) ← elabStatePair d n
    if !(← checkElabClean ed en) then
      pure none
    else
      let ty := mkApp2 (mkConst ``_root_.ExactSplit) ed en
      let val := mkAppN (mkConst ``_root_.ExactSplit.mk)
        #[ed, en, mkApp2 (mkConst ``_root_.quotientOf) ed en, mkApp2 (mkConst ``_root_.proveExactSplit) ed en]
      pure (some (ed, en, ty, val))
  let some (ed, en, ty, val) := res? | return
  if !(← verifyAndAdd name? ty val) then
    liftTermElabM do
      match ← decodeState ed, ← decodeState en with
      | some dv, some nv =>
        if signedAbs dv == 0 then
          throwError "Does not split: 0 cannot divide {fmtSigned nv}"
        else
          let (q, r) := euclidDivRem nv dv
          throwError "Does not split: {fmtSigned nv} = {fmtSigned dv} × {fmtSigned q} + {r} (remainder {r})"
      | _, _ =>
        throwError "Exact split failed: `{← Meta.ppExpr ed}` does not divide `{← Meta.ppExpr en}`"

end ToN.Elab

/-! ## 7. High-Priority Bare Mathematical Notations (Strictly Bottom!) -/

infixl:65 (priority := high) " + " => AddOp.add
infixl:65 (priority := high) " - " => SubOp.sub
prefix:75 (priority := high) "-"   => NegOp.neg
infixl:70 (priority := high) " * " => MulOp.mul
infix:50  (priority := high) " = " => Equiv.Rel
infix:50  (priority := high) " ≤ " => AtMost
infix:50  (priority := high) " ≥ " => AtLeast
infix:50  (priority := high) " < " => LessThan
infix:50  (priority := high) " > " => GreaterThan
infix:50  (priority := high) " ≠ " => ApartOp.apart
infix:50  (priority := high) " ≰ " => Deficit
infix:50  (priority := high) " ≱ " => NotAtLeast
infix:50  (priority := high) " ∣ " => ExactSplit

namespace ToN.Elab

open Lean Parser in
private def wrapTrailingColGt (p : Parser) : Parser :=
  { p with fn := andthenFn (checkColGtFn "expected indented continuation") p.fn }

open Lean Parser in
private def wrapTables (t : PrattParsingTables) : PrattParsingTables :=
  { t with
    trailingTable := t.trailingTable.map (fun _ ps => ps.map (fun (p, prio) => (wrapTrailingColGt p, prio)))
    trailingParsers := t.trailingParsers.map (fun (p, prio) => (wrapTrailingColGt p, prio)) }

open Lean Parser in
private def wrapTermEnv (env : Environment) : Environment :=
  parserExtension.modifyState env fun st =>
    match st.categories.find? `term with
    | none => st
    | some cat =>
      { st with categories := st.categories.insert `term { cat with tables := wrapTables cat.tables } }

open Lean Parser in
def cmdTerm51 : Parser :=
  withFn (adaptUncacheableContextFn (fun c => { c with env := wrapTermEnv c.env })) (termParser 51)

open Lean PrettyPrinter in
@[combinator_formatter cmdTerm51]
def cmdTerm51.formatter : Formatter :=
  Formatter.categoryParser.formatter `term

open Lean PrettyPrinter in
@[combinator_parenthesizer cmdTerm51]
def cmdTerm51.parenthesizer : Parenthesizer :=
  Parenthesizer.categoryParser.parenthesizer `term 51

-- Bare anonymous commands (every line IS its own zero-axiom proof):
syntax (name := «command_=_») (priority := high) cmdTerm51 " = " cmdTerm51 : command
syntax (name := «command_≤_») (priority := high) cmdTerm51 " ≤ " cmdTerm51 : command
syntax (name := «command_≥_») (priority := high) cmdTerm51 " ≥ " cmdTerm51 : command
syntax (name := «command_<_») (priority := high) cmdTerm51 " < " cmdTerm51 : command
syntax (name := «command_>_») (priority := high) cmdTerm51 " > " cmdTerm51 : command
syntax (name := «command_≠_») (priority := high) cmdTerm51 " ≠ " cmdTerm51 : command
syntax (name := «command_≰_») (priority := high) cmdTerm51 " ≰ " cmdTerm51 : command
syntax (name := «command_≱_») (priority := high) cmdTerm51 " ≱ " cmdTerm51 : command
syntax (name := «command_∣_») (priority := high) cmdTerm51 " ∣ " cmdTerm51 : command

elab_rules : command
  | `(command| $a:term = $b:term) => elabEqCmd none a b
  | `(command| $a:term ≤ $b:term) => elabAtMostCmd none a b false
  | `(command| $a:term ≥ $b:term) => elabAtMostCmd none a b true
  | `(command| $a:term < $b:term) => elabLessThanCmd none a b StrictKind.lt
  | `(command| $a:term > $b:term) => elabLessThanCmd none a b StrictKind.gt
  | `(command| $a:term ≠ $b:term) => elabNeqCmd none a b
  | `(command| $a:term ≰ $b:term) => elabLessThanCmd none a b StrictKind.notLe
  | `(command| $a:term ≱ $b:term) => elabLessThanCmd none a b StrictKind.notGe
  | `(command| $a:term ∣ $b:term) => elabDividesCmd none a b

-- Optional named forms (`name : <claim>`):
syntax (name := «command_:_=_») (priority := high) ident " : " cmdTerm51 " = " cmdTerm51 : command
syntax (name := «command_:_≤_») (priority := high) ident " : " cmdTerm51 " ≤ " cmdTerm51 : command
syntax (name := «command_:_≥_») (priority := high) ident " : " cmdTerm51 " ≥ " cmdTerm51 : command
syntax (name := «command_:_<_») (priority := high) ident " : " cmdTerm51 " < " cmdTerm51 : command
syntax (name := «command_:_>_») (priority := high) ident " : " cmdTerm51 " > " cmdTerm51 : command
syntax (name := «command_:_≠_») (priority := high) ident " : " cmdTerm51 " ≠ " cmdTerm51 : command
syntax (name := «command_:_≰_») (priority := high) ident " : " cmdTerm51 " ≰ " cmdTerm51 : command
syntax (name := «command_:_≱_») (priority := high) ident " : " cmdTerm51 " ≱ " cmdTerm51 : command
syntax (name := «command_:_∣_») (priority := high) ident " : " cmdTerm51 " ∣ " cmdTerm51 : command

elab_rules : command
  | `(command| $n:ident : $a:term = $b:term) => elabEqCmd (some n) a b
  | `(command| $n:ident : $a:term ≤ $b:term) => elabAtMostCmd (some n) a b false
  | `(command| $n:ident : $a:term ≥ $b:term) => elabAtMostCmd (some n) a b true
  | `(command| $n:ident : $a:term < $b:term) => elabLessThanCmd (some n) a b StrictKind.lt
  | `(command| $n:ident : $a:term > $b:term) => elabLessThanCmd (some n) a b StrictKind.gt
  | `(command| $n:ident : $a:term ≠ $b:term) => elabNeqCmd (some n) a b
  | `(command| $n:ident : $a:term ≰ $b:term) => elabLessThanCmd (some n) a b StrictKind.notLe
  | `(command| $n:ident : $a:term ≱ $b:term) => elabLessThanCmd (some n) a b StrictKind.notGe
  | `(command| $n:ident : $a:term ∣ $b:term) => elabDividesCmd (some n) a b

end ToN.Elab
