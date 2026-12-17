prelude
import Composites.«2».ε
import Composites.«2».ρ
import Composites.«2».Adᵢ
import Composites.«2».Adⱼ
import Composites.«2».Adₖ
import Composites.«3».κ
import Primes.Time.«2»
import Primes.Time.«1»
import Primes.Time.«3»
import Primes.Memory.i
import Primes.Time.«5»

-- Positions are successive ticks or simultaneous labels.
def Position {A : Type} : List A → Type u
  | .nil => PProd (PUnit : Type u) False
  | .cons _ rest => rest.recOn (motive := fun _ => Type u) PUnit (fun _ _ => Option)

def Cycle.State : Cycle → Type u := Position

def θ : Type := Cycle.State 2
def θ.τ : θ := none
def θ.π : θ := some PUnit.unit

def Cycle.single {P : (Cycle.State 1 : Type u) → Sort v} (a : P PUnit.unit) : ∀ t, P t :=
  PUnit.rec a

def θ.cases {P : θ → Sort u} (a : P .τ) (b : P .π) : ∀ s, P s := Option.rec a (Cycle.single b)

def θ.phases {P : Option θ → Sort u} (neutral : P none) (a : P (some .τ)) (b : P (some .π)) :
    (s : Cycle.State 3) → P s :=
  Option.rec neutral (θ.cases a b)

def θ.choose {A : Sort u} (s : θ) (τ π : A) : A := @θ.cases (fun _ => A) τ π s
def θ.label : θ → Char := θ.cases 2 3
def ε (s : θ) : θ := cond ((Composites.«2».ε s.label).beq 2) .τ .π

theorem ε_diagram :
    let label : Option θ → Char := fun | none => 1 | some s => s.label
    let phases : List (Cycle.State 3) := .cons none (.cons (some θ.τ) (.cons (some θ.π) .nil))
    Eq (phases.map (fun s => Composites.«2».ε (label s))) (phases.map (Function.comp label (Option.map ε))) := rfl

def congrArg2 {A : Sort u} {B : Sort v} {C : Sort w} {a b : A} {x y : B}
    (f : A → B → C) (h : Eq a b) (k : Eq x y) := congr (congrArg f h) k

-- Sequences and polynomials use n pairs ending at the one-tick state.
def Seq (A : Type u) : Nat → Type u := Nat.rec (Cycle.State 1) (fun _ => Prod A)

def List (A : Type u) := Sigma Nat (Seq A)
def List.nil {A : Type u} : List A := ⟨0, PUnit.unit⟩
def List.cons {A : Type u} (x : A) (xs : List A) : List A := ⟨xs.1.succ, x, xs.2⟩

def List.rec {A : Type u} {motive : List A → Sort v} (z : motive .nil)
    (step : ∀ x xs, motive xs → motive (.cons x xs)) : ∀ l, motive l
  | ⟨n, xs⟩ =>
    Nat.rec (motive := fun k => (v : Seq A k) → motive ⟨k, v⟩)
      (PUnit.rec z) (fun k ih v => step v.1 ⟨k, v.2⟩ (ih v.2)) n xs

def List.fold {A : Type u} {B : Sort v} (z : B) (step : A → List A → B → B) : List A → B := List.rec z step
def List.cases {A : Type u} {motive : List A → Sort v} (z : motive .nil)
    (step : ∀ x xs, motive (.cons x xs)) := List.rec z (fun x xs _ => step x xs)

def bySign {A : Type u} (s : Option θ) (n z p : A) : A := θ.phases (P := fun _ => A) z p n s

def isNeutral := @Option.isNone θ

def firstSign := @Option.or θ

def sparseEval {A B : Type} (op : B → B → B) (z : B) (f : A → B) : List A → B :=
  List.fold z fun x _ r => op (f x) r

/-! ## Witnesses and stages -/
def N1.Empty : Type := Cycle.State []
def N1.Unit : Type := Cycle.State 1
def N1.Unit.tt : N1.Unit := PUnit.unit

def N1.PropLift (P : Prop) : Type u := PProd (Cycle.State 1) P
def N1.PropLift.mk {P : Prop} (proof : P) : N1.PropLift P := ⟨PUnit.unit, proof⟩
def N1.PropLift.eq {A : Sort u} (a b : A) : Type v := N1.PropLift (Eq a b)

def N1.Pair := Prod

def N1.ULift (A : Type u) : Type (max u v) := Prod ((Cycle.State 1 : Type v)) A
def N1.ULift.up {A : Type u} (x : A) : N1.ULift A := ⟨PUnit.unit, x⟩

-- The two ticks select which payload is present, even across universes.
def N1.Sum (A : Type u) (B : Type v) :=
  Sigma θ (fun s => s.choose (ULift A : Type (max u v)) (ULift B : Type (max v u)))

def N1.Sum.inl {A : Type u} {B : Type v} (a : A) : N1.Sum A B := ⟨.τ, .unit, a⟩
def N1.Sum.inr {A : Type u} {B : Type v} (b : B) : N1.Sum A B := ⟨.π, .unit, b⟩
def N1.Eq (A : Type u) (a b : A) : Type u := N1.PropLift.eq a b
def N1.Eq.refl {A : Type u} {a : A} : N1.Eq A a a := ⟨.unit, rfl⟩
def N1.PropWitness {P : Sort u} (w : P) : Type v := N1.PropLift.eq w w
def N1.PropWitness.witness {P : Sort mu} {w : P} : N1.PropWitness w := ⟨.unit, rfl⟩

-- A single indexed witness opens either kind of staged result.
def Staged (s : Nat) (P : Sort u) := (_ : (N1.PropWitness s : Type)) → P
def Staged.mk {s : Nat} {P : Sort u} (p : P) : Staged s P := fun _ => p
def Staged.proof {s : Nat} {P : Sort u} (p : Staged s P) : P := p N1.PropWitness.witness

def N1.atStage (s : Nat) {P : Type u} := @Staged.mk s P

/-! ### Projections and structural induction -/
def N1.fst := @Sigma.fst
def N1.snd := @Sigma.snd
def N1.empty_elim (C : Type u) (e : Empty) : C := False.elim e.2
def N1.nat_ind (motive : Nat → Type u) (s : Nat) := @Nat.recOn motive s

def N1.Sum.cases {A : Type u} {B : Type v} {P : N1.Sum A B → Sort w}
    (left : ∀ a, P (.inl a)) (right : ∀ b, P (.inr b)) : ∀ x, P x
  | ⟨none, ⟨.unit, a⟩⟩ => left a
  | ⟨some .unit, ⟨.unit, b⟩⟩ => right b

def N1.Sum.fold {A : Type u} {B : Type v} {C : Sort w} (x : N1.Sum A B) (left : A → C) (right : B → C) : C :=
  @N1.Sum.cases A B (fun _ => C) left right x
def N1.eq_ind (A : Type u) (x : A) (motive : ∀ y, N1.Eq A x y → Type v)
    (base : motive x .refl) : ∀ y pf, motive y pf
  | _, ⟨.unit, .refl _⟩ => base
def N1.reverse {A : Type u} {x y : A} (h : N1.Eq A x y) : N1.Eq A y x := ⟨h.1, h.2.symm⟩
def N1.mapEq {A : Type u} {B : Type v} (f : A → B) {x y : A} (h : N1.Eq A x y) : N1.Eq B (f x) (f y) :=
  ⟨.unit, congrArg f h.2⟩

def N1.chain {A : Type u} {x y z : A} (h : Eq A x y) (k : Eq A y z) : Eq A x z := ⟨h.1, h.2.trans k.2⟩

def Same {A} := N1.Eq A
def splitSum := @N1.Sum.cases
def Sum := N1.Sum
def Void := N1.Empty
def abort {C} := N1.empty_elim C

def Polar : Type (u + 1) := Sigma (Type u) fun P => Sigma (Type u) fun R => P → R → Void

/-! ## Constructive arithmetic and proof by reflection -/
def Refutation (P : Type u) := P → Void
def Not0 : Type → Type := Refutation
def one_nat : Nat := 1
def E := N1.Eq Nat

def ind := @Nat.rec
def chain := @N1.chain
def rev := @N1.reverse
def ap := @N1.mapEq
def refl := @N1.Eq.refl
def up := @N1.mapEq Nat Nat Nat.succ

def clash := @Nat.noConfusion

def iterate a b (f : Nat → Nat) := N1.nat_ind (fun _ => Nat) a b (fun _ => f)
def add a b := iterate a b Nat.succ
def mul a b := iterate a 0 (add b)

def add_zero_r : ∀ a, E (add a 0) a := ind refl (fun _ => up)
def add_succ_r : ∀ a b : Nat, E (add a b.succ) (add a b).succ :=
  ind (fun _ => refl) (fun _ ih b => up (ih b))
def add_assoc : ∀ a b c, E (add (add a b) c) (add a (add b c)) :=
  ind (fun _ _ => refl) (fun _ ih b c => up (ih b c))
def mul_one_l : ∀ n, E (mul 1 n) n := add_zero_r
def mul_one_r : ∀ n, E (mul n 1) n := add_zero_r

def mul_dist_l : ∀ a b c, E (mul (add a b) c) (add (mul a c) (mul b c)) :=
  ind (fun _ _ => refl) fun _ ih b c =>
    chain (ap (add c) (ih b c)) (rev (add_assoc _ _ _))

def mul_assoc : ∀ a b c, E (mul (mul a b) c) (mul a (mul b c)) :=
  ind (fun _ _ => refl) fun _ ih b c =>
    chain (mul_dist_l _ _ _) (ap (add _) (ih b c))

def Divides d n := Sigma Nat fun q => E (mul q d) n
def div_refl n : Divides n n := ⟨1, mul_one_l n⟩
def div_one n : Divides 1 n := ⟨n, mul_one_r n⟩
def div_zero d : Divides d 0 := ⟨0, refl⟩
def div_trans a b c (h : Divides a b) (k : Divides b c) : Divides a c :=
  ⟨mul k.1 h.1, chain (mul_assoc _ _ _) (chain (ap (mul _) h.2) k.2)⟩

def LE m n := Sigma Nat fun k => E (add k m) n
def GtOne := LE 2
def Prime (p : Nat) := Prod (GtOne p) (∀ d, Divides d p → Sum (E d 1) (E d p))

def pred_nat : Nat → Nat := ind 0 (fun k _ => k)
def succ_inj_sym (a b : Nat) (h : E a.succ b.succ) := ap pred_nat h

def add_cancel_l : ∀ c a b, E (add c a) (add c b) → E a b :=
  ind (fun _ _ => id) (fun _ ih a b h => ih a b (ap pred_nat h))

def add_comm : ∀ a b, E (add a b) (add b a) := ind (fun b => rev (add_zero_r b)) fun k ih b =>
    chain (up (ih b)) (rev (add_succ_r b k))
def shape p (h : GtOne p) : E p h.1.succ.succ := chain (rev h.2) (add_comm h.1 2)
def prime_non_degeneracy (p : Nat) (prime : Prime p) : Prod (Not0 (E p 0)) (Not0 (E p 1)) :=
  let shape := (shape p prime.1).2
  ⟨fun e => clash (e.2.symm.trans shape), fun e => clash (congrArg pred_nat (e.2.symm.trans shape))⟩

def mul_zero_r : ∀ a, E (mul a 0) 0 := ind refl (fun _ => id)
def AssocLaw (op : Nat → Nat → Nat) := ∀ x y z, E (op (op x y) z) (op x (op y z))

def swap_of_comm (op : Nat → Nat → Nat) (assoc : AssocLaw op) (comm : ∀ a b, E (op a b) (op b a)) (a b c : Nat) := chain (rev (assoc a b c))
      (chain (ap (op · c) (comm a b)) (assoc b a c))

def add_swap := swap_of_comm add add_assoc add_comm

def mul_succ_r : ∀ a b : Nat, E (mul a b.succ) (add a (mul a b)) :=
  ind (fun _ => refl) fun _ ih b =>
    up (chain (ap (add b) (ih b)) (add_swap _ _ _))
def mul_comm : ∀ a b, E (mul a b) (mul b a) := ind (fun b => rev (mul_zero_r b)) fun k ih b =>
    chain (ap (add b) (ih b)) (rev (mul_succ_r b k))

def mul_cancel_r_pos (c : Nat) : ∀ a b, E (mul a c.succ) (mul b c.succ) → E a b
  | 0,0,_ => refl
  | 0,.succ _,h => clash h.2
  | .succ _,0,h => clash h.2
  | .succ i,.succ j,h => up (mul_cancel_r_pos c i j (add_cancel_l c.succ _ _ h))

def mul_cancel_l (c a b : Nat) (h : E (mul c.succ a) (mul c.succ b)) : E a b :=
  mul_cancel_r_pos c a b (chain (mul_comm _ _) (chain h (mul_comm _ _)))
def reflectAt (op : Nat → Nat → Nat) (z : Nat) (unit : ∀ a, E (op a z) a)
    (a b : Nat) (h : ∀ x, E (op a x) (op b x)) := chain (rev (unit a)) (chain (h z) (unit b))
def cayley_add_reflect := reflectAt add 0 add_zero_r
def cayley_mul_reflect := reflectAt mul 1 mul_one_r

-- Keep the remainder first so one more tick reduces by definition.
def Division a d := Sigma Nat fun q => Sigma Nat fun r => Prod (LE r d) (E a (add r (mul q d.succ)))
def division_step a d : Division a d → Division a.succ d
  | ⟨q,_,⟨0,e⟩,h⟩ => ⟨q.succ,0,⟨d,add_zero_r d⟩, up (chain h (ap (add · _) e))⟩
  | ⟨q,r,⟨.succ k,e⟩,h⟩ => ⟨q,r.succ,⟨k,chain (add_succ_r k r) e⟩, up h⟩
def euclid_div a d : Division a d :=
  ind (motive := (Division · d)) ⟨0,0,⟨d,add_zero_r d⟩,refl⟩ (division_step · d) a

def LT i n := Sigma Nat (fun g => E (add g i).succ n)
def Dec (P : Type) := Sum P (Not0 P)

def split_le (i n : Nat) : LE i n → Sum (E i n) (LT i n)
  | ⟨0, h⟩ => .inl h
  | ⟨.succ g, h⟩ => .inr ⟨g, h⟩

def lt_succ_le (i n : Nat) (l : LT i n.succ) : LE i n := ⟨l.1, succ_inj_sym _ _ l.2⟩
def extendTable {P : Nat → Type} {n : Nat} (prev : ∀ i, LT i n → P i) (now : P n) (i : Nat) (h : LE i n) : P i :=
  (split_le i n h).fold (fun e => e.2.symm ▸ now) (prev i)

def strong_ind (P : Nat → Type) (step : ∀ n, (∀ i, LT i n → P i) → P n) (n : Nat) :=
  step n (N1.nat_ind (fun k => ∀ i, LT i k → P i) n (fun _ h => clash h.2.2)
    (fun k ih i h => extendTable ih (step k ih) i (lt_succ_le i k h)))

def Scan (P : Nat → Type) (n : Nat) := N1.Sum
  (Sigma Nat fun i => Prod (LE i n) (Prod (P i) (∀ j, LT j i → Not0 (P j)))) (∀ i, LE i n → Not0 (P i))
def bounded_minimum (P : Nat → Type) (dec : ∀ i, Dec (P i)) (n : Nat) : Scan P n :=
  let visit (k : Nat) (prev : ∀ i, LT i k → Not0 (P i)) : Scan P k :=
    (dec k).fold (fun p => .inl ⟨k, ⟨0, refl⟩, p, prev⟩) (fun np => .inr (extendTable prev np))
  N1.nat_ind (Scan P) n (visit 0 (fun _ l => clash l.2.2)) fun k ih =>
    ih.fold (fun ⟨i, ⟨g, h⟩, rest⟩ => .inl ⟨i, ⟨g.succ, up h⟩, rest⟩)
      (fun miss => visit k.succ (fun i l => miss i (lt_succ_le i k l)))

def raise (l : LT a b) : LT a.succ b.succ :=
  ⟨l.1, up (chain (add_succ_r l.1 a) l.2)⟩
def lt_ne (l : LT a b) (e : E a b) : Void :=
  clash (add_cancel_l a 0 l.1.succ ((add_zero_r a).2.symm ▸
    chain e (chain (rev l.2) (add_comm l.1.succ a)))).2
def finite_no_self_succ n : Refutation (E n.succ n) := fun e => lt_ne ⟨0, e⟩ (refl (a := n))

def order a b (s : Option θ) := bySign s (LT a b) (E a b) (LT b a)
def NatComparison a b := Sigma (Option θ) (order a b)
def natSign : Nat → Nat → Option θ :=
  ind (ind .none (fun _ _ => .some .π)) fun _ next => ind (.some .τ) (fun j _ => next j)
def natOrder : ∀ a b, order a b (natSign a b) :=
  ind (ind refl (fun j _ => ⟨j,up (add_zero_r j)⟩)) fun a ih =>
    ind ⟨a,up (add_zero_r a)⟩ fun b _ =>
      θ.phases (P := fun t => order a b t → order a.succ b.succ t) up raise raise _ (ih b)
def natCompare a b : NatComparison a b := ⟨natSign a b,natOrder a b⟩

def natSign_reverse : ∀ a b, N1.Eq (Option θ) (natSign b a) (Option.map ε (natSign a b))
  | 0,0 | 0,.succ _ | .succ _,0 => refl
  | .succ i,.succ j => natSign_reverse i j

def NatComparison.fold {a b} {C : Sort u} (c : NatComparison a b)
    (lt : LT a b → C) (eq : E a b → C) (gt : LT b a → C) : C :=
  θ.phases (P := fun s => order a b s → C) eq gt lt c.1 c.2

def nat_dec (a b : Nat) : Dec (E a b) :=
  (natCompare a b).fold (fun h => .inr (lt_ne h)) N1.Sum.inl (fun h => .inr fun e => lt_ne h (rev e))
def quotBound (d n q : Nat) (h : E (mul q d.succ) n) : LE q n :=
  ⟨mul q d, chain (add_comm _ _) (chain (rev (mul_succ_r q d)) h)⟩

def dec_divides : ∀ d n, Dec (Divides d n)
  | 0, n => (nat_dec 0 n).fold (fun e => .inl ⟨0, e⟩)
      (fun ne => .inr fun ⟨q, h⟩ => ne (chain (rev (mul_zero_r q)) h))
  | .succ k, n =>
    let scan := bounded_minimum (fun q => E (mul q k.succ) n) (fun q => nat_dec (mul q k.succ) n) n
    scan.fold (fun ⟨q, _, h, _⟩ => .inl ⟨q, h⟩)
      (fun miss => .inr fun ⟨q, h⟩ => miss q (quotBound k n q h) h)

def divBound (d k : Nat) : Divides d k.succ → LE d k.succ
  | ⟨0, h⟩ => clash h.2
  | ⟨.succ q, h⟩ => ⟨mul q d, chain (add_comm _ _) h⟩

def lower {i j : Nat} (l : LT i.succ j.succ) : LT i j :=
  ⟨l.1, chain (rev (add_succ_r l.1 i)) (succ_inj_sym _ _ l.2)⟩
def exists_prime_divisor (k : Nat) : Sigma Nat (fun p => Prod (Prime p) (Divides p k.succ.succ)) :=
  let n := k.succ.succ
  let scan := bounded_minimum (fun i => Divides i.succ.succ n) (fun i => dec_divides i.succ.succ n) k
  scan.fold (fun ⟨i, _, hit, earlier⟩ => ⟨i.succ.succ, ⟨⟨i, add_comm i 2⟩, fun
    | 0, ⟨q,h⟩ => clash ((mul_zero_r q).2.symm.trans h.2)
    | .succ 0, _ => .inl refl
    | .succ (.succ j), h => (split_le _ _ (divBound _ i.succ h)).fold N1.Sum.inr
      (fun l => abort (earlier j (lower (lower l)) (div_trans _ _ _ h hit)))⟩, hit⟩)
    (fun miss => abort (miss k ⟨0, refl⟩ (div_refl n)))

-- A factor carries its own certificate of primality.
def Factors := List (Sigma Nat Prime)
def product : Factors → Nat := List.fold 1 (fun p _ n => mul n p.1)
def Factorization (n : Nat) := Sigma Factors (fun v => E (product v) n)

def nonzero n := Not0 (E n 0)

def factor_nonzero : ∀ n, nonzero n → Factorization n :=
  strong_ind (fun n => nonzero n → Factorization n) fun
    | 0, _, nz => abort (nz refl)
    | .succ 0, _, _ => ⟨.nil, refl⟩
    | .succ (.succ k), smaller, _ =>
      match exists_prime_divisor k with
      | ⟨_, _, 0, h⟩ => clash h.2
      | ⟨p, prime, .succ u, h⟩ =>
        let w := prime.1.1
        let bound := quotBound w.succ k.succ.succ u.succ ((shape p prime.1).2 ▸ h)
        let ⟨v, prod⟩ := smaller u.succ ⟨add w (mul u w.succ), bound.2⟩ (fun e => clash e.2)
        ⟨.cons ⟨p, prime⟩ v, chain (ap (mul · p) prod) h⟩

def fta_existence (k : Nat) := factor_nonzero k.succ (fun e => clash e.2)
def cancel_blocks (d g : Nat) : ∀ v q, E (mul q d) (add (mul v d) g) → Divides d g
  | 0,q,h => ⟨q,h⟩
  | .succ _,0,h => ⟨0,(split_le g 0 ⟨_,rev h⟩).fold rev (fun l => clash l.2.2)⟩
  | .succ i,.succ j,h => cancel_blocks d g i j (add_cancel_l d _ _ (chain h (add_assoc _ _ _)))

def binary (op : Nat → Nat → Nat) {a b c d} (h : E a b) (k : E c d) :=
  chain (ap (op · c) h) (ap (op b) k)

def mul_dist_r c x y :=
  chain (mul_comm c (add x y)) (chain (mul_dist_l x y c)
    (binary add (mul_comm x c) (mul_comm y c)))

def Bezout (a b g : Nat) := Sigma Nat fun u => Sigma Nat fun v =>
  Sum (E (mul u a) (add (mul v b) g)) (E (mul v b) (add (mul u a) g))

def Common a b g := Prod (Divides g a) (Divides g b)
def Greatest a b g := ∀ d, Common a b d → Divides d g
def GCD (a b : Nat) := Sigma Nat fun g => Prod (Common a b g) (Prod (Greatest a b g) (Bezout a b g))

-- Scaling one Bézout identity gives the greatest-divisor property and Euclid’s lemma.
def scaleBezout {a b g d c} (bez : Bezout a b g) (da : Divides d (mul a c))
    (db : Divides d (mul b c)) : Divides d (mul g c) :=
  let ⟨u, v, gap⟩ := bez
  let scale (x k : Nat) (dx : Divides d (mul x c)) := div_trans d _ _ dx ⟨k, rev (mul_assoc k x c)⟩
  let diff {x y : Nat} (dx : Divides d (mul x c)) (dy : Divides d (mul y c)) (e : E x (add y g)) :=
    cancel_blocks d (mul g c) dy.1 dx.1 (dx.2.2.symm ▸ dy.2.2.symm ▸ chain (ap (mul · c) e) (mul_dist_l y g c))
  let X := scale a u da
  let Y := scale b v db
  gap.fold (diff X Y) (diff Y X)

def translate {c x y X Y g} (hx : E X (add c x)) (hy : E Y (add c y))
    (h : E x (add y g)) : E X (add Y g) :=
  hx.2.symm ▸ hy.2.symm ▸ chain (ap (add c) h) (rev (add_assoc c y g))

def euclid_gcd_bezout (a b : Nat) : GCD a b :=
  strong_ind (fun k => ∀ t, GCD t k) (fun
    | 0, _, t => ⟨t, ⟨div_refl t, div_zero t⟩, (fun _ h => h.1), 1, 0, .inl (mul_one_l t)⟩
    | .succ d, rec, t =>
      let b := d.succ
      let ⟨q,r,⟨gap,bound⟩,e⟩ := euclid_div t d
      let h := chain e (add_comm _ _)
      let ⟨g, ⟨gb, gr⟩, _, u, v, sub⟩ := rec r ⟨gap, up bound⟩ b
      let hx := mul_dist_l (mul v q) u b
      let hy : E (mul v t) (add (mul (mul v q) b) (mul v r)) :=
        h.2.symm ▸ (mul_assoc v q b).2.symm ▸ mul_dist_r v (mul q b) r
      let bez : Bezout t b g := ⟨v, add (mul v q) u, sub.fold
        (fun e => .inr (translate hx hy e)) (fun e => .inl (translate hy hx e))⟩
      let ga : Divides g t := ⟨add (mul q gb.1) gr.1, chain (mul_dist_l _ _ g)
        (chain (binary add (chain (mul_assoc _ _ _) (ap (mul q) gb.2)) gr.2) (rev h))⟩
      ⟨g, ⟨ga, gb⟩, (fun d ⟨x, y⟩ => (mul_one_r g).2 ▸ scaleBezout (c := 1) (d := d) bez
        ((mul_one_r t).2.symm ▸ x) ((mul_one_r b).2.symm ▸ y)), bez⟩) b a

def product_swap u p b :=
  chain (mul_assoc u p b) (chain (ap (mul u) (mul_comm p b)) (rev (mul_assoc u b p)))

def euclid_lemma (p a b : Nat) (prime : Prime p) (h : Divides p (mul a b)) :
    Sum (Divides p a) (Divides p b) :=
  let ⟨g, ⟨gp, ga⟩, _, bez⟩ := euclid_gcd_bezout p a
  (prime.2 g gp).fold (fun e => .inr ((mul_one_l b).2 ▸ e.2 ▸ scaleBezout bez ⟨b, mul_comm b p⟩ h))
    (fun e => .inl (e.2 ▸ ga))

def indicator t p := cond (isNeutral (natSign t p)) 1 0
def count (t : Nat) : Factors → Nat := List.fold 0 (fun p _ n => add (indicator t p.1) n)

def nonunit (p : Nat) (prime : Prime p) (h : Divides p 1) : Void :=
  let ⟨k,e⟩ := divBound p 0 h
  clash (congrArg pred_nat (chain (rev (ap (add · k) (shape p prime.1))) (chain (add_comm _ _) e)).2)

def Removed (p : Nat) (v : Factors) := Sigma Factors fun w =>
  Prod (E (product v) (mul (product w) p)) (∀ t, E (count t v) (add (indicator t p) (count t w)))

def remove_prime (p : Nat) (hp : Prime p) : ∀ v, Divides p (product v) → Removed p v :=
  List.rec (fun h => abort (nonunit p hp h)) fun ⟨q,hq⟩ v ih h =>
    (euclid_lemma p (product v) q hp h).fold (fun dt =>
      let ⟨w,prod,counts⟩ := ih dt
      ⟨.cons ⟨q,hq⟩ w, chain (ap (mul · q) prod) (product_swap _ _ _),
        fun t => chain (ap (add _) (counts t)) (add_swap _ _ _)⟩)
      (fun dh => (hq.2 p dh).fold (fun e => abort ((prime_non_degeneracy p hp).2 e))
        (fun e => e.2.symm ▸ (⟨v,refl,fun _ => refl⟩ : Removed q (.cons ⟨q,hq⟩ v))))

def SameMultiset (v w : Factors) := ∀ t, E (count t v) (count t w)
def fta_uniqueness : ∀ v w, E (product v) (product w) → SameMultiset v w :=
  List.rec (List.cases (fun _ _ => refl) (fun ⟨p,hp⟩ w h => abort (nonunit p hp ⟨product w, rev h⟩)))
    fun ⟨p,hp⟩ v ih w h =>
      let ⟨z,prod,counts⟩ := remove_prime p hp w ⟨product v,h⟩
      let eq := mul_cancel_r_pos hp.1.1.succ _ _ ((shape p hp.1).2 ▸ chain h prod)
      fun t => chain (ap (add _) (ih z eq t)) (rev (counts t))

-- A polynomial is an ordered sum of ordered products. Repetitions record multiplicity.
def Mono := List Nat
def Poly := List Mono
def monoSign : Mono → Mono → Option θ :=
  List.fold (List.cases .none (fun _ _ => .some .π)) fun a _ next =>
    List.cases (.some .τ) fun b bs => firstSign (natSign a b) (next bs)

-- Equal keys retain both factors in a monomial, but combine coefficients in a sum.
def sparseMerge {A : Type} (cmp : A → A → Option θ) (join : A → A → List A → List A) :
    List A → List A → List A :=
  List.fold id fun x xs left => List.fold (.cons x xs) fun y ys right =>
    bySign (cmp x y) (.cons x (left (.cons y ys))) (join x y (left ys)) (.cons y right)

def bySign_sound {A : Type} (P : A → Type) {neg zero pos : A} :
    (p : Option θ) → P neg → (Eq p .none → P zero) → P pos → P (bySign p neg zero pos) :=
  θ.phases (fun _ h _ => h rfl) (fun _ _ h => h) (fun h _ _ => h)

def sparseMerge_sound {A R : Type} (Equal : R → R → Type) (same : ∀ a, Equal a a)
    (sym : ∀ {x y}, Equal x y → Equal y x) (via : ∀ {x y z}, Equal x y → Equal y z → Equal x z)
    (op : R → R → R)
    (lift : ∀ {a b c d}, Equal a c → Equal b d → Equal (op a b) (op c d))
    (assoc : ∀ a b c, Equal (op (op a b) c) (op a (op b c)))
    (comm : ∀ a b, Equal (op a b) (op b a))
    (z : R) (unit : ∀ a, Equal (op z a) a)
    (f : A → R) (cmp : A → A → Option θ) (join : A → A → List A → List A)
    (both : ∀ x y r, Eq (cmp x y) none →
      Equal (sparseEval op z f (join x y r)) (op (op (f x) (f y)) (sparseEval op z f r))) :
    ∀ a b, Equal (sparseEval op z f (sparseMerge cmp join a b))
      (op (sparseEval op z f a) (sparseEval op z f b)) :=
  have swap (a b c : R) : Equal (op a (op b c)) (op b (op a c)) :=
    via (sym (assoc _ _ _)) (via (lift (comm a b) (same _)) (assoc _ _ _))
  have pair (a b c d : R) : Equal (op (op a b) (op c d)) (op (op a c) (op b d)) :=
    via (assoc _ _ _) (via (lift (same _) (swap b c d)) (sym (assoc _ _ _)))
  List.rec (fun _ => sym (unit _)) fun x xs left =>
    let ev := sparseEval op z f
    let a := ev (.cons x xs)
    List.rec (sym (via (comm a z) (unit _))) fun y ys right =>
      let b := List.cons y ys
      bySign_sound (fun r => Equal (ev r) (op a (ev b))) (cmp x y)
        (via (lift (same _) (left b)) (sym (assoc _ _ _)))
        (fun h => via (both x y _ h)
          (via (lift (same _) (left ys)) (pair _ _ _ _)))
        (via (lift (same _) right) (swap _ _ _))

def together {A} (x y : A) (t : List A) := List.cons x (.cons y t)
def merge (cmp : A → A → Option θ) := sparseMerge cmp together
def merge_sound (cmp : A → A → Option θ) op z (v : A → Nat) (unit : ∀ a, E (op z a) a)
    (assoc : AssocLaw op) (comm : ∀ a b, E (op a b) (op b a)) :=
  sparseMerge_sound E (fun _ => refl) rev chain op (binary op) assoc comm z unit v cmp together
    fun _ _ _ _ => rev (assoc _ _ _)

-- Extend a function on monomials linearly. Applying this twice gives multiplication.
def poly_eval (rho : Nat → Nat) := sparseEval add 0 (sparseEval mul 1 rho)
def extend := sparseEval (A := Mono) (merge monoSign) .nil
def poly_mul (p q : Poly) := extend (fun x => extend (fun y => .cons (merge natSign y x) .nil) q) p

-- A depth bound gives structural recursion for every finite expression.
-- Atoms are 0, 1, or an arbitrary variable. Internal nodes are sums or products.
def Atom := Sum θ Nat
def Expr : Nat → Type := ind Atom fun _ A => Sum Atom (Sum (Prod A A) (Prod A A))

def expr_fold (C : Type) (atom : Atom → C) (plus times : C → C → C) : ∀ n, Expr n → C :=
  ind atom fun k recEval =>
    let apply (f : C → C → C) (p : Prod (Expr k) (Expr k)) := f (recEval p.1) (recEval p.2)
    splitSum atom (splitSum (apply plus) (apply times))

def eval (rho : Nat → Nat) := expr_fold Nat (splitSum (θ.cases 1 0) rho) add mul
def atom_norm : Atom → Poly := splitSum (θ.cases (.cons .nil .nil) .nil) (fun i => .cons (.cons i .nil) .nil)
def norm := expr_fold Poly atom_norm (merge monoSign) poly_mul

def poly_mul_sound (rho : Nat → Nat) (a b : Poly) : E (poly_eval rho (poly_mul a b)) (mul (poly_eval rho a) (poly_eval rho b)) :=
  let v := sparseEval mul 1 rho
  have plus := merge_sound monoSign add 0 v (fun _ => refl) add_assoc add_comm
  have linear (f : Mono → Poly) (k : Nat) (h : ∀ x, E (poly_eval rho (f x)) (mul (v x) k)) :
      ∀ p, E (poly_eval rho (extend f p)) (mul (poly_eval rho p) k) :=
    List.rec refl fun x _ ih =>
      chain (plus _ _) (chain (binary add (h x) ih) (rev (mul_dist_l _ _ _)))
  have product := merge_sound natSign mul 1 rho mul_one_l mul_assoc mul_comm
  linear _ _ (fun x => chain (linear (fun y => .cons (merge natSign y x) .nil) (v x)
      (fun y => chain (add_zero_r _) (product y x)) b) (mul_comm _ _)) a

def norm_sound (rho : Nat → Nat) : ∀ n (e : Expr n), E (poly_eval rho (norm n e)) (eval rho n e) :=
  let v := sparseEval mul 1 rho
  have atom : ∀ z, E (poly_eval rho (atom_norm z)) (eval rho 0 z) :=
    splitSum (θ.cases refl refl) fun i => chain (add_zero_r _) (mul_one_r (rho i))
  have plus := merge_sound monoSign add 0 v (fun _ => refl) add_assoc add_comm
  have times := poly_mul_sound rho

  ind atom fun _ ih => splitSum atom (splitSum
    (fun p => chain (plus _ _) (binary add (ih p.1) (ih p.2)))
    (fun p => chain (times _ _) (binary mul (ih p.1) (ih p.2))))

def semiring_reflection (i j : Nat) (e : Expr i) (f : Expr j)
    (h : Same (norm i e) (norm j f)) (rho : Nat → Nat) : E (eval rho i e) (eval rho j f) :=
  chain (rev (norm_sound rho i e)) (chain (ap (poly_eval rho) h) (norm_sound rho j f))

def cayley_add_comp := add_assoc
def cayley_mul_comp := mul_assoc

/-! ## Arithmetic witnesses -/

def N1.witness {A : Sort u} (x : A) : (N1.PropWitness x : Type) := N1.PropWitness.witness

-- A bundle's type is the product of the statements of its witnesses.
def N1.statement {A : Type u} (_ : A) := A

-- Cancellation, division, prime factorization and uniqueness of multiplicities.
def PrimeArithmetic_witness := (add_cancel_l, mul_cancel_l, euclid_div, dec_divides,
  exists_prime_divisor, euclid_gcd_bezout, euclid_lemma, fta_existence, fta_uniqueness)

def PrimeArithmetic := N1.statement PrimeArithmetic_witness
def PrimeArithmetic_witness_staged := N1.atStage 8 PrimeArithmetic_witness

def PolynomialReflection_witness := (cayley_add_comp, cayley_mul_comp, cayley_add_reflect,
  cayley_mul_reflect, norm_sound, semiring_reflection)
def PolynomialReflection := N1.statement PolynomialReflection_witness
def PolynomialReflection_witness_staged := N1.atStage 8 PolynomialReflection_witness

/-! ## Finite rooms and Hilbert’s hotel -/
def Iso (A B : Type u) := Sigma (A → B) fun f => Sigma (B → A) fun g =>
  Prod (∀ a, N1.Eq A (g (f a)) a) (∀ b, N1.Eq B (f (g b)) b)
def Equivalent (A : Type u) (B : Type v) := Prod (A → B) (B → A)
def nno_rec (X : Type u) (z : X) (step : X → X) : Nat → X := ind z (fun _ => step)

def nno_universal (X : Type u) (z : X) (step : X → X) :
    Sigma (Nat → X) fun f => Prod (Same (f 0) z)
      (Prod (∀ n : Nat, N1.Eq X (f n.succ) (step (f n)))
        (∀ g : Nat → X, N1.Eq X (g 0) z → (∀ n : Nat, N1.Eq X (g n.succ) (step (g n))) →
          ∀ n, N1.Eq X (g n) (f n))) :=
  ⟨nno_rec X z step, refl, fun _ => refl, fun _ start next =>
    ind start (fun k ih => chain (next k) (ap step ih))⟩

def epsilon_twice : ∀ s, N1.Eq θ (ε (ε s)) s := θ.cases refl refl
def position_period (s : θ) (n : Nat) := epsilon_twice (nno_rec θ s ε n)
def polarity_basis (P : θ → Type u) (closed : ∀ s, P s → P (ε s)) : Equivalent (∀ s, P s) (P .τ) :=
  ⟨fun all => all .τ, fun seed => θ.cases seed (closed .τ seed)⟩

def Extra := Sum N1.Unit
def Rooms := nno_rec Type Void Extra
def Rooms.head {A : Type} : Extra A := N1.Sum.inl N1.Unit.tt
def Rooms.tail {A : Type} (a : A) : Extra A := N1.Sum.inr a
def Rooms.split {A : Type} {P : Extra A → Type u}
    (h : P Rooms.head) (t : ∀ a, P (Rooms.tail a)) : ∀ x, P x :=
  splitSum (Cycle.single h) t
def Rooms.cases {A : Type} (P : Extra A → Type u) (x) (h : P Rooms.head)
    (t : ∀ a, P (Rooms.tail a)) : P x := Rooms.split h t x

def Rooms.delete {A : Type} (r : Extra A) : (x : Extra A) → Not0 (Same x r) → A :=
  Rooms.split (Rooms.split (P := fun z => Not0 (Same Rooms.head z) → A)
    (fun h => abort (h refl)) (fun a _ => a) r) (fun a _ => a)
def Rooms.delete_injective {A : Type} : (r x y : Extra A) →
    (hx : Not0 (Same x r)) → (hy : Not0 (Same y r)) →
    (h : N1.Eq A (Rooms.delete r x hx) (Rooms.delete r y hy)) → N1.Eq _ x y :=
  Rooms.split
    (Rooms.split (fun _ hx => abort (hx refl)) fun _ =>
      Rooms.split (fun _ hy => abort (hy refl)) (fun _ _ _ => ap Rooms.tail))
    (fun _ => Rooms.split
      (Rooms.split (fun _ _ _ => refl) fun _ _ hy h => abort (hy (ap Rooms.tail (rev h))))
      (fun _ => Rooms.split (fun hx _ h => abort (hx (ap Rooms.tail h))) (fun _ _ _ => ap Rooms.tail)))

def finite_no_embedding : ∀ (n : Nat) (f : Rooms n.succ → Rooms n),
    (inj : ∀ x y, N1.Eq _ (f x) (f y) → N1.Eq _ x y) → Void :=
  ind (fun f _ => f Rooms.head) fun k ih f inj =>
    let A := Rooms k.succ
    let reflect := fun (x : A) y (e : N1.Eq _ (f (Rooms.tail x)) (f y)) =>
      N1.eq_ind _ (Rooms.tail x) (fun z _ => N1.Sum.fold z (fun _ => Void) (N1.Eq A x))
        refl y (inj _ _ e)
    let away := fun x => reflect x Rooms.head
    ih (fun x => Rooms.delete (f Rooms.head) (f (Rooms.tail x)) (away x)) fun x y e =>
      reflect x (Rooms.tail y) (Rooms.delete_injective _ _ _ (away x) (away y) e)

def finite_no_hotel (n : Nat) : Iso (Rooms n.succ) (Rooms n) → Void
  | ⟨f, g, left, _⟩ => finite_no_embedding n f fun x y h =>
    chain (rev (left x)) (chain (ap g h) (left y))

def hh_to : Extra Nat → Nat := Rooms.split 0 Nat.succ
def hh_from : Nat → Extra Nat := ind Rooms.head (fun n _ => Rooms.tail n)
def hilbert_hotel_iso : Iso (Extra Nat) Nat :=
  ⟨hh_to, hh_from, Rooms.split refl (fun _ => refl),
    ind refl (fun _ _ => refl)⟩
def disprove_cardinal_cancellation (cancel : ∀ X : Type, Refutation (Iso (Extra X) X)) :=
  cancel Nat hilbert_hotel_iso

def liftEq := @N1.PropLift.mk

/-! ## Signed fractions -/
-- ((p,n),k) represents (p − n)/(k + 1). Cross multiplication compares values
-- without reducing either fraction or choosing a signed normal form.
def Rat := Prod (Prod Nat Nat) Nat
def Rat.p (x : Rat) := x.1.1
def Rat.n (x : Rat) := x.1.2
def Rat.d (x : Rat) := x.2.succ
def Rat.zero : Rat := ⟨⟨0,0⟩,0⟩
def Rat.one : Rat := ⟨⟨1,0⟩,0⟩
def Rat.neg (x : Rat) : Rat := ⟨⟨x.n,x.p⟩,x.2⟩
def Rat.join (x y : Rat) (a b : Nat) : Rat := ⟨⟨a,b⟩, pred_nat (mul x.d y.d)⟩
def Rat.sum (x y : Rat) := x.join y (add (mul x.p y.d) (mul y.p x.d)) (add (mul x.n y.d) (mul y.n x.d))
def Rat.prod (x y : Rat) := x.join y (add (mul x.p y.p) (mul x.n y.n)) (add (mul x.p y.n) (mul x.n y.p))
def Rat.cross (x y : Rat) := add (mul x.p y.d) (mul y.n x.d)
def Rat.Eqv (x y : Rat) := E (x.cross y) (y.cross x)
def Rat.same x : Eqv x x := refl
def Rat.symm (h : Eqv x y) : Eqv y x := rev h

-- Track certifies a natural expression. Form tracks all three coordinates of a fraction.
def Track (r : Nat → Nat) := Sigma Poly fun p => Sigma Nat fun n => E (poly_eval r p) n
def Track.var (r : Nat → Nat) (i : Nat) : Track r := ⟨atom_norm (.inr i), r i, norm_sound r 0 (.inr i)⟩
def Track.plus {r} (x y : Track r) : Track r := ⟨merge monoSign x.1 y.1, add x.2.1 y.2.1, chain
  (merge_sound monoSign add 0 (sparseEval mul 1 r) (fun _ => refl) add_assoc add_comm _ _) (binary add x.2.2 y.2.2)⟩

def Track.times {r} (x y : Track r) : Track r := ⟨poly_mul x.1 y.1, mul x.2.1 y.2.1, chain
  (poly_mul_sound r _ _) (binary mul x.2.2 y.2.2)⟩
def Track.check {r} (x y : Track r) (h : Same x.1 y.1) : E x.2.1 y.2.1 :=
  chain (rev x.2.2) (chain (ap (poly_eval r) h) y.2.2)
def Form (r : Nat → Nat) := Prod (Prod (Track r) (Track r)) (Track r)
def Form.var (r : Nat → Nat) (i : Nat) : Form r := ⟨⟨Track.var r i, Track.var r i.succ⟩, Track.var r i.succ.succ⟩
def Form.neg {r} (x : Form r) : Form r := ⟨⟨x.1.2,x.1.1⟩,x.2⟩
def Form.cross {r} (x y : Form r) := (x.1.1.times y.2).plus (y.1.2.times x.2)
def Form.sum {r} (x y : Form r) : Form r := ⟨⟨x.cross y.neg,x.neg.cross y⟩,x.2.times y.2⟩
def Form.prod {r} (x y : Form r) : Form r :=
  let f (z : Form r) := (x.1.1.times z.1.1).plus (x.1.2.times z.1.2)
  ⟨⟨f y,f y.neg⟩,x.2.times y.2⟩
def Form.check {r} (x y : Form r) := Track.check (x.cross y) (y.cross x)
def assign {A : Type} (x : A) (r : Nat → A) : Nat → A := ind x (fun i _ => r i)
def Rat.bind (x : Rat) (r : Nat → Nat) := assign x.p (assign x.n (assign x.d r))

def Form.const (r : Nat → Nat) (s : θ) : Form r :=
  let f (t : θ) : Track r := ⟨atom_norm (.inl t), eval r 0 (.inl t), norm_sound r 0 (.inl t)⟩
  ⟨⟨f s, f .π⟩, f .τ⟩
def Rat.env a b c := bind a (bind b (bind c (fun _ => 0)))
def Rat.prove a b c (f g : let r := env a b c
    Form r → Form r → Form r → Form r) :=
  Form.check (f (.var _ 0) (.var _ 3) (.var _ 6)) (g (.var _ 0) (.var _ 3) (.var _ 6))
def Rat.sum_comm (a b : Rat) : Eqv (a.sum b) (b.sum a) :=
  prove a b zero (fun x y _ => x.sum y) (fun x y _ => y.sum x) refl
def Rat.prod_comm (a b : Rat) : Eqv (a.prod b) (b.prod a) :=
  prove a b zero (fun x y _ => x.prod y) (fun x y _ => y.prod x) refl
def Rat.sum_assoc (a b c : Rat) : Eqv ((a.sum b).sum c) (a.sum (b.sum c)) :=
  prove a b c (fun x y z => (x.sum y).sum z) (fun x y z => x.sum (y.sum z)) refl
def Rat.prod_assoc (a b c : Rat) : Eqv ((a.prod b).prod c) (a.prod (b.prod c)) :=
  prove a b c (fun x y z => (x.prod y).prod z) (fun x y z => x.prod (y.prod z)) refl
def Rat.prod_sum (a b c : Rat) : Eqv (a.prod (b.sum c)) ((a.prod b).sum (a.prod c)) :=
  prove a b c (fun x y z => x.prod (y.sum z)) (fun x y z => (x.prod y).sum (x.prod z)) refl
def Rat.sum_neg (a : Rat) : Eqv (a.sum a.neg) zero :=
  prove a zero zero (fun x _ _ => x.sum x.neg) (fun _ _ _ => .const _ .π) refl
def Rat.sum_zero (a : Rat) : Eqv (a.sum zero) a :=
  prove a zero zero (fun x _ _ => x.sum (.const _ .π)) (fun x _ _ => x) refl
def Rat.prod_one (a : Rat) : Eqv (a.prod one) a :=
  prove a zero zero (fun x _ _ => x.prod (.const _ .τ)) (fun x _ _ => x) refl
def Track.transfer {r} (x y p q : Track r) (e : E p.2.1 q.2.1)
    (h : Same x.1 p.1) (k : Same y.1 q.1) : E x.2.1 y.2.1 :=
  chain (Track.check x p h) (chain e (rev (Track.check y q k)))
def Rat.trans (h : Eqv a b) (i : Eqv b c) : Eqv a c :=
  let r := env a b c
  let x := Form.var r 0
  let y := Form.var r 3
  let z := Form.var r 6
  let f (u v : Track r) := (u.times z.2).plus (v.times x.2)
  let g (u v : Form r) := (((y.1.1.plus y.1.2).times x.2).times z.2).plus ((u.cross v).times y.2)
  mul_cancel_r_pos b.2 _ _ (add_cancel_l (mul (mul (add b.p b.n) a.d) c.d) _ _
    (Track.transfer (g x z) (g z x) (f (x.cross y) (y.cross z)) (f (y.cross x) (z.cross y))
      (binary add (binary mul h refl) (binary mul i refl)) refl refl))
def Rat.sum_right (c : Rat) (h : Eqv a b) : Eqv (a.sum c) (b.sum c) :=
  let r := env a b c
  let x := Form.var r 0
  let y := Form.var r 3
  let z := Form.var r 6
  let f (u v : Form r) := (((u.cross v).times z.2).plus (((z.1.1.plus z.1.2).times x.2).times y.2)).times z.2
  Track.transfer ((x.sum z).cross (y.sum z)) ((y.sum z).cross (x.sum z)) (f x y) (f y x)
    (binary mul (binary add (binary mul h refl) refl) refl) refl refl
def Rat.prod_right (c : Rat) (h : Eqv a b) : Eqv (a.prod c) (b.prod c) :=
  let r := env a b c
  let x := Form.var r 0
  let y := Form.var r 3
  let z := Form.var r 6
  let f (u v : Form r) := (((u.cross v).times z.1.1).plus ((v.cross u).times z.1.2)).times z.2
  Track.transfer ((x.prod z).cross (y.prod z)) ((y.prod z).cross (x.prod z)) (f x y) (f y x)
    (binary mul (binary add (binary mul h refl) (binary mul (symm h) refl)) refl) refl refl
def Rat.sum_congr {a b c d : Rat} (h : Eqv a b) (k : Eqv c d) : Eqv (a.sum c) (b.sum d) :=
  trans (sum_right c h) (trans (sum_comm _ _) (trans (sum_right b k) (sum_comm _ _)))
def Rat.prod_congr {a b c d : Rat} (h : Eqv a b) (k : Eqv c d) : Eqv (a.prod c) (b.prod d) :=
  trans (prod_right c h) (trans (prod_comm _ _) (trans (prod_right b k) (prod_comm _ _)))
def Rat.neg_congr (h : Eqv a b) : Eqv a.neg b.neg :=
  chain (add_comm _ _) (chain (symm h) (add_comm _ _))
def Rat.NonNeg (x : Rat) := LE x.n x.p
def Rat.sum_nonneg (h : NonNeg x) (k : NonNeg y) : NonNeg (x.sum y) :=
  have f {a b : Nat} (c : Nat) (e : LE a b) : E (add (mul e.1 c) (mul a c)) (mul b c) :=
    chain (rev (mul_dist_l _ _ _)) (binary mul e.2 refl)
  ⟨add (mul h.1 y.d) (mul k.1 x.d), chain (add_assoc _ _ _) (chain (ap (add _) (add_swap _ _ _))
    (chain (rev (add_assoc _ _ _)) (binary add (f y.d h) (f x.d k))))⟩
def Rat.sq (x y : Nat) := add (mul x y) (mul y x)
def Rat.square_nat (a b : Nat) (e : LE b a) : LE (sq a b) (add (mul a a) (mul b b)) :=
  let r := bind ⟨⟨e.1,b⟩,0⟩ (fun _ => 0)
  let k := Track.var r 0
  let y := Track.var r 1
  let x := k.plus y
  e.2.2 ▸ (⟨mul e.1 e.1, Track.check ((k.times k).plus ((x.times y).plus (y.times x)))
    ((x.times x).plus (y.times y)) refl⟩ : LE (sq (add e.1 b) b) (add (mul (add e.1 b) (add e.1 b)) (mul b b)))
def Rat.square_nonneg (x : Rat) : NonNeg (x.prod x) :=
  have rev (h : LE x.p x.n) : NonNeg (x.prod x) :=
    let e := square_nat x.n x.p h
    ⟨e.1, chain (ap (add _) (add_comm _ _)) (chain e.2 (add_comm _ _))⟩
  (natCompare x.p x.n).fold (fun h => rev ⟨h.1.succ,h.2⟩) (fun h => rev ⟨0,h⟩)
    (fun h => square_nat _ _ ⟨h.1.succ,h.2⟩)

def Rat.plusChecked (x y : Rat) : Sigma Rat (fun z => Eqv z (x.sum y)) :=
  (nat_dec x.2 y.2).fold (fun h =>
    have scale (a b : Nat) : E (mul (add a b) (mul x.d y.d)) (mul (add (mul a y.d) (mul b x.d)) x.d) :=
      chain (rev (mul_assoc _ _ _)) (binary mul
        (chain (mul_dist_l a b x.d) (ap (fun n => add (mul a n) (mul b x.d)) (ap Nat.succ h)))
        (rev (ap Nat.succ h)))
    ⟨⟨⟨add x.p y.p, add x.n y.n⟩, x.2⟩, binary add (scale x.p y.p) (rev (scale x.n y.n))⟩)
    (fun _ => ⟨x.sum y, refl⟩)

def Rat.zero_sum x := trans (sum_comm zero x) (sum_zero x)
def Rat.one_prod x := trans (prod_comm one x) (prod_one x)
def Rat.zero_prod x : Eqv (prod zero x) zero := N.refl
def Rat.sum_prod (a b c : Rat) : Eqv ((a.sum b).prod c) ((a.prod c).sum (b.prod c)) :=
  trans (prod_comm _ _) (trans (prod_sum _ _ _) (sum_congr (prod_comm _ _) (prod_comm _ _)))
def Rat.pair_prod (a b c d : Rat) : Eqv ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) :=
  trans (prod_assoc _ _ _) (trans (prod_congr (same _) (trans (symm (prod_assoc _ _ _))
    (trans (prod_congr (prod_comm _ _) (same _)) (prod_assoc _ _ _)))) (symm (prod_assoc _ _ _)))
def Rat.of_zero (x : Rat) (h : E x.p x.n) : Eqv x zero :=
  chain (add_zero_r _) (binary mul h refl)

def via := @Rat.trans
def addEq := @Rat.sum_congr
def mulEq := @Rat.prod_congr
def Equal := Rat.Eqv

def firstSign_neutral : {x y : Option θ} → Eq (firstSign x y) none → And (Eq x none) (Eq y none)
  | none, _, h => ⟨rfl,h⟩
  | some _, _, h => Bool.noConfusion (congrArg isNeutral h)

def natSign_eq (a b : Nat) (h : Eq (natSign a b) none) : Eq a b :=
  (Eq.rec (motive := fun s _ => bySign s (LT a b) (E a b) (LT b a)) (natCompare a b).2 h : E a b).2
def mono_eq : (p q : Mono) → Eq (monoSign p q) none → Eq p q :=
  List.rec (List.cases (fun _ => rfl) fun _ _ h => Bool.noConfusion (congrArg isNeutral h))
    fun i _ ih => List.cases (fun h => Bool.noConfusion (congrArg isNeutral h)) fun j t h =>
      let ⟨a,b⟩ := firstSign_neutral h
      congrArg2 List.cons (natSign_eq i j a) (ih t b)

def Val := Nat → Rat

/-! ## Polynomials with rational coefficients -/
def Polynomial := List (Prod Mono Rat)
def Polynomial.mono := sparseEval (A := Nat) Rat.prod Rat.one
def Polynomial.term (v : Val) (t : Prod Mono Rat) := t.2.prod (mono v t.1)
def Polynomial.eval (v : Val) := sparseEval Rat.sum Rat.zero (term v)
def factors := merge natSign
def factor_sound (v : Val) :=
  sparseMerge_sound Equal Rat.same Rat.symm via Rat.prod mulEq Rat.prod_assoc Rat.prod_comm Rat.one Rat.one_prod v natSign
    together fun _ _ _ _ => Rat.symm (Rat.prod_assoc _ _ _)

def Polynomial.push (m : Mono) (x : Rat) (t : Polynomial) : Polynomial := (nat_dec x.p x.n).fold (fun _ => t) (fun _ => .cons (m,x) t)
def Polynomial.push_sound (v : Val) (m : Mono) (x : Rat) (t : Polynomial) :
    Equal (eval v (push m x t)) ((x.prod (mono v m)).sum (eval v t)) :=
  splitSum (P := fun d : Dec (E x.p x.n) => Equal (eval v (d.fold (fun _ => t) (fun _ => .cons (m,x) t)))
      ((x.prod (mono v m)).sum (eval v t)))
    (fun h => Rat.symm (via (addEq (via (mulEq (x.of_zero h) (Rat.same _))
      (Rat.zero_prod _)) (Rat.same _)) (Rat.zero_sum _))) (fun _ => Rat.same _) (nat_dec x.p x.n)
def Polynomial.add : Polynomial → Polynomial → Polynomial :=
  sparseMerge (fun x y => monoSign x.1 y.1) fun x y => push x.1 (x.2.plusChecked y.2).1
def Polynomial.add_sound (v : Val) : ∀ a b, Equal (eval v (add a b)) ((eval v a).sum (eval v b)) :=
  sparseMerge_sound Equal Rat.same Rat.symm via Rat.sum addEq Rat.sum_assoc Rat.sum_comm Rat.zero Rat.zero_sum
    (term v) (fun x y => monoSign x.1 y.1) (fun x y => push x.1 (x.2.plusChecked y.2).1)
    fun ⟨m,a⟩ ⟨n,b⟩ t h => match mono_eq m n h with
      | .refl _ => via (push_sound v m _ t) (addEq
        (via (mulEq ((a.plusChecked b).2) (Rat.same _)) (Rat.sum_prod _ _ _)) (Rat.same _))

def Polynomial.extend := sparseEval (A := Prod Mono Rat) add .nil
def Polynomial.mul (p q : Polynomial) : Polynomial :=
  extend (fun x => extend (fun y => .cons (factors y.1 x.1, y.2.prod x.2) .nil) q) p
def Polynomial.mul_sound (v : Val) (p q : Polynomial) : Equal (eval v (mul p q)) ((eval v p).prod (eval v q)) :=
  have linear (f : Prod Mono Rat → Polynomial) (x : Rat)
      (h : ∀ y, Equal (eval v (f y)) ((term v y).prod x)) :
      ∀ a, Equal (eval v (extend f a)) ((eval v a).prod x) :=
    List.rec (Rat.symm (Rat.zero_prod _)) fun y _ ih => via (add_sound v _ _)
      (via (addEq (h y) ih) (Rat.symm (Rat.sum_prod _ _ _)))
  linear _ _ (fun x => via (linear (fun y => .cons (factors y.1 x.1, y.2.prod x.2) .nil) (term v x)
    (fun _ => via (Rat.sum_zero _) (via (mulEq (Rat.same _) (factor_sound v _ _))
      (Rat.pair_prod _ _ _ _))) q) (Rat.prod_comm _ _)) p

-- A coordinate carries its polynomial and a proof that it evaluates to the original formula.
def Term := Sigma Polynomial fun p => Sigma (Val → Rat) fun f => ∀ v, Equal (Polynomial.eval v p) (f v)
def Term.num (q : Rat) : Term := ⟨Polynomial.push .nil q .nil, fun _ => q, fun v =>
  via (Polynomial.push_sound v _ _ _) (via (Rat.sum_zero _) (Rat.prod_one _))⟩
def Term.var (i : Nat) : Term := ⟨.cons (.cons i .nil, Rat.one) .nil, fun v => v i, fun _ =>
  via (Rat.sum_zero _) (via (Rat.one_prod _) (Rat.prod_one _))⟩
def Term.sum (a b : Term) : Term := ⟨Polynomial.add a.1 b.1, fun v => (a.2.1 v).sum (b.2.1 v),
  fun v => via (Polynomial.add_sound v _ _) (addEq (a.2.2 v) (b.2.2 v))⟩
def Term.prod (a b : Term) : Term := ⟨Polynomial.mul a.1 b.1, fun v => (a.2.1 v).prod (b.2.1 v),
  fun v => via (Polynomial.mul_sound v _ _) (mulEq (a.2.2 v) (b.2.2 v))⟩
def Term.neg (x : Term) : Term := ⟨(prod (.num Rat.one.neg) x).1, fun v => (x.2.1 v).neg,
  fun v => via ((prod (.num Rat.one.neg) x).2.2 v)
    (binary add (binary mul (add_zero_r _) (rev (mul_one_l (x.2.1 v).d))) (rev (binary mul (add_zero_r _) (rev (mul_one_l (x.2.1 v).d)))))⟩
def Term.sub (x y : Term) := x.sum y.neg
def Rat.cancel (x y : Rat) (h : (x.sum y.neg).Eqv .zero) : x.Eqv y :=
  let e := chain (rev (mul_one_r _)) (chain (rev (add_zero_r _)) (chain h (mul_one_r _)))
  chain e (add_comm _ _)
def Term.check (v : Val) (x y : Term) (h : Eq (x.sub y).1.1 0) : Equal (x.2.1 v) (y.2.1 v) :=
  Rat.cancel _ _ (Rat.symm (
    have z : ∀ p : Polynomial, Eq p.1 0 → Equal .zero (Polynomial.eval v p) := List.cases (fun _ => Rat.same _)
      fun _ _ hz => clash hz
    via (z _ h) ((x.sub y).2.2 v)))

/-! ## Quaternion coordinates -/

def Axis : Type := Position Primes.Memory.i.labels
def Axis.w : Axis := none
def Axis.x : Axis := some none
def Axis.y : Axis := some (some θ.τ)
def Axis.z : Axis := some (some θ.π)
def axes {P : Axis → Sort u} (w : P .w) (x : P .x) (y : P .y) (z : P .z) :
    (i : Axis) → P i := Option.rec w (θ.phases x y z)
def Quaternion (A : Type) := Axis → A
def Quaternion.mk {A : Type} (w x y z : A) : Quaternion A := axes (P := fun _ => A) w x y z
def Quaternion.w (a : Quaternion A) := a .w
def Quaternion.x (a : Quaternion A) := a .x
def Quaternion.y (a : Quaternion A) := a .y
def Quaternion.z (a : Quaternion A) := a .z

-- HQ contains values. Q carries a certificate for each of the same four positions.
def HQ := Quaternion Rat
def Q := Quaternion Term
def Q.value (a : Q) (v : Val) : HQ := fun i => (a i).2.1 v
def HQ.Eqv (a b : HQ) := ∀ i, Eq ((a i).cross (b i)) ((b i).cross (a i))
def Q.test (a b : Q) := Eq (Quaternion.mk (A := Nat) ((a.w.sub b.w).1.1) ((a.x.sub b.x).1.1)
      ((a.y.sub b.y).1.1) ((a.z.sub b.z).1.1)) (.mk 0 0 0 0)
def Q.check (v : Val) (a b : Q) (h : test a b) : HQ.Eqv (a.value v) (b.value v) :=
  let run (i : Axis) (e : Eq ((a i).sub (b i)).1.1 0) := (Term.check v (a i) (b i) e).2
  axes (run .w (congrArg Quaternion.w h)) (run .x (congrArg Quaternion.x h))
    (run .y (congrArg Quaternion.y h)) (run .z (congrArg Quaternion.z h))

def Q.zero : Q := fun _ => .num .zero
def Q.sc (t : Term) : Q := .mk t zero.x zero.y zero.z
def Q.num n d := sc (.num ⟨⟨n,0⟩,pred_nat d⟩)
def Q.add (a b : Q) : Q := fun i => (a i).sum (b i)
def Q.neg (a : Q) : Q := fun i => (a i).neg
def Q.sub (a b : Q) := add a b.neg
def Q.dot (a b : Q) :=
  let p i := (a i).prod (b i)
  sc (((p .w).sum (p .x)).sum ((p .y).sum (p .z)))
def Q.normSq (a : Q) := a.dot a
def Q.re (a : Q) := sc a.w
def Q.im (a : Q) : Q := .mk zero.w a.x a.y a.z
-- ρ and its inverse orient the plane normal to each imaginary axis.
def plane (k : Option θ) : Prod Axis Axis :=
  let label := θ.phases (P := fun _ => Char) 2 3 'i' k
  let axis (c : Char) : Axis := cond (c.beq 2) .x (cond (c.beq 3) .y .z)
  (axis (ρ label), axis (ρ.inverse label))
def Q.rotate (q : Q) : Q := Option.rec q.w fun k => q (plane k).2
def Q.cross (a b : Q) : Q := Option.rec zero.w fun k =>
  let p := plane k
  ((a p.1).prod (b p.2)).sub ((a p.2).prod (b p.1))
def Q.turn (op : Char → Char) (a : Q) : Q :=
  let f (c : Char) (x : Term) := cond ((op c).beq c) x x.neg
  .mk (f 1 a.w) (f 2 a.x) (f 3 a.y) (f 'i' a.z)
def Q.conj := turn κ.step

-- κ gives the scalar part through the dot product with the conjugate.
-- ρ orients the cross product in each of the three remaining coordinates.
def Q.mul (a b : Q) : Q := Option.rec (a.dot b.conj).w fun k =>
  let i := some k
  ((a.w.prod (b i)).sum ((a i).prod b.w)).sum (a.cross b i)
def Q.comm (a b : Q) := (a.mul b).sub (b.mul a)
def Q.Δ (a b : Q) := (a.comm b).normSq

def Q.spin (q v : Q) := (q.mul v).mul q.conj
def Q.plaquette (q v : Q) := (q.mul v).mul (q.conj.mul v.conj)

def Q.block (n : Nat) : Q :=
  let j := N.mul n Primes.Memory.i.labels.length
  .mk (.var j) (.var j.succ) (.var j.succ.succ) (.var j.succ.succ.succ)

-- Each variable occupies one consecutive block of the four memory positions.
def qa := Q.block 0
def qb := Q.block 1
def qc := Q.block 2
def Rat.put := @assign Rat
def HQ.coords (a : HQ) (v : Val) : Val := a.w.put (a.x.put (a.y.put (a.z.put v)))
def HQ.envA (x : HQ) := x.coords (fun _ => .zero)
def HQ.envAB x y := coords x (envA y)
def HQ.envABC x y z := coords x (envAB y z)

def Q.scale (n d : Nat) (q : Q) : Q :=
  fun i => ((num n d).w).prod (q i)
def Q.square (q : Q) := q.mul q
def Q.two := num 2 1
def Q.four := num 4 1
def Q.basisI : Q := .mk zero.w (.num .one) zero.y zero.z
def Q.complex (q : Q) : Q := .mk q.w q.x zero.y zero.z
def Q.phase : Q :=
  let h := (num 1 2).w
  .mk h.neg h h h
def Q.compass (q v : Q) : Q :=
  let cycle (x : Q) := ((x.spin v).add (x.rotate.rotate.spin v)).add (x.rotate.spin v)
  let f op := cycle (turn op q)
  scale 1 12 (((cycle q).add (f Adᵢ.step)).add ((f Adⱼ.step).add (f Adₖ.step)))
def Q.compassEig (q : Q) := scale 1 3 ((four.mul q.re.square).sub q.normSq)
def Q.disc (q : Q) := (four.mul q.normSq).sub (two.mul q.re).square
def Q.lyap (a b : Q) :=
  let p i := (a i).prod (b i)
  two.mul (sc ((((p .w).sum (p .x)).sum (p .y)).sum (p .z)))

-- ε picks out the opposite half in the Cayley–Dickson product.
def Q.oct (x y : θ → Q) (s : θ) : Q :=
  let prod (a b : Q) := s.choose (a.mul b) (b.mul a)
  (s.choose sub add) (prod (x .τ) (y s)) (prod (y (ε s)).conj (x .π))
def Q.associator (a b c : Q) (s : θ) :=
  let x t := θ.choose t a zero
  let y t := θ.choose t b zero
  let z t := θ.choose t zero c
  (oct (oct x y) z s).sub (oct x (oct y z) s)
def Q.sedenion (a b : Q) :=
  let pair (x y : Q) (s : θ) := s.choose x y
  let star (x : θ → Q) := pair (x .τ).conj (x .π).neg
  let m (s : θ) (x y : θ → Q) := s.choose (oct x y) (oct y x)
  let p s := m s (pair a zero) (θ.choose s (pair zero b) (pair zero a.neg))
  let r s := m s (star (θ.choose (ε s) (pair zero b) (pair zero a.neg))) (pair b zero)
  let t s u := (θ.choose s sub add) (p s u) (r s u)
  let sq s := (t s .τ).normSq.add (t s .π).normSq
  ((sq .τ).add (sq .π)).sub ((a.normSq.add b.normSq).mul (b.normSq.add a.normSq))

def Q.alt3 (a b c : Q) := ((a.mul (b.comm c)).add (b.mul (c.comm a))).add (c.mul (a.comm b))
def Q.alt4 (a b c d : Q) :=
  ((a.mul (alt3 b c d)).sub (b.mul (alt3 a c d))).add ((c.mul (alt3 a b d)).sub (d.mul (alt3 a b c)))

def Q.const a := value a (fun _ => .zero)
def Q.unit := num 1 1
def Q.h s := bySign s phase.conj unit phase
def HQ.phase s := (Q.h s).const
def HQ.phase_ε : (s : Option θ) →
    let q := Q.h s
    let r := Q.h (Option.map ε s)
    And (Eq r.const q.conj.const) (And (Eqv (q.mul q).const r.const) (Eqv (r.mul q).const Q.unit.const)) :=
  let e := Q.check (fun _ => .zero)
  θ.phases
    ⟨rfl, e (.mul .unit .unit) .unit rfl, e (.mul .unit .unit) .unit rfl⟩
    ⟨rfl, e (.mul .phase .phase) Q.phase.conj rfl, e (.mul Q.phase.conj .phase) .unit rfl⟩
    ⟨rfl, e (.mul Q.phase.conj Q.phase.conj) .phase rfl, e (.mul .phase Q.phase.conj) .unit rfl⟩

def HQ.phase_cubic : (s : Option θ) →
    let q := Q.h s
    Eqv ((q.mul q).mul q).const Q.unit.const :=
  let e (q : Q) := Q.check (fun _ => .zero) ((q.mul q).mul q) .unit
  θ.phases (e .unit rfl) (e .phase rfl) (e Q.phase.conj rfl)
def HQ.phase_unit : (s : Option θ) → Eqv (Q.h s).normSq.const Q.unit.const :=
  let e (q : Q) := Q.check (fun _ => .zero) q.normSq .unit
  θ.phases (e .unit rfl) (e .phase rfl) (e Q.phase.conj rfl)
def HQ.phase_faithful : ∀ s t, Eqv (phase s) (phase t) → Eq s t :=
  let apart {s t : Option θ} {n : Nat} (h : Eq 0 n.succ) : Eq s t := clash h
  θ.phases (θ.phases (fun _ => rfl) (fun h => apart (h .x)) (fun h => apart (h .x).symm))
    (θ.phases (fun h => apart (h .x).symm) (fun _ => rfl) (fun h => apart (h .x).symm))
    (θ.phases (fun h => apart (h .x)) (fun h => apart (h .x)) (fun _ => rfl))

def Rat.nonneg_of_eqv (h : Eqv x y) (k : NonNeg y) : NonNeg x :=
  (natCompare x.n x.p).fold (fun e => ⟨e.1.succ,e.2⟩) (fun e => ⟨0,e⟩) fun e =>
    let z := sum_nonneg (x := x.neg) ⟨e.1.succ,e.2⟩ k
    have pos : LT (x.cross y) (x.neg.sum y).p := ⟨pred_nat z.1, z.2⟩
    N1.empty_elim _ (lt_ne pos (chain h (add_comm _ _)))

def Rat.four : Rat := ⟨⟨4,0⟩,0⟩
def Rat.nine : Rat := ⟨⟨9,0⟩,0⟩
def Rat.bound : Rat := ⟨⟨9,0⟩,3⟩
def Rat.weight {v : Val} (n d : Nat) (h : NonNeg x) : NonNeg (((Q.num n d).w.2.1 v).prod x) :=
  ⟨mul n h.1, chain (ap (add _) (add_zero_r _))
    (chain (rev (mul_dist_r _ _ _)) (chain (ap (mul n) h.2) (rev (add_zero_r _))))⟩
def Rat.k4 {b energy : Rat} (e : Eqv energy four) (h : NonNeg (b.sum bound.neg)) :
    NonNeg ((b.prod energy).sum nine.neg) :=
  let t := Term.var 0
  let v := fun _ => b
  have f := Term.check v ((t.prod (Q.num 4 1).w).sub (Q.num 9 1).w)
    ((Q.num 4 1).w.prod (t.sub (Q.num 9 4).w)) rfl
  nonneg_of_eqv (via (sum_right _ (mulEq (same b) e)) f) (weight (v := v) 4 1 h)

def Rat.Le (x y : Rat) := ∀ P : Prop, (NonNeg (y.sum x.neg) → P) → P
def Rat.positive (h : NonNeg x) : Le .zero x :=
  fun _ k => k (sum_nonneg h ⟨0,refl⟩)

def Q.scalar (a : Q) (v : Val) := a.value v .w

/-! ## Four vertices and the compass -/
def Q.total (q : Q) := Q.sc ((q.w.sum q.x).sum (q.y.sum q.z))
def Q.lap (q : Q) :=
  let d (a b : Term) := (a.sub b).prod (a.sub b)
  sc (((d q.w q.x).sum (d q.w q.y)).sum (((d q.w q.z).sum (d q.x q.y)).sum ((d q.x q.z).sum (d q.y q.z))))
def K4.phase := Q.phase.mul qa
def K4.vars a b c d := HQ.envA (.mk a b c d)
def K4.law (p q : Q) (h : p.test q) a b c d := Q.check (vars a b c d) p q h
def K4.vertex_sum := law qa.total.neg (.mul .two phase.re) rfl
def K4.vertex_squares := law qa.normSq phase.normSq rfl
def K4.compass := law qa.lap phase.disc rfl

def K4.energy a b c d := qa.lap.scalar (vars a b c d)

def K4.four (v : Val) (s : Equal (qa.total.scalar v) .zero) (t : Equal (qa.normSq.scalar v) .one) :
    Equal (qa.lap.scalar v) .four :=
  let n := Q.four.w
  have e := Term.check v qa.lap.w ((n.prod qa.normSq.w).sub (qa.total.w.prod qa.total.w)) rfl
  via e (via (addEq (mulEq (Rat.same _) t)
    (Rat.neg_congr (mulEq s s))) refl)

def k4_1plus3_prime_above_9_4
    (_p _q _r _s a b c d _x _y _z β i j k l u v w t g : Rat)
    (_unit : Equal (qa.normSq.scalar (K4.vars a b c d)) .one)
    (s : Equal (qa.total.scalar (K4.vars i j k l)) .zero)
    (n : Equal (qa.normSq.scalar (K4.vars i j k l)) .one)
    (_a : Rat.Le .zero u) (_b : Rat.Le .zero v) (_c : Rat.Le .zero w)
    (_v : Rat.Le .zero t) (_g : Rat.Le .zero g)
    (h : Rat.Le .bound β) : Rat.Le .nine (β.prod (K4.energy i j k l)) :=
  fun P f => h P fun p => f (Rat.k4 (K4.four _ s n) p)

/-! ## Quaternion identities -/
def unary (a b : Q) (h : a.test b) x := Q.check (HQ.envA x) a b h
def pairLaw (a b : Q) (h : a.test b) x y := Q.check (HQ.envAB x y) a b h
def triple (a b : Q) (h : a.test b) x y z := Q.check (HQ.envABC x y z) a b h

def HQ.commutator := pairLaw
    (.comm qa qb) (.mul .two (.cross qa qb)) rfl
def HQ.cross_defect := pairLaw
    (.Δ qa qb) (.mul .four (.normSq (.cross qa qb))) rfl

-- In the 8D arrangement of pinch_8d_assoc_explode the right coordinate carries the entire associator.
def HQ.octonion_left := triple
    (.associator qa qb qc .τ) .zero rfl
def HQ.octonion_right := triple
    (.associator qa qb qc .π) (.mul qc (.comm qa qb)) rfl
def HQ.octonion_energy := triple
    (.add (.normSq (.associator qa qb qc .τ))
      (.normSq (.associator qa qb qc .π)))
    (.mul (.Δ qa qb) qc.normSq) rfl

-- In the 16D arrangement of pinch_16d_norm_explode the norm defect is exactly −Δ.
def HQ.sedenion_defect := pairLaw
    (.sedenion qa qb) (.neg (.Δ qa qb)) rfl
def HQ.plaquette_defect := pairLaw
    (.sub (.mul qa.normSq qb.normSq) (.re (.plaquette qa qb)))
    (.scale 1 2 (.Δ qa qb)) rfl

-- The spin action separates into a scalar multiple and a commutator correction.
def HQ.spin_commutator := pairLaw
    (.spin qa qb) (.add (.mul qa.normSq qb) (.mul (.comm qa qb) qa.conj)) rfl

-- Only the real part of a left multiplier changes the squared norm to first order.
def HQ.lyapunov_dot := pairLaw
    (.lyap qa qb) (.mul .two (.dot qa qb)) rfl
def HQ.lyapunov_product := pairLaw
    (.lyap qa (.mul qb qa)) (.mul .two (.mul qb.re qa.normSq)) rfl

-- Averaging the identity and the half-turn about i recovers the plane used in the Hopf proof.
def HQ.hopf_projection := unary (.scale 1 2 (.add qa (.spin .basisI qa))) qa.complex rfl
def HQ.phase_cubed := unary (.mul .phase (.mul .phase (.mul .phase qa))) qa rfl
def HQ.phase_rotation := unary (.spin Q.phase.conj qa) qa.rotate rfl

-- The twelve-term compass evaluated at h retains exactly the scalar part.
def HQ.phase_projection := unary
    (.compass .phase qa) qa.re rfl
def HQ.compass_formula := pairLaw
    (.compass qa qb) (.add (.mul qa.normSq qb.re) (.mul (.compassEig qa) qb.im)) rfl
def HQ.compass_imaginary := unary
    qa.disc (.mul .four qa.im.normSq) rfl
def HQ.compass_eigenvalue := unary
    qa.disc
    (.mul (.num 3 1) (.sub qa.normSq (.compassEig qa))) rfl

-- The signed volume of three imaginary parts measures the effect of interchanging two factors.
def HQ.swap_scalar := triple
    (.sub (.re (.mul (.mul qb qa) qc)) (.re (.mul (.mul qa qb) qc)))
    (.mul .two (.dot (.cross qa qb) qc)) rfl
def HQ.swap_compass := triple
    (.sub (.compassEig (.mul (.mul qb qa) qc)) (.compassEig (.mul (.mul qa qb) qc)))
    (.scale 8 3
      (.mul (.dot (.cross qa qb) qc) (.re (.mul (.add (.mul qa qb) (.mul qb qa)) qc)))) rfl

def HQ.mul_assoc := triple (.mul (.mul qa qb) qc) (.mul qa (.mul qb qc)) rfl
def HQ.spin_product := triple
    (.mul (.spin qa qb) (.spin qa qc)) (.mul qa.normSq (.spin qa (.mul qb qc))) rfl

def HQ.spin_conj := pairLaw (.conj (.spin qa qb)) (.spin qa qb.conj) rfl
def HQ.alt (a b c d : HQ) := Q.check (a.coords (envABC b c d)) (.alt4 qa qb qc (.block 3)) .zero rfl

def HQ.lit (x : HQ) : Q := fun i => .num (x i)
def HQ.mul (a b : HQ) := (a.lit.mul b.lit).const
def HQ.norm_sq (a : HQ) := a.lit.normSq.const
def HQ.conj (a : HQ) := a.lit.conj.const
def HQ.spin (a b : HQ) := (a.mul b).mul a.conj
def HQ.trans (h : Eqv a b) (g : Eqv b c) : Eqv a c :=
  fun i => (via (liftEq (h i)) (liftEq (g i))).2
def HQ.symm (h : Eqv a b) : Eqv b a := fun i => (h i).symm
def HQ.mul_congr (h : Eqv a x) (g : Eqv b y) : Eqv (mul a b) (mul x y) :=
  let p (i j : Axis) := mulEq (liftEq (h i)) (liftEq (g j))
  let n (i : Axis) := mulEq (liftEq (h i)) (Rat.neg_congr (liftEq (g i)))
  Option.rec (addEq (addEq (p .w .w) (n .x)) (addEq (n .y) (n .z))).2 fun k =>
    let i := some k
    let d := plane k
    (addEq (addEq (p .w i) (p i .w)) (addEq (p d.1 d.2) (Rat.neg_congr (p d.2 d.1)))).2

def HQ.phase_conjugate s := (phase_ε s).1
def HQ.phase_square s := (phase_ε s).2.1
def HQ.phase_inverse s := (phase_ε s).2.2
def HQ.spin_dist (q x y : HQ) :
    Eqv ((q.spin x).spin (q.spin y)) ((q.norm_sq.mul q.norm_sq).mul (q.spin (x.spin y))) :=
  have prod (a b : HQ) : Eqv ((q.spin a).mul (q.spin b)) (q.norm_sq.mul (q.spin (a.mul b))) :=
    let e := spin_product q a b
    axes (e .w) (e .x) (e .y) (e .z)
  have assoc (a b c : HQ) : Eqv ((a.mul b).mul c) (a.mul (b.mul c)) :=
    let e := mul_assoc a b c
    axes (e .w) (e .x) (e .y) (e .z)
  have star : Eqv (q.spin x).conj (q.spin x.conj) :=
    let e := spin_conj q x
    axes (e .w) (e .x) (e .y) (e .z)
  let n := q.norm_sq
  trans (mul_congr (prod x y) star)
    (trans (assoc n _ _) (trans (mul_congr (a := n) (fun _ => rfl) (prod (x.mul y) x.conj)) (symm (assoc n n _))))

def prime_norm_multiplicative (a b c d e f g h _i _j _k _l _x _y _z : Rat) :=
  Q.check (HQ.envAB (.mk a b c d) (.mk e f g h))
    (.normSq (.mul qa qb)) (.mul (.normSq qa) (.normSq qb)) rfl

def ascending_worm_beats_swapped_compass_by_16
    (_a _b _c _d _e _f _g _h _i _j _k _l _x _y _z : Rat) :=
  let u := Term.num Rat.one
  let t := Q.two.w
  let a : Q := .mk u u u Q.zero.z
  let b : Q := .mk t u Q.zero.y Q.zero.z
  let c : Q := .mk t u u u
  let eig (x : Q) := (x.mul c).compassEig
  Q.check (fun _ => .zero) (.sub (eig (b.mul a)) (eig (a.mul b))) (.num 16 1) rfl

def pinchLaw {P : HQ → Rat → Rat → Rat → Rat → HQ → Prop}
    (law : ∀ q i j k g r, P q i j k g r)
    (a b c d i j k g _x₁ _y₁ _x₂ _y₂ _x₃ _y₃ u v w z _t μ _x _y : Rat)
    (_g : Rat.Le .zero g) (_μ : Rat.Le .zero μ) :=
  law (.mk a b c d) i j k g (.mk u v w z)

def pinch_16d_norm_explode := pinchLaw fun _ _ _ _ _ _ =>
  HQ.sedenion_defect Q.basisI.rotate.rotate.const Q.basisI.rotate.const
def pinch_8d_assoc_explode := pinchLaw fun _ _ _ _ _ r =>
  HQ.octonion_energy Q.basisI.const Q.basisI.rotate.const r
def Q.pure : Q := .mk zero.w qb.w qb.x qb.y
def lyapunov_4d_exact_split := pinchLaw fun q i j k g _ =>
  Q.check (q.envAB (.mk i j k g))
    (.lyap qa (.add (.mul (.neg (.sc qb.z)) qa) (.mul .pure qa)))
    (.mul (.mul (.neg .two) (.sc qb.z)) qa.normSq) rfl

def Q.nonneg (v : Val) (a q : Q) (n d : Nat) (h : test a (scale n d q.normSq)) :
    Rat.Le .zero (a.scalar v) :=
  let x := q.value v
  let sq := Rat.square_nonneg
  let e := Rat.sum_nonneg (Rat.sum_nonneg (sq x.w) (sq x.x)) (Rat.sum_nonneg (sq x.y) (sq x.z))
  Rat.positive (Rat.nonneg_of_eqv (liftEq (check v a _ h .w)) (Rat.weight (v := v) n d e))

def frameLaw {P : HQ → HQ → HQ → HQ → HQ → HQ → Rat → Rat → Rat → Prop}
    (law : ∀ a b c d q p x y z, P a b c d q p x y z)
    (a b c d e f g h i j k l m n o p q r s t u v w x ω₁ ω₂ ω₃ : Rat) :=
  law (.mk a b c d) (.mk e f g h) (.mk i j k l) (.mk m n o p) (.mk q r s t) (.mk u v w x) ω₁ ω₂ ω₃

def ftn2_compass_sos := frameLaw fun _ _ _ _ q _ _ _ _ =>
  Q.nonneg q.envA qa.disc qa.im 4 1 rfl
def ftn2_s4_refolds := frameLaw fun a b c d _ _ _ _ _ => HQ.alt a b c d
def ftn2_hopf_s1_fiber := frameLaw fun _ _ _ _ q p _ _ _ =>
  Q.check (q.envAB p) (.spin (.mul qa qb.complex) .basisI) (.mul qb.complex.normSq (.spin qa .basisI)) rfl
def Q.sink := (lyap qa (.add (.mul (.neg (.num 4 3)) qa) (.mul .pure qa))).neg
def ftn2_lyap_sink_sos := frameLaw fun _ _ _ _ q _ x y z =>
  Q.nonneg (q.envAB (.mk x y z .zero)) .sink qa 8 3 rfl

def ftn2_laver_self_dist := frameLaw fun q x y _ _ _ _ _ _ => HQ.spin_dist q x y

def atFive {P : Prop} : P → Staged (5 : Cycle).period P := Staged.mk

def polarized_dn_completeness (P : Type) : Not0 (Not0 (Sum P (Not0 P))) :=
  fun h => h (.inr (fun p => h (.inl p)))
def Staged.liftProof (p : Staged s P) : (N1.PropLift P : Type) := .mk p.proof

def atZero {P : Prop} (p : P) := (Staged.mk (s := 0) p).liftProof
def compass_pinch_witness :=
  (atZero prime_norm_multiplicative, atZero ascending_worm_beats_swapped_compass_by_16,
    atZero pinch_16d_norm_explode, atZero pinch_8d_assoc_explode, atZero lyapunov_4d_exact_split)

def CompassPinch_U0 : Type := N1.statement compass_pinch_witness
def RussianDollStack_U4 := Prod (Type 4) (Prod (Type 3) (Prod (Type 2) (Type 1)))
def ftn_russian_doll_u4 : RussianDollStack_U4 := (Type 3, Type 2, Type 1, Type 0)
def ftn_theorem := (compass_pinch_witness, polarized_dn_completeness, ftn_russian_doll_u4)
def ftn_theorem_staged := N1.atStage 4 ftn_theorem

/-! ## Polarity and duality -/
def Polar.pos (X : Polar) := X.1
def Polar.neg (X : Polar) := X.2.1

def tick := N1.Unit.tt
def top : Polar := ⟨N1.Unit, Void, fun _ => id⟩
def dual (X : Polar) : Polar := ⟨X.neg, X.pos, fun r p => X.2.2 p r⟩
def bottom := dual top
def tensor (X Y : (Polar : Type (u+1))) : Polar :=
  ⟨Prod X.pos Y.pos, Sum X.neg Y.neg, fun p => splitSum (X.2.2 p.1) (Y.2.2 p.2)⟩
def plus X Y := dual (tensor (dual X) (dual Y))

def Hom (X Y : (Polar : Type (u+1))) :=
  Sigma (X.pos → Y.pos) fun f => Sigma (Y.neg → X.neg) fun g =>
    ∀ p r, Same (Y.2.2 (f p) r) (X.2.2 p (g r))

def morphism {X Y : Polar} (f : X.pos → Y.pos) (g : Y.neg → X.neg) : Hom X Y :=
  ⟨f, g, fun p r => abort (Y.2.2 (f p) r)⟩
def DN P := Refutation (Refutation P)
def identity X : Hom X X := morphism id id

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  morphism (fun p => g.1 (f.1 p)) (fun r => f.2.1 (g.2.1 r))

def reverseMap (f : Hom X Y) : Hom (dual Y) (dual X) := morphism f.2.1 f.1

def Lift (X : (Polar : Type (u+1))) : Polar :=
  ⟨Prod (Type u) X.pos, Prod (Type u) X.neg, fun p r => X.2.2 p.2 r.2⟩
def StageLT := LT
def evidence (P : Type u) : Polar := ⟨P, Refutation P, fun p deny => deny p⟩
def StageGuard s t := tensor (evidence (LT s t))
def StageGuard_irreflexive s (gap : LT s s) := lt_ne gap .refl
def IsEmptyObj (X : Polar) := Prod (Refutation X.pos) (Refutation X.neg)
def IsPosOnly (X : Polar) := Refutation X.neg
def Unique A := ∀ a b : A, Same a b
def IsSubSing (X : Polar) := Prod (Unique X.pos) (Unique X.neg)

def NDual_involution X : Same (dual (dual X)) X := .refl
def Parallel (f g : Hom X Y) :=
  Prod (∀ x, Same (f.1 x) (g.1 x)) (∀ r, Same (f.2.1 r) (g.2.1 r))
def Parallel.refl (f : Hom X Y) : Parallel f f := ⟨fun _ => .refl, fun _ => .refl⟩
def swap {P Q} (p : Prod P Q) := (p.2, p.1)
def terminal X : Hom X top := morphism (fun _ => tick) abort

def NTop_unique (f : Hom X top) : Parallel f (terminal X) :=
  ⟨fun x => Cycle.single .refl (f.1 x), fun r => abort r⟩
def NZero_unique (f : Hom bottom X) := swap (NTop_unique (reverseMap f))
def projectL X Y : Hom (tensor X Y) X := morphism N1.fst .inl
def projectR X Y : Hom (tensor X Y) Y := morphism N1.snd .inr
def pair (f : Hom Z X) (g : Hom Z Y) : Hom Z (tensor X Y) :=
  morphism (fun x => ⟨f.1 x, g.1 x⟩) (splitSum f.2.1 g.2.1)

def NPair_beta (f : Hom Z X) (g : Hom Z Y) :
    Prod (Parallel (compose (pair f g) (projectL X Y)) f) (Parallel (compose (pair f g) (projectR X Y)) g) :=
  ⟨.refl f, .refl g⟩

def NPair_unique (h : Hom Z (tensor X Y)) (f : Hom Z X) (g : Hom Z Y)
    (l : Parallel (compose h (projectL X Y)) f) (r : Parallel (compose h (projectR X Y)) g) :
    Parallel h (pair f g) := ⟨fun x => N1.PropLift.mk (congrArg2 Prod.mk (l.1 x).2 (r.1 x).2), splitSum l.2 r.2⟩

def injectL X Y := reverseMap (projectL (dual X) (dual Y))
def injectR X Y := reverseMap (projectR (dual X) (dual Y))
def copair (f : Hom X Z) (g : Hom Y Z) :=
  reverseMap (pair (reverseMap f) (reverseMap g))

def NCopair_beta {Z X Y : Polar} (f : Hom X Z) (g : Hom Y Z) :
    Prod (Parallel (compose (injectL X Y) (copair f g)) f) (Parallel (compose (injectR X Y) (copair f g)) g) :=
  ⟨.refl f, .refl g⟩

def NCopair_unique {Z X Y : Polar} (h : Hom (plus X Y) Z) (f : Hom X Z) (g : Hom Y Z)
    (l : Parallel (compose (injectL X Y) h) f) (r : Parallel (compose (injectR X Y) h) g) :
    Parallel h (copair f g) := swap (NPair_unique (reverseMap h) (reverseMap f) (reverseMap g) (swap l) (swap r))

def IsPosOnly.tensor (f : IsPosOnly X) (g : IsPosOnly Y) : IsPosOnly (tensor X Y) := splitSum f g
def IsEmptyObj.dual (h : IsEmptyObj X) : IsEmptyObj (dual X) := swap h
def IsEmptyObj.tensor (hx : IsEmptyObj X) (hy : IsEmptyObj Y) : IsEmptyObj (tensor X Y) :=
  ⟨fun p => hx.1 p.1, splitSum hx.2 hy.2⟩
def IsSubSing.dual (h : IsSubSing X) : IsSubSing (dual X) := swap h
def NComp_unit_left (f : Hom X Y) : Parallel (compose (identity X) f) f := .refl f
def NComp_unit_right (f : Hom X Y) : Parallel (compose f (identity Y)) f := .refl f

def NComp_assoc (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    Parallel (compose (compose f g) h) (compose f (compose g h)) := .refl _
def signLE (s t : Option θ) := Sum (Same s (some .π)) (Sum (Same s t) (Same t (some .τ)))
def flipSign {s t : Option θ} (h : Same s t) := ap (Option.map ε) h
def signLE_reverse : signLE s t → signLE (Option.map ε t) (Option.map ε s) :=
  splitSum (fun h => .inr (.inr (flipSign h)))
    (splitSum (fun h => .inr (.inl (rev (flipSign h))))
      (fun h => .inl (flipSign h)))

def ofPolarity (s : Option θ) : (Polar : Type (u+1)) :=
  let side (t : Option θ) : Type u := bySign t (N1.ULift Void) (N1.ULift Void) (N1.ULift N1.Unit)
  let clash : ∀ t, side t → side (Option.map ε t) → Void :=
    θ.phases (fun p _ => p.2) (fun _ r => r.2) (fun p _ => p.2)
  ⟨side s, side (Option.map ε s), clash s⟩
def Truth := ofPolarity (some .τ)
def ZeroObj := dual Truth
def PointMap s t := Hom (ofPolarity s) (ofPolarity t)
def pointUnit := N1.ULift.up tick
def absurdPoint {A} (e : N1.ULift Void) : A := abort e.2

def pointLE : ∀ s t, PointMap s t → signLE s t :=
  θ.phases
    (θ.phases (fun _ => .inr (.inl .refl)) (fun _ => .inr (.inr .refl))
      (fun m => absurdPoint (m.2.1 pointUnit)))
    (θ.phases (fun m => absurdPoint (m.1 pointUnit)) (fun _ => .inr (.inr .refl))
      (fun m => absurdPoint (m.1 pointUnit)))
    (fun _ _ => .inl .refl)

def point_morphism s t : Equivalent (PointMap s t) (signLE s t) :=
  ⟨pointLE s t, splitSum
    (fun e => e.2 ▸ morphism absurdPoint (fun _ => pointUnit))
    (splitSum (fun e => e.2 ▸ identity _)
      (fun e => e.2 ▸ morphism (fun _ => pointUnit) absurdPoint))⟩

def tau_ne_pi (h : Same θ.τ .π) : Void :=
  N1.eq_ind θ .τ (fun s _ => s.choose N1.Unit Void) tick _ h
def epsilon_no_fix : ∀ s : θ, Refutation (Same s (ε s)) := θ.cases tau_ne_pi (fun h => tau_ne_pi (rev h))
def two := plus top top
def left : two.pos := .inl tick
def right : two.pos := .inr tick
def exchange : Hom two two := morphism (fun p => (ε p.1).choose left right) id
def points_distinct (h : Same left right) := tau_ne_pi (ap N1.fst h)

def generators :=
  let moved : Refutation (Same (exchange.1 left) left) := fun h => points_distinct (rev h)
  let twice : Same ((compose exchange exchange).1 left) left := .refl
  let separated (h : IsSubSing (Lift top)) : Void :=
    let a : (Lift top).pos := ⟨N1.Unit, tick⟩
    N1.eq_ind _ a (fun p _ => p.1) tick _ (h.1 a ⟨Void, tick⟩)
  let guarded s :=
    let X := StageGuard s s.succ top
    let p : X.pos := ⟨⟨0, .refl⟩, tick⟩
    Prod.mk (fun h : IsEmptyObj X => h.1 p)
      (fun m : Hom X (StageGuard s s top) => StageGuard_irreflexive s (m.1 p).1)
  ((fun h : IsEmptyObj top => h.1 tick), (fun h : IsPosOnly bottom => h tick),
    (fun h : IsSubSing two => points_distinct (h.1 left right)),
    (moved, twice), separated, guarded)

def dualLift X :
    let A := Lift (dual X)
    let B := dual (Lift X)
    Prod (Same A.pos B.pos) (Same A.neg B.neg) := ⟨.refl, .refl⟩

def tau_of_not_pi : ∀ b : θ, Refutation (Same b .π) → Same b .τ :=
  θ.cases (fun _ => .refl) (fun deny => abort (deny .refl))
def verified (check : Nat → θ) R
    (refute : Sigma Nat (fun n => Same (check n) .π) → R) (deny : Refutation R) n :=
  tau_of_not_pi (check n) (fun h => deny (refute ⟨n, h⟩))
def Staged.reflect (_ : StageLT s t) (p : Staged s P) : Staged t P := mk p.proof

def asLater : StageLT s t → LE (Nat.succ s) t
  | ⟨g, h⟩ => ⟨g, chain (add_succ_r g s) h⟩
def Binding t (p : Staged s P) :=
  Sigma (StageLT s t) fun later => Same (Staged.reflect later p).proof p.proof

def binding_exact t (p : Staged s P) :
    Equivalent (Binding t p) (StageLT s t) := ⟨N1.fst, fun gap => ⟨gap, .refl⟩⟩

def Staged.next (p : Staged s P) : Staged s.succ P := reflect ⟨0, .refl⟩ p

def reflectHQ {P : Prop} (p : P) := (atFive p).next.liftProof
def ftn1_root := ftn_theorem_staged.next.next.proof

def hq_compass := reflectHQ ftn2_compass_sos
def hq_s4 := reflectHQ ftn2_s4_refolds
def hq_laver := reflectHQ ftn2_laver_self_dist
def hq_hopf := reflectHQ ftn2_hopf_s1_fiber
def hq_sink := reflectHQ ftn2_lyap_sink_sos

def witness := @N1.witness
def ftn_v2_stage6_core :=
  (witness ftn_theorem, (atZero k4_1plus3_prime_above_9_4,
    hq_compass, hq_s4, hq_laver, hq_hopf, hq_sink), evidence Type)
def ref_stage6 := (N1.atStage 6 ftn_v2_stage6_core).next.proof

def polarClosure (X : Polar) (p : X.pos) :
    Prod (Refutation (Hom X (dual X))) (Hom (dual X) X) :=
  ⟨fun m => X.2.2 p (m.1 p), morphism (fun _ => p) (fun _ => p)⟩

def ftn_v2_theorem := (witness ftn_v2_stage6_core, polarClosure top tick)
def ftn_v2_consistent := ftn_v2_theorem.2.1
def ftn_v2_explosion := ftn_v2_theorem.2.2
def closure := (N1.atStage 7 ftn_v2_theorem).next.proof
def fromSix (p : P) := (N1.atStage 6 p).next.next.proof
def irreducible := fromSix generators
def elevator := fromSix dualLift
def pi01 := fromSix verified
def scaffold_witnesses :=
  (witness irreducible, witness closure, witness elevator, witness pi01)

def lift_witnesses (X : Polar) := ((fun p : X.pos => (X.pos, p)), fun r : X.neg => (X.pos, r))
def downward_refutation_collapse X (deny : IsPosOnly (Lift X)) : IsPosOnly X :=
  fun r => deny (X.pos, r)
def downward_pi01_collapse : ∀ b : θ, DN (N1.ULift (Same b .τ)) → Same b .τ :=
  θ.cases (fun _ => .refl) (fun h => abort (h (fun e => tau_ne_pi (rev e.2))))

/-! ## Diagonal arguments -/
def Covers (R : B → B → Type w) (f : A → A → B) :=
  ∀ g : A → B, Sigma A (fun a => ∀ x, R (f a x) (g x))

def diagonal R (f : A → A → B)
    (cover : Covers R f) (step : B → B) : Sigma B (fun b => R b (step b)) :=
  let ⟨a, h⟩ := cover (fun x => step (f x x))
  ⟨f a a, h a⟩

def lawvere_fixed_point_pointwise A B (f : A → A → B)
    (cover : Covers Same f) (step : B → B) : Sigma B (fun b => Same (step b) b) :=
  let ⟨b, h⟩ := diagonal Same f cover step
  ⟨b, rev h⟩

def lawvere_fixed_point A (B : Type v) (f : A → A → B)
    (surj : ∀ g, Sigma A (fun a => Same (f a) g)) :=
  lawvere_fixed_point_pointwise A B f (fun g =>
    let ⟨a, h⟩ := surj g
    ⟨a, fun _ => h.2 ▸ .refl⟩)

def russell_no_naive_comprehension A (mem : A → A → Type v)
    (cover : Covers Equivalent mem) : Void :=
  let ⟨P, reject, accept⟩ := diagonal Equivalent mem cover Refutation
  let deny : Refutation P := fun p => reject p p
  deny (accept deny)

def no_point_surjection (f : A → A → B)
    (step : B → B) (free : ∀ b, Refutation (Same b (step b))) (cover : Covers Same f) :=
  let ⟨b, h⟩ := diagonal Same f cover step
  free b h

def polarity_escape A (f : A → A → θ) := no_point_surjection f ε epsilon_no_fix
def all_universe_closure := polarClosure Truth pointUnit
def zero_ne_truth (h : Same ZeroObj Truth) :=
  ((ap Polar.pos h).2 ▸ pointUnit : ZeroObj.pos).2

def pi01_collapse :=
  let Laws := Type _
  let U : Laws := Type _
  let collapse (check : Nat → θ) (h : DN (N1.ULift (∀ n, Same (check n) .τ) : U)) n :=
    downward_pi01_collapse (check n) (fun deny => h (fun all => deny ⟨all.1, all.2 n⟩))
  ((PUnit.unit : (Cycle.State 1 : Laws)), collapse)

def strict_stage_irreflexive := StageGuard_irreflexive
def Irreducibility_witness :=
  (witness irreducible, strict_stage_irreflexive, prime_non_degeneracy)
def Decomposition_witness :=
  let Laws := Type _
  let U : Laws := Type _
  (PrimeArithmetic_witness, PolynomialReflection_witness, witness closure,
    (zero_ne_truth : (_ : Laws)), (all_universe_closure : (_ : U)))

def PhaseDichotomy_witness :=
  (finite_no_self_succ, add_cancel_l, hilbert_hotel_iso, disprove_cardinal_cancellation)
def pairAt {A B : Type u} (a : A) (b : B) := (a,b)
def fourAt {A B C D : Type u} (a : A) (b : B) (c : C) (d : D) := (a,b,c,d)
def VerticalFrontier_witness :=
  fourAt lift_witnesses pi01_collapse downward_refutation_collapse
    (polarity_escape, strict_stage_irreflexive)

def ftn_v2_4pillar_theorem :=
  (Irreducibility_witness, pairAt Decomposition_witness
    (PhaseDichotomy_witness, VerticalFrontier_witness))

def pillars := N1.atStage 8 ftn_v2_4pillar_theorem
def laterPillars t (gap : StageLT 8 t) := (gap, Staged.reflect gap pillars)
def recoverPillars t (gap : StageLT 8 t) :
    Eq (laterPillars t gap).2.proof ftn_v2_4pillar_theorem := Eq.refl _

/-! ## Stage laws -/
def Stages.Judgment (A : Type) := Nat → Sum A Nat → Type
def Stages.Safe (H : A → Type) (D : Judgment A) (s : Nat) := ∀ a, Not0 (H a) → Not0 (D s (.inl a))
def Stages.Truth (H : A → Type) (D : Judgment A) : Sum A Nat → Type := splitSum H (Safe H D)
def Stages.Derives (H : A → Type) : Judgment A := fun t => splitSum H (fun s => LT s t)
def Stages.Included (D V : Judgment A) := ∀ t c, D t c → V t c
def Stages.Same (D V : Judgment A) := Prod (Included D V) (Included V D)
def Stages.Sound H (D : Judgment A) := Included D (fun _ => Truth H D)
def Stages.Persistent (D : Judgment A) := ∀ s t, LE s t → ∀ c, D s c → D t c
def Stages.NoSelf (D : Judgment A) := ∀ s, Not0 (D s (.inr s))
def Stages.Admissible H (D : Judgment A) := Prod (Sound H D) (Prod (Persistent D) (NoSelf D))
def Stages.Maximal H (D : Judgment A) :=
  Prod (Admissible H D) (∀ V, Admissible H V → Included D V → Included V D)
def Stages.Complete H (D : Judgment A) := ∀ c, Truth H D c → Sigma _ fun t => D t c
def Stages.Stable (D : Judgment A) := ∀ s t a, D s (.inl a) → D t (.inl a)

def Stages.Grows (D : Judgment A) := ∀ s : Nat, Sigma _ fun c => Prod (D s.succ c) (Not0 (D s c))
def Stages.Requirements H (D : Judgment A) :=
  Prod (Admissible H D) (Prod (Complete H D) (Prod (Stable D) (Grows D)))
def Stages.safe (h : Sound H D) s : Safe H D s := fun a f p => f (h s (.inl a) p)
def Stages.noEarly (p : Persistent D) (n : NoSelf D) s t (d : D t (.inr s)) : LT s t :=
  let deny l : LT s t := abort (n s (p t s l _ d))
  (natCompare s t).fold id (fun e => deny ⟨0, rev e⟩) (fun l => deny ⟨l.1.succ, l.2⟩)

def Stages.upperBound (h : Admissible H D) : Included D (Derives H) :=
  fun t => splitSum (fun a => h.1 t (.inl a)) (fun s => noEarly h.2.1 h.2.2 s t)

def Stages.clock (p : Persistent D) (n : NoSelf D) (b : Stable D) (g : Grows D)
    s t : Equivalent (D t (.inr s)) (LT s t) :=
  let next := strong_ind (fun k => D (Nat.succ k) (.inr k)) fun k ih =>
    let ⟨c, now, fresh⟩ := g k
    splitSum (P := fun x => D k.succ x → Not0 (D k x) → D k.succ (.inr k))
      (fun a d f => abort (f (b _ k a d)))
      (fun r d f => (split_le r k (lt_succ_le r k (noEarly p n r _ d))).fold
        (fun e => e.2 ▸ d)
        (fun l => abort (f (p _ k (asLater l) _ (ih r l))))) c now fresh
  ⟨noEarly p n s t, fun l => p _ t (asLater l) _ (next s)⟩

def Stages.characterize (h : Requirements H D) : Same D (Derives H) :=
  let ⟨adm, complete, stable, grows⟩ := h
  ⟨upperBound adm, fun t => splitSum
    (fun a d => stable _ t a (complete (.inl a) d).2)
    (fun s => (clock adm.2.1 adm.2.2 stable grows s t).2)⟩

def Stages.meets {H} {D : Judgment A} (h : Same D (Derives H)) : Requirements H D :=
  let ⟨read, write⟩ := h
  let stable : Stable D := fun s t a d => write t _ (read s (.inl a) d)
  let persist : Persistent D := fun s t ⟨j, hj⟩ => splitSum (stable s t) fun r d =>
    let later := N1.nat_ind (fun i => LT r (add i s)) j (read s (.inr r) d)
      (fun _ l => ⟨l.1.succ, ap Nat.succ l.2⟩)
    write t (.inr r) (hj.2 ▸ later)
  let deny : NoSelf D := fun s d => StageGuard_irreflexive s (read s (.inr s) d)
  let next (s : Nat) := write s.succ (.inr s) ⟨0, .refl⟩
  ⟨⟨fun t => splitSum (fun a => read t (.inl a)) (fun s _ a f d => f (read s (.inl a) d)), persist, deny⟩,
    splitSum (fun a e => ⟨0, write 0 (.inl a) e⟩) (fun s _ => ⟨Nat.succ s, next s⟩),
    stable, fun s => ⟨.inr s, next s, deny s⟩⟩
def Stages.realized (H : A → Type) : Requirements H (Derives H) := meets ⟨fun _ _ => id, fun _ _ => id⟩

def Stages.maximalIff : Equivalent (Maximal H D) (Requirements H D) :=
  ⟨fun m => meets ⟨upperBound m.1, m.2 _ (realized H).1 (upperBound m.1)⟩,
   fun h => ⟨h.1, fun _ a _ t c d => (characterize h).2 t c (upperBound a t c d)⟩⟩

def Stages.agreement (d : Maximal H D) (v : Maximal H V) : Same D V :=
  let embed {X Y} (m : Maximal H X) (a : Maximal H Y) t c p :=
    (characterize (maximalIff.1 m)).2 t c (upperBound a.1 t c p)
  ⟨embed v d, embed d v⟩

def Stages.Previous (D : Judgment A) (a : A) : Nat → Type := ind Void (fun k _ => D k (.inl a))
def Stages.Step (H : A → Type) (D : Judgment A) : Judgment A := fun t =>
  splitSum (fun a => Sum (H a) (Previous D a t)) (fun s => Prod (LT s t) (Safe H D s))

def Stages.reference (H : A → Type) : Same (Derives H) (Step H (Derives H)) :=
  ⟨fun _ => splitSum (fun _ => .inl) (fun _ l => ⟨l, fun _ f => f⟩),
   fun t => splitSum (fun a d => d.fold id
     (N1.nat_ind (fun k => Previous (Derives H) a k → H a) t abort (fun _ _ => id))) (fun _ q => q.1)⟩

def Stages.verifier {H} {D V : Judgment A} (rule : Same D (Step H D)) (publicProof : Same V D) : Same V (Derives H) :=
  let read a : ∀ t, D t (.inl a) → H a := ind
    (fun d => (rule.1 0 (.inl a) d).fold id abort)
    (fun k ih d => (rule.1 k.succ (.inl a) d).fold id ih)
  let ⟨proof, publish⟩ := publicProof
  let write t c d := publish t c (rule.2 t c d)
  ⟨fun t => splitSum (fun a d => read a t (proof t (.inl a) d)) (fun s d => (rule.1 t _ (proof t (.inr s) d)).1),
   fun t => splitSum (fun a d => write t (.inl a) (.inl d))
     (fun s d => write t (.inr s) ⟨d, fun a f p => f (read a s p)⟩)⟩

def stage_laws := (@Stages.realized, @Stages.clock, @Stages.maximalIff,
  @Stages.agreement, @Stages.reference, @Stages.verifier)

def position_laws :=
  let U := Type _
  ((polarity_basis : (P : θ → U) → _), epsilon_twice, epsilon_no_fix,
    position_period, (point_morphism : (s t : Option θ) → (_ : U)), @signLE_reverse)

def phase_laws :=
  (atZero HQ.phase_faithful, atZero HQ.phase_conjugate, atZero HQ.phase_square,
    atZero HQ.phase_cubic, atZero HQ.phase_unit)

def polarized_maps := fourAt NDual_involution @NComp_unit_left @NComp_unit_right
  (fourAt @NComp_assoc @NPair_beta @NPair_unique (pairAt @NCopair_beta @NCopair_unique))
def generator_laws := (irreducible, @NTop_unique, @NZero_unique,
  fourAt @IsEmptyObj.dual @IsEmptyObj.tensor @IsPosOnly.tensor @IsSubSing.dual)

def counting_laws :=
  (nno_universal, natCompare, natSign_reverse,
    finite_no_embedding, finite_no_hotel, hilbert_hotel_iso)

def diagonal_laws :=
  let U := Type _
  let V := Type _
  ((lawvere_fixed_point_pointwise : (A : U) → (B : V) → _),
    (lawvere_fixed_point : (A : U) → (B : V) → _),
    (russell_no_naive_comprehension : (A : U) → (mem : A → A → V) → _),
    (@no_point_surjection : {_A : U} → {_B : V} → _), (polarity_escape : (A : U) → _))

/-! ## The foundation theorem -/
def FTN :=
  let Laws := Type _
  let U : Laws := Type _
  ((ftn_v2_4pillar_theorem : (_ : Laws)), (ftn1_root, ref_stage6, closure),
    pairAt (position_laws, phase_laws)
    (fourAt (pairAt generator_laws polarized_maps)
      counting_laws (diagonal_laws : Prod ((A B : U) → _) _)
      (stage_laws, (@binding_exact : {_s : Nat} → {_P : U} → _))))

def foundation := ftn_v2_4pillar_theorem
def FTN_staged := N1.atStage 8 FTN
def FTN_binding (t : Nat) : Equivalent (Binding t FTN_staged) (StageLT 8 t) := binding_exact t FTN_staged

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
#print axioms epsilon_no_fix
#print axioms polarity_escape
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
