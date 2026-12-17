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

/-! # The Fundamental Theorem of N

Which parts of mathematics survive a change of presentation? FTN asks
what constructions are forced by the way proofs and operations compose.

* Inference. Identity and substitution characterize the consequence
  relations that admit a polarized semantics (`Consequence.representation`).
  Across all such relations the only unavoidable conclusions are the
  supplied premises (`Consequence.unavoidable`).
* Construction. An operation that respects every homomorphism between
  interpretations of a constant and binary signature is given by one
  finite expression (`Formula.uniform`). With one transition this gives
  a unique count, or a signed offset for reversible systems (`step_count`,
  `reversible_count`). Positive integers have a unique irredundant
  multiplicative basis (`primes_unique_basis`).
* Arithmetic. The rules for arithmetic and induction on their proofs,
  with persistence, no self-certification and growth at each step,
  determine a unique history up to mutual derivability (`Omega.foundation`).
  Its ordinary claims agree with evaluation (`Omega.exact`). Its certificate
  for s appears at s + 1, exactly when a growing tower can first encode
  all predicates on level s (`Omega.recover`).
* Geometry. Among signed Cayley–Dickson bases, associativity and
  noncommutativity select dimension four (`CD.unique_level`). A unit
  shift and two turns force Hamilton multiplication wherever the action
  is defined on Hurwitz inputs (`HQ.action_forced`). A nonzero rational
  readout multiplying on products and adding on perpendicular sums must
  be the squared norm (`Detector.exact`). Its reciprocal scales the
  conjugate to invert every nonzero rational quaternion (`HQ.division`).

The scope of uniqueness matters. The ω-rule requires a proof for every
natural number. It gives no finite decision procedure. Across all ordinary interpretations,
only certificates for earlier stages are forced (`Stages.unavoidable`).
Certification concerns this calculus.
The tag 8 records where the results were assembled. Its minimality and
the equivalence of all possible foundations remain unproved.
-/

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

def lt_then_le {r s t : Nat} (l : LT r s) (e : LE s t) : LT r t :=
  let later := N1.nat_ind (fun i => LT r (add i s)) e.1 l
    (fun _ h => ⟨h.1.succ, ap Nat.succ h.2⟩)
  e.2.2 ▸ later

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
def generatorProduct {S : Nat → Type} : List (Sigma Nat S) → Nat := List.fold 1 (fun p _ n => mul n p.1)
def Generates (S : Nat → Type) n := Sigma (List (Sigma Nat S)) fun w => E (generatorProduct w) n
def Factors := List (Sigma Nat Prime)
def product : Factors → Nat := generatorProduct
def Factorization := Generates Prime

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

def Equivalent (A : Type u) (B : Type v) := Prod (A → B) (B → A)

/-! ## The unique basis for multiplicative generation -/
def GeneratesAll S := ∀ n, nonzero n → Generates S n

def generator_forced (S : Nat → Type) p (hp : Prime p) (d : Generates S p) : S p :=
  List.rec (motive := fun w : List (Sigma Nat S) => E (generatorProduct w) p → S p)
    (fun e => abort ((prime_non_degeneracy p hp).2 (rev e)))
    (fun a b ih e => (hp.2 a.1 ⟨generatorProduct b,e⟩).fold
      (fun h => ih (chain (rev (mul_one_r _)) (chain (ap (mul (generatorProduct b)) (rev h)) e)))
      (fun h => h.2 ▸ a.2)) d.1 d.2

def generates_iff (S : Nat → Type) : Equivalent (GeneratesAll S) (∀ p, Prime p → S p) :=
  ⟨fun all p hp => generator_forced S p hp (all p (prime_non_degeneracy p hp).1),
   fun contains n nz =>
     let ⟨v,h⟩ := factor_nonzero n nz
     h.2 ▸ List.rec (motive := fun w => Generates S (product w)) ⟨.nil,refl⟩
       (fun p _ ih => ⟨.cons ⟨p.1,contains p.1 p.2⟩ ih.1,ap (mul · p.1) ih.2⟩) v⟩

def prime_dec : ∀ n, Dec (Prime n)
  | 0 => .inr fun hp => (prime_non_degeneracy 0 hp).1 refl
  | 1 => .inr fun hp => (prime_non_degeneracy 1 hp).2 refl
  | .succ (.succ n) =>
    let ⟨p,hp,d⟩ := exists_prime_divisor n
    (nat_dec p n.succ.succ).fold (fun h => .inl (h.2 ▸ hp))
      (fun ne => .inr fun h => (h.2 p d).fold (prime_non_degeneracy p hp).2 ne)

def Without (S : Nat → Type) a p := Prod (S p) (Not0 (E p a))
def MultiplicativeBasis (S : Nat → Type) :=
  Prod (GeneratesAll S) (∀ a, S a → Prod (nonzero a) (Refutation (Generates (Without S a) a)))

def primes_unique_basis (S : Nat → Type) :
    Equivalent (MultiplicativeBasis S) (∀ a, Equivalent (S a) (Prime a)) :=
  ⟨fun ⟨all,irr⟩ a =>
    let contains := (generates_iff S).1 all
    ⟨fun sa => (prime_dec a).fold id fun no =>
      let ⟨nz,necessary⟩ := irr a sa
      abort (necessary ((generates_iff (Without S a)).2
        (fun p hp => ⟨contains p hp, fun e => no (e.2 ▸ hp)⟩) a nz)), contains a⟩,
   fun h => ⟨(generates_iff S).2 (fun p => (h p).2), fun a sa =>
     let hp := (h a).1 sa
     ⟨(prime_non_degeneracy a hp).1, fun d => (generator_forced (Without S a) a hp d).2 refl⟩⟩⟩

-- Build a positive common multiple, then take a prime divisor of its successor.
def common_multiple : ∀ n, Sigma Nat fun t => ∀ p, Prime p → LE p n → Divides p t.succ
  | 0 => ⟨0, fun p hp l => (split_le p 0 l).fold
      (fun e => abort ((prime_non_degeneracy p hp).1 e)) (fun h => clash h.2.2)⟩
  | .succ n =>
    let ⟨t,ih⟩ := common_multiple n
    ⟨add t (mul n t.succ), fun p hp l => (split_le p n.succ l).fold
      (fun e => ⟨t.succ, chain (ap (mul t.succ) e) (mul_comm t.succ n.succ)⟩)
      (fun lt => div_trans p t.succ (mul n.succ t.succ) (ih p hp (lt_succ_le p n lt)) ⟨n.succ,refl⟩)⟩

def bounded_incomplete (S : Nat → Type) n (bound : ∀ p, S p → LE p n) :
    Sigma Nat fun p => Prod (Prime p) (Refutation (Generates S p)) :=
  let ⟨t,all⟩ := common_multiple n
  let ⟨p,hp,q,h⟩ := exists_prime_divisor t
  ⟨p,hp,fun d =>
    let ⟨v,e⟩ := all p hp (bound p (generator_forced S p hp d))
    nonunit p hp (cancel_blocks p 1 v q
      (chain h (chain (up (rev e)) (add_comm 1 (mul v p)))))⟩

def primes_complete (n : Nat) : Equivalent (Generates Prime n) (nonzero n) :=
  ⟨fun ⟨v,h⟩ e =>
    List.rec (motive := fun w => nonzero (product w)) (fun k => clash k.2)
      (fun p w ih k => ih (mul_cancel_r_pos p.2.1.1.succ (product w) 0
        (chain (ap (mul (product w)) (rev (shape _ p.2.1))) k))) v (chain h e),
   (generates_iff Prime).2 (fun _ => id) n⟩

/-! ## Arithmetic witnesses -/
-- A bundle's type is the product of the statements of its witnesses.
def N1.statement {A : Type u} (_ : A) := A

-- Cancellation, division, prime factorization and uniqueness of multiplicities.
def PrimeArithmetic_witness := (add_cancel_l, mul_cancel_l, euclid_div, dec_divides,
  exists_prime_divisor, euclid_gcd_bezout, euclid_lemma, fta_existence, fta_uniqueness,
  generates_iff, primes_complete, primes_unique_basis, bounded_incomplete)

def PrimeArithmetic := N1.statement PrimeArithmetic_witness
def PrimeArithmetic_witness_staged := N1.atStage 8 PrimeArithmetic_witness

def PolynomialReflection_witness := (cayley_add_comp, cayley_mul_comp, cayley_add_reflect,
  cayley_mul_reflect, norm_sound, semiring_reflection)
def PolynomialReflection := N1.statement PolynomialReflection_witness
def PolynomialReflection_witness_staged := N1.atStage 8 PolynomialReflection_witness

/-! ## Finite rooms and Hilbert’s hotel -/
def Iso (A B : Type u) := Sigma (A → B) fun f => Sigma (B → A) fun g =>
  Prod (∀ a, N1.Eq A (g (f a)) a) (∀ b, N1.Eq B (f (g b)) b)
def nno_rec (X : Type u) (z : X) (step : X → X) : Nat → X := ind z (fun _ => step)

def nno_universal (X : Type u) (z : X) (step : X → X) :
    Sigma (Nat → X) fun f => Prod (Same (f 0) z)
      (Prod (∀ n : Nat, N1.Eq X (f n.succ) (step (f n)))
        (∀ g : Nat → X, N1.Eq X (g 0) z → (∀ n : Nat, N1.Eq X (g n.succ) (step (g n))) →
          ∀ n, N1.Eq X (g n) (f n))) :=
  ⟨nno_rec X z step, refl, fun _ => refl, fun _ start next =>
    ind start (fun k ih => chain (next k) (ap step ih))⟩

-- A counting system is forced already by a clock and rigidity of its endomorphisms.
def Counts {A B : Type} (z : A) (s : A → A) (b : B) (t : B → B) (f : A → B) :=
  Prod (Same (f z) b) (∀ a, Same (f (s a)) (t (f a)))

def Counting {A B : Type} (z : A) (s : A → A) (b : B) (t : B → B) :=
  Sigma (A → B) fun f => Prod (Counts z s b t f)
    (∀ g, Counts z s b t g → ∀ a, Same (g a) (f a))

def NNO {A : Type} (z : A) (s : A → A) := ∀ B : Type, ∀ b t, Counting z s (B := B) b t

def CountNat (A : Type) (z : A) (s : A → A) : Counting 0 Nat.succ z s :=
  let ⟨f, h, k, unique⟩ := nno_universal A z s
  ⟨f, ⟨h, k⟩, fun g c => unique g c.1 c.2⟩

def Counting.rigid (z : A) (s : A → A) :=
  Prod (Sigma (A → Nat) (Counts z s 0 Nat.succ)) (∀ f, Counts z s z s f → ∀ a, Same (f a) a)

def counting_rigidity {A : Type} (z : A) (s : A → A) : Equivalent (NNO z s) (Counting.rigid z s) :=
  ⟨fun h =>
    let u := h A z s
    let v := h Nat 0 Nat.succ
    ⟨⟨v.1, v.2.1⟩, fun f c a => chain (u.2.2 f c a) (rev (u.2.2 id ⟨refl, fun _ => refl⟩ a))⟩,
   fun ⟨⟨g, hz, hs⟩, rigid⟩ B b t =>
    let f := nno_rec A z s
    let r := nno_rec B b t
    let back := rigid (fun a => f (g a)) ⟨ap f hz, fun a => ap f (hs a)⟩
    ⟨fun a => r (g a), ⟨ap r hz, fun a => ap r (hs a)⟩, fun k c a =>
      chain (ap k (rev (back a))) ((nno_universal B b t).2.2.2 (fun n => k (f n)) c.1 (fun n => c.2 (f n)) (g a))⟩⟩

def nno_unique {A : Type} (z : A) (s : A → A) (h : NNO z s) :
    Sigma (Iso Nat A) fun e => Prod (Counts 0 Nat.succ z s e.1)
      (Prod (Counts z s 0 Nat.succ e.2.1)
        (Prod (∀ f, Counts 0 Nat.succ z s f → ∀ n, Same (f n) (e.1 n))
          (∀ g, Counts z s 0 Nat.succ g → ∀ a, Same (g a) (e.2.1 a)))) :=
  let f := nno_rec A z s
  let ⟨g, ⟨hz, hs⟩, unique⟩ := h Nat 0 Nat.succ
  let back := ((counting_rigidity z s).1 h).2 (fun a => f (g a)) ⟨ap f hz, fun a => ap f (hs a)⟩
  let forth : ∀ n, Same (g (f n)) n := ind hz fun n ih => chain (hs (f n)) (ap Nat.succ ih)
  ⟨⟨f, g, forth, back⟩, ⟨refl, fun _ => refl⟩, ⟨hz, hs⟩, (CountNat A z s).2.2, unique⟩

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

/-! ## Arithmetic with the ω-rule -/
def assign {A : Type} (x : A) (r : Nat → A) : Nat → A := ind x (fun i _ => r i)
-- Depth bounds are arbitrary. Variables are de Bruijn indices in an assignment.
-- The two phases select ∧/∨ or ∀/∃. Negation occurs only at literals.
def Omega.Term := Sigma Nat Expr
def Omega.Lit := Prod (Prod θ θ) (Prod Term Term)
def Omega.Form : Nat → Type := ind Lit fun _ F => Sum Lit (Prod θ (Sum (Prod F F) F))
def Omega.Judgment := ∀ n, Form n → (Nat → Nat) → Type
def Omega.test (s : Prod θ θ) (x y : Nat) :=
  s.1.choose (s.2.choose (E x y) (Not0 (E x y))) (s.2.choose (LE x y) (LT y x))
def Omega.atom (l : Lit) (r : Nat → Nat) :=
  let val (t : Term) := eval r t.1 t.2
  test l.1 (val l.2.1) (val l.2.2)
def Omega.check (l : Lit) (r : Nat → Nat) :=
  let val (t : Term) := poly_eval r (norm t.1 t.2)
  test l.1 (val l.2.1) (val l.2.2)
def Omega.Holds : Judgment :=
  ind atom fun _ ih => splitSum atom fun ⟨s,c⟩ => c.fold
    (fun ⟨a,b⟩ r => s.choose (Prod (ih a r) (ih b r)) (Sum (ih a r) (ih b r)))
    (fun a r => s.choose (∀ i, ih a (assign i r)) (Sigma Nat fun i => ih a (assign i r)))

-- The rules inspect polynomial certificates only at leaves. The universal rule
-- requires a derivation for every natural number under the extended assignment.
def Omega.Closed (J : Judgment) :=
  Prod (∀ l r, check l r → J 0 l r) (∀ k : Nat, Prod (∀ l r, check l r → J k.succ (N1.Sum.inl l) r)
    (Prod (∀ a b r, J k a r → J k b r → J k.succ (N1.Sum.inr (.τ,.inl (a,b))) r)
    (Prod (∀ a b r, Sum (J k a r) (J k b r) → J k.succ (N1.Sum.inr (.π,.inl (a,b))) r)
    (Prod (∀ a r, (∀ i, J k a (assign i r)) → J k.succ (N1.Sum.inr (.τ,.inr a)) r)
          (∀ a r i, J k a (assign i r) → J k.succ (N1.Sum.inr (.π,.inr a)) r)))))

theorem Omega.reflection (l : Lit) r : Eq (check l r) (atom l r) :=
  congrArg2 (test l.1) (norm_sound r _ l.2.1.2).2 (norm_sound r _ l.2.2.2).2

def Omega.soundRules : Closed Holds :=
  ⟨fun l r h => (reflection l r ▸ h : atom l r), fun _ =>
    ⟨fun l r h => (reflection l r ▸ h : atom l r), fun _ _ _ x y => ⟨x,y⟩, fun _ _ _ h => h,
      fun _ _ h => h, fun _ _ i h => ⟨i,h⟩⟩⟩

def Omega.Included (J K : Judgment) := ∀ n a r, J n a r → K n a r
def Omega.complete {J : Judgment} (rules : Closed J) : Included Holds J :=
  ind (fun l r h => rules.1 l r ((reflection l r).symm ▸ h)) fun k ih =>
    let ⟨literal,both,either,all,one⟩ := rules.2 k
    let goal (s : θ) c := ∀ r, Holds k.succ (N1.Sum.inr (s,c)) r → J k.succ (N1.Sum.inr (s,c)) r
    splitSum (fun l r h => literal l r ((reflection l r).symm ▸ h)) fun ⟨s,c⟩ =>
      splitSum (P := goal s) (fun ⟨a,b⟩ => θ.cases (P := fun t => goal t (.inl (a,b)))
        (fun r h => both a b r (ih a r h.1) (ih b r h.2))
        (fun r h => either a b r (h.fold (fun x => .inl (ih a r x)) (fun y => .inr (ih b r y)))) s)
        (fun a => θ.cases (P := fun t => goal t (.inr a))
          (fun r h => all a r fun i => ih a _ (h i))
          (fun r h => one a r h.1 (ih a _ h.2)) s) c

-- Elimination into every rule-closed judgment is the least derivability relation.
def Omega.Proof n a r := ∀ J : Judgment, Closed J → J n a r
def Omega.exact n a r : Equivalent (Proof n a r) (Holds n a r) :=
  ⟨fun d => d Holds soundRules, fun h _ rules => complete rules n a r h⟩

-- Every sound judgment lies below this calculus. If also closed, it agrees exactly.
def Omega.maximal (J : Judgment) (sound : Included J Holds) n a r :
    J n a r → Proof n a r := fun h => (exact n a r).2 (sound n a r h)
def Omega.unique (J : Judgment) (sound : Included J Holds) (closed : Closed J) n a r :
    Equivalent (J n a r) (Proof n a r) := ⟨maximal J sound n a r,fun d => d J closed⟩

-- ∀x ∃p. 2 ≤ p ∧ (∃q. q*p = x+2) ∧ ∀d ∀q. q*d ≠ p ∨ d = 1 ∨ d = p.
def Omega.primeDivisor : Form 8 :=
  let var (i : Nat) : Atom := .inr i
  let one : Atom := .inl .τ
  let atom (a : Atom) : Term := ⟨0,a⟩
  let v (i : Nat) := atom (var i)
  let times (x y : Nat) : Term := ⟨1,N1.Sum.inr (.inr (var x,var y))⟩
  let two : Expr 1 := N1.Sum.inr (.inl (one,one))
  let next : Term := ⟨2,N1.Sum.inr (.inl (N1.Sum.inl (var 2),two))⟩
  let lit (k : Nat) a b x y : Form k.succ := N1.Sum.inl ((a,b),x,y)
  let bind (k : Nat) s (a : Form k) : Form k.succ := N1.Sum.inr (s,.inr a)
  let join (k : Nat) s (a b : Form k) : Form k.succ := N1.Sum.inr (s,.inl (a,b))
  let factors := bind 3 .π (lit 2 .τ .τ (times 0 1) next)
  let prime : Form 4 := bind 3 .τ (bind 2 .τ (join 1 .π (lit 0 .τ .π (times 0 1) (v 2))
    (join 0 .π ((.τ,.τ),v 1,atom one) ((.τ,.τ),v 1,v 2))))
  bind 7 .τ (bind 6 .π (join 5 .τ (lit 4 .π .τ ⟨1,two⟩ (v 0)) (join 4 .τ factors prime)))

def Omega.primeDivisor_proof (r : Nat → Nat) : Proof 8 primeDivisor r :=
  (exact 8 primeDivisor r).2 fun x =>
    let ⟨p,hp,q,e⟩ := exists_prime_divisor x
    ⟨p,hp.1,⟨q,chain e (add_comm 2 x)⟩,fun d k =>
      (nat_dec (mul k d) p).fold (fun h => .inr (hp.2 d ⟨k,h⟩)) N1.Sum.inl⟩

def Omega.consistent (r : Nat → Nat) :
    Refutation (Proof 0 ((.τ,.τ),⟨0,N1.Sum.inl .π⟩,⟨0,N1.Sum.inl .τ⟩) r) :=
  fun d => clash ((exact 0 _ r).1 d).2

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

def Rat.eq_one (x : Rat) : Equivalent (Eqv x one) (E x.p (add x.d x.n)) :=
  let l := chain (add_zero_r (mul x.p 1)) (mul_one_r x.p)
  let r := binary add (mul_one_l x.d) (mul_one_r x.n)
  ⟨fun e => chain (rev l) (chain e r), fun e => chain l (chain e (rev r))⟩

-- Cancel (p − n) + d, strictly positive when p ≥ n.
def Rat.square_lock (g : Rat) (nn : NonNeg g) (e : Eqv (g.prod g) one) : Eqv g one :=
  have root (k n t : Nat) (h : E (add (mul (add k n) (add k n)) (mul n n))
      (add (mul t.succ t.succ) (sq (add k n) n))) : E (add k n) (add t.succ n) :=
    let r := bind ⟨⟨k,n⟩,t⟩ (fun _ => 0)
    let u := Track.var r 0
    let y := Track.var r 1
    let d := Track.var r 2
    let x := u.plus y
    let f (z : Track r) := ((x.times y).plus (y.times y)).plus (z.times (d.plus u))
    let l := (x.times d).plus ((x.times x).plus (y.times y))
    let a := (x.times d).plus ((d.times d).plus ((x.times y).plus (y.times x)))
    mul_cancel_r_pos (add t k) _ _ (add_cancel_l _ _ _
      (Track.transfer (f x) (f (d.plus y)) l a (ap (add (mul (add k n) t.succ)) h) refl refl))
  (eq_one g).2 (nn.2.2 ▸ root nn.1 g.n g.2 (nn.2.2.symm ▸ (eq_one (g.prod g)).1 e))

-- The four basis squares suffice. The extra equation gᵢgⱼ = gₖ is redundant.
def HQ.metric_rigidity (g : HQ) (u : Rat) (inv : Equal (g.w.prod u) .one)
    (nn : ∀ i, Rat.NonNeg (g i)) (sq : ∀ i, Equal ((g i).prod (g i)) g.w) :
    ∀ i, Equal (g i) .one :=
  have unit : Equal g.w .one :=
    via (Rat.symm (Rat.prod_one g.w)) (via (mulEq (Rat.same g.w) (Rat.symm inv))
      (via (Rat.symm (Rat.prod_assoc g.w g.w u)) (via (Rat.prod_right u (sq .w)) inv)))
  fun i => Rat.square_lock (g i) (nn i) (via (sq i) unit)

def K4.sharp {b energy : Rat} (e : Equal energy .four) :
    Equivalent (Rat.NonNeg ((b.prod energy).sum Rat.nine.neg)) (Rat.NonNeg (b.sum Rat.bound.neg)) :=
  let t := Term.var 0
  let v := fun _ => b
  let f := Term.check v (t.sub (Q.num 9 4).w)
    ((Q.num 1 4).w.prod ((t.prod (Q.num 4 1).w).sub (Q.num 9 1).w)) rfl
  ⟨fun h => Rat.nonneg_of_eqv f (Rat.weight (v := v) 1 4
    (Rat.nonneg_of_eqv (Rat.sum_right _ (mulEq (Rat.same b) (Rat.symm e))) h)), Rat.k4 e⟩

def K4.damping (μ : Rat) : Equivalent
    (Equal (Rat.bound.prod μ) ⟨⟨3,0⟩,0⟩) (Equal μ ⟨⟨4,0⟩,2⟩) :=
  let u : Rat := ⟨⟨4,0⟩,8⟩
  ⟨fun h => via (Rat.symm (Rat.one_prod μ)) (via (mulEq (a := Rat.one) (b := u.prod Rat.bound) refl (Rat.same μ))
    (via (Rat.prod_assoc u Rat.bound μ) (via (mulEq (Rat.same u) h) refl))),
   fun h => via (mulEq (Rat.same Rat.bound) h) refl⟩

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
/-! ## The signed Cayley–Dickson tower -/
-- Each doubling adds a left/right bit, the last bit is the sign.
def CD : Nat → Type := ind θ (fun _ => Prod θ)
def CD.neg : (n : Nat) → CD n → CD n :=
  ind ε fun _ neg x => (x.1, neg x.2)
def CD.conj : (n : Nat) → CD n → CD n :=
  ind id fun k star x => (x.1, x.1.choose (star x.2) (neg k x.2))
def CD.mul : (n : Nat) → CD n → CD n → CD n :=
  ind (fun x y => x.choose y (ε y)) fun k m x y =>
    let a := x.2
    let b := y.2
    x.1.choose (y.1.choose (.τ, m a b) (.π, m b a))
      (y.1.choose (.π, m a (conj k b)) (.τ, neg k (m (conj k b) a)))

def CD.Assoc n := ∀ a b c, Same (mul n (mul n a b) c) (mul n a (mul n b c))
def CD.Comm n := ∀ a b, Same (mul n a b) (mul n b a)
def CD.Defect n := Sigma (CD n) fun a => Sigma (CD n) fun b => Sigma (CD n) fun c =>
  Not0 (Same (mul n (mul n a b) c) (mul n a (mul n b c)))

-- The same associator (i,j,ℓ) survives every left inclusion.
def CD.higher : (k : Nat) → Defect k.succ.succ.succ :=
  ind ⟨(.τ,.τ,.π,.τ), (.τ,.π,.τ,.τ), (.π,.τ,.τ,.τ), fun h =>
    Bool.noConfusion (congrArg (fun x : CD 3 => @Option.isNone PUnit x.2.2.2) h.2)⟩
    fun k ⟨a,b,c,no⟩ => ⟨(.τ,a), (.τ,b), (.τ,c), fun e => no (ap (fun x : CD k.succ.succ.succ.succ => x.2) e)⟩

-- Equality of finite tables gives pointwise equality without function extensionality.
def CD.Rows (A : Type) : Nat → Type := ind (Prod A A) (fun _ t => Prod t t)
def CD.table {A : Type} : (n : Nat) → (CD n → A) → Rows A n :=
  ind (fun f => (f .τ, f .π)) fun _ tab f =>
    (tab (fun x => f (.τ,x)), tab (fun x => f (.π,x)))
def CD.read {A : Type} : (n : Nat) → Rows A n → CD n → A :=
  ind (fun t x => x.choose t.1 t.2) fun _ read t x => read (x.1.choose t.1 t.2) x.2
def CD.lookup {A : Type} : (n : Nat) → (f : CD n → A) → ∀ x, Same (read n (table n f) x) (f x) :=
  ind (fun _ => θ.cases refl refl) fun k ih f x =>
    θ.cases (P := fun b => Same (read k.succ (table k.succ f) (b,x.2)) (f (b,x.2)))
      (ih (fun z => f (.τ,z)) x.2) (ih (fun z => f (.π,z)) x.2) x.1
def CD.atRow {A : Type} (n : Nat) (f g : CD n → A)
    (h : Same (table n f) (table n g)) (x : CD n) : Same (f x) (g x) :=
  chain (rev (lookup n f x)) (chain (ap (fun t => read n t x) h) (lookup n g x))

def CD.symmetric (n : Nat) := atRow n (fun x => table n (mul n x))
  (fun x => table n (fun y => mul n y x))
def CD.commutative (n : Nat) (h : Same (table n (fun x => table n (mul n x)))
    (table n (fun x => table n (fun y => mul n y x)))) : Comm n :=
  fun x => atRow n _ _ (symmetric n h x)
def CD.hamilton : Assoc 2 :=
  let m := mul 2
  let lhs a b c := m (m a b) c
  let rhs a b c := m a (m b c)
  let tab (f : CD 2 → CD 2 → CD 2 → CD 2) a := table 2 (fun b => table 2 (f a b))
  fun a b => atRow 2 (lhs a b) (rhs a b) (atRow 2 (fun j => table 2 (lhs a j)) (fun j => table 2 (rhs a j)) (atRow 2 (tab lhs) (tab rhs) refl a) b)
def CD.unique_level : ∀ n, Equivalent (Prod (Assoc n) (Not0 (Comm n))) (E n 2)
  | 0 => ⟨fun h => abort (h.2 (commutative 0 refl)), fun h => clash h.2⟩
  | 1 => ⟨fun h => abort (h.2 (commutative 1 refl)), fun h => clash (congrArg pred_nat h.2)⟩
  | 2 => ⟨fun _ => refl, fun _ => ⟨hamilton, fun h =>
      Bool.noConfusion (congrArg (fun x : CD 2 => @Option.isNone PUnit x.2.2) (h (.τ,.π,.τ) (.π,.τ,.τ)).2)⟩⟩
  | .succ (.succ (.succ k)) => ⟨fun h =>
      let ⟨a,b,c,no⟩ := higher k
      abort (no (h.1 a b c)), fun h => clash (congrArg pred_nat (congrArg pred_nat h.2))⟩

-- Embed signed level-two units as concrete Hamilton quaternions.
def CD.value (x : CD 2) : HQ :=
  let s := x.2.2.choose Rat.one Rat.one.neg
  let p := x.1.choose s Rat.zero
  let q := x.1.choose Rat.zero s
  .mk (x.2.1.choose p .zero) (x.2.1.choose .zero p) (x.2.1.choose q .zero) (x.2.1.choose .zero q)
def CD.bridge (x y : CD 2) : HQ.Eqv (value (mul 2 x y)) ((value x).mul (value y)) :=
  let cross (s : θ) (a b : CD 2) :=
    let p := value (mul 2 a b)
    let q := (value a).mul (value b)
    let f (i : Axis) := s.choose ((p i).cross (q i)) ((q i).cross (p i))
    Quaternion.mk (f .w) (f .x) (f .y) (f .z)
  let row s a := table 2 (cross s a)
  let e := (atRow 2 (cross .τ x) (cross .π x) (atRow 2 (row .τ) (row .π) refl x) y).2
  axes (congrArg Quaternion.w e) (congrArg Quaternion.x e) (congrArg Quaternion.y e) (congrArg Quaternion.z e)

/-! ## Hurwitz products and factorization of their norms -/
-- Integral coordinates in the basis 1, i, j, ϕ with ϕ = (−1+i+j+k)/2.
def Hurwitz := Quaternion (Prod Nat Nat)
def Hurwitz.grid (x : Hurwitz) : HQ := fun i => ⟨x i,0⟩
def Q.hurwitz (a : Q) : Q :=
  let t := a.z.prod phase.z
  .mk (a.w.sub t) (a.x.sum t) (a.y.sum t) t
def Hurwitz.value (x : Hurwitz) := qa.hurwitz.value x.grid.envA

-- Multiply in the integral basis, then compare with the Hamilton product.
def Q.gridProduct (a b : Q) : Q :=
  let d := (a.x.prod b.y).sub (a.y.prod b.x)
  let e := ((a.x.prod b.z).sum (a.z.prod b.y)).sum d
  let f := (a.y.prod b.z).sum (a.z.prod b.x)
  let v := a.z.prod b.z
  let u := (a.w.prod b.w).sub ((a.x.prod b.x).sum (a.y.prod b.y))
  let p i := ((a.w.prod (b i)).sum ((a i).prod b.w))
  .mk (((u.sum d).sub f).sub v)
    (((p .x).sub e).sum (a.y.prod b.z))
    (((p .y).sub e).sum (a.z.prod b.x))
    ((((p .z).sum d).sum e).sub (v.sum f))

def Hurwitz.times (x y : Hurwitz) : Hurwitz :=
  fun i => ((qa.gridProduct qb).value (x.grid.envAB y.grid) i).1
def Hurwitz.closed (x y : Hurwitz) : HQ.Eqv (x.times y).value (x.value.mul y.value) :=
  let h := pairLaw (qa.gridProduct qb).hurwitz (qa.hurwitz.mul qb.hurwitz) rfl x.grid y.grid
  axes (h .w) (h .x) (h .y) (h .z)

def Rat.whole (n : Nat) : Rat := ⟨⟨n,0⟩,0⟩
def HQ.HasNorm (a : HQ) n := Equal a.norm_sq.w (Rat.whole n)
def Rat.whole_of_int {x : Rat} (h : Eq x.2 0) (nz : NonNeg x) : Eqv x (whole nz.1) :=
  chain (add_zero_r _) (chain (mul_one_r _)
    (chain (rev nz.2) (binary add (rev (chain (ap (fun i : Nat => mul nz.1 i.succ) (liftEq h)) (mul_one_r _)))
      (rev (mul_one_r _)))))

def Hurwitz.integral (x : Hurwitz) : Sigma Nat (HQ.HasNorm x.value) :=
  let m := qa.z.prod ((qa.x.sum qa.y).sub qa.w)
  let n := qa.normSq.w.sum m
  let h := Term.check x.grid.envA n qa.hurwitz.normSq.w rfl
  let s := Rat.square_nonneg
  let a := x.value
  let nz := Rat.nonneg_of_eqv h (Rat.sum_nonneg (Rat.sum_nonneg (s a.w) (s a.x))
    (Rat.sum_nonneg (s a.y) (s a.z)))
  ⟨nz.1, via (Rat.symm h) (Rat.whole_of_int (x := n.2.1 x.grid.envA) rfl nz)⟩

def HQ.norm_mul {a b : HQ} (h : a.HasNorm n) (g : b.HasNorm k) :
    (a.mul b).HasNorm (N.mul n k) :=
  let e := Term.check (a.envAB b) (qa.mul qb).normSq.w (qa.normSq.w.prod qb.normSq.w) rfl
  via e (via (mulEq h g) (binary add (binary N.mul (add_zero_r _) refl)
    (rev (binary N.mul (chain (add_zero_r _) (mul_zero_r n)) refl))))

def HQ.norm_unique {a b : HQ} (e : Eqv a b) (h : a.HasNorm n) (g : b.HasNorm k) : E n k :=
  let p i := mulEq (liftEq (e i)) (liftEq (e i))
  let w := via (Rat.symm h) (via (addEq (addEq (p .w) (p .x)) (addEq (p .y) (p .z))) g)
  let f (x : Nat) := chain (add_zero_r (N.mul x 1)) (mul_one_r x)
  chain (rev (f n)) (chain w (f k))

def Hurwitz.norm (x : Hurwitz) := x.integral.1
def Hurwitz.norm_product (x y : Hurwitz) : E (x.times y).norm (mul x.norm y.norm) :=
  HQ.norm_unique (closed x y) (x.times y).integral.2 (HQ.norm_mul x.integral.2 y.integral.2)
def Hurwitz.irreducible (x y : Hurwitz) (h : Prime (x.times y).norm) :
    Sum (E x.norm 1) (E y.norm 1) :=
  let d := rev (norm_product x y)
  (h.2 y.norm ⟨x.norm,d⟩).fold N1.Sum.inr fun e =>
    let r := (chain e (shape _ h.1)).2
    .inl (mul_cancel_r_pos h.1.1.succ _ _ (r ▸ chain d (chain (rev e) (rev (mul_one_l _)))))

-- Equal ordered products force equal multiplicities of prime norms.
def Hurwitz.Word := List (Sigma Hurwitz fun x => Prime x.norm)
def Hurwitz.evaluate (u : Hurwitz) : Word → Hurwitz := List.fold u fun x _ a => a.times x.1
def Hurwitz.norms : Word → Factors := List.fold .nil fun x _ v => .cons ⟨x.1.norm,x.2⟩ v
def Hurwitz.wordNorm {u : Hurwitz} (one : E u.norm 1) :
    ∀ w, E (evaluate u w).norm (product (norms w)) :=
  List.rec one fun x w ih => chain (norm_product (evaluate u w) x.1) (ap (mul · x.1.norm) ih)
def Hurwitz.orderedUniqueness {u v : Hurwitz} (a : E u.norm 1) (b : E v.norm 1) (w z : Word)
    (h : HQ.Eqv (evaluate u w).value (evaluate v z).value) : SameMultiset (norms w) (norms z) :=
  fta_uniqueness _ _ (chain (rev (wordNorm a w)) (chain
    (HQ.norm_unique h (evaluate u w).integral.2 (evaluate v z).integral.2) (wordNorm b z)))

def Hurwitz.turn : Hurwitz := .mk (0,0) (0,0) (0,0) (1,0)
def Hurwitz.turn_phase : HQ.Eqv turn.value Q.phase.const := axes rfl rfl rfl rfl
def Hurwitz.turn_unit : E turn.norm 1 :=
  HQ.norm_unique turn_phase turn.integral.2 refl

def Hurwitz.primeTwo : Prime 2 :=
  let ⟨p,h,d⟩ := exists_prime_divisor 0
  let eq := (shape p h.1).2
  let e : E p 2 := (split_le _ _ (divBound p 1 d)).fold id fun lt =>
    abort (clash (lower (lower (show LT (Nat.succ (Nat.succ h.1.1)) 2 from eq ▸ lt))).2.2)
  e.2 ▸ h

-- (1+i)(1+j) = 1+i+j+k, while reversing the factors changes the k sign.
def Hurwitz.order_matters :=
  let u : Hurwitz := .mk (1,0) (1,0) (0,0) (0,0)
  let v : Hurwitz := .mk (1,0) (0,0) (1,0) (0,0)
  let w : HQ := .mk .one .one .one .one
  let pu : Prime u.norm := primeTwo
  let pv : Prime v.norm := primeTwo
  let yes : HQ.Eqv (u.times v).value w := axes rfl rfl rfl rfl
  let no (h : HQ.Eqv (v.times u).value w) : Void := clash (h .z)
  (pu, pv, (N1.PropLift.mk yes : (_ : Type)), no)
def Hurwitz.factorNorm (x : Hurwitz) (h : nonzero x.norm) := factor_nonzero x.norm h
def hurwitz_laws := (atZero Hurwitz.closed, Hurwitz.integral, Hurwitz.norm_product,
  Hurwitz.irreducible, Hurwitz.factorNorm, @Hurwitz.orderedUniqueness, Hurwitz.turn_unit,
  atZero Hurwitz.turn_phase, Hurwitz.order_matters)

/-! ## The Hurwitz product from a unit shift and two turns -/
def HQ.plus (a b : HQ) : HQ := fun i => (a i).sum (b i)
def HQ.opp (a : HQ) : HQ := fun i => (a i).neg
def HQ.rx (p : HQ) : HQ := .mk p.x.neg p.w p.z p.y.neg
def HQ.ry (p : HQ) : HQ := .mk p.y.neg p.z.neg p.w p.x
def HQ.self (a : HQ) : Eqv a a := fun _ => rfl
def HQ.plus_congr (h : Eqv a b) (k : Eqv c d) : Eqv (plus a c) (plus b d) :=
  fun i => (addEq (liftEq (h i)) (liftEq (k i))).2

-- A graph can be partial, provided it respects equality of points and is single-valued.
def HQ.Graph (R : HQ → HQ → Prop) :=
  And (∀ {x y z w}, R x y → Eqv x z → Eqv y w → R z w)
    (∀ {x y w}, R x y → R x w → Eqv y w)
def HQ.Local (R : HQ → HQ → Prop) (a : HQ) := ∀ x y, R x y →
  And (R (x.plus Q.unit.const) (y.plus a)) (And (R x.rx y.rx) (R x.ry y.ry))
def HQ.Shift (R : HQ → HQ → Prop) (a p : HQ) :=
  ∀ x y, R x y → R (x.plus p) (y.plus (a.mul p))

def Q.rx (p : Q) : Q := .mk p.x.neg p.w p.z p.y.neg
def Q.ry (p : Q) : Q := .mk p.y.neg p.z.neg p.w p.x

def HQ.plus_assoc (a b c : HQ) : Eqv ((a.plus b).plus c) (a.plus (b.plus c)) :=
  fun i => (Rat.sum_assoc (a i) (b i) (c i)).2
def HQ.left_add (a p q : HQ) : Eqv (a.mul (p.plus q)) ((a.mul p).plus (a.mul q)) :=
  let d := triple (qa.mul (qb.add qc)) ((qa.mul qb).add (qa.mul qc)) rfl a p q
  axes (d .w) (d .x) (d .y) (d .z)
def HQ.left_rx (a p : HQ) : Eqv (a.mul p).rx (a.mul p.rx) :=
  let d := pairLaw (qa.mul qb).rx (qa.mul qb.rx) rfl a p
  axes (d .w) (d .x) (d .y) (d .z)
def HQ.left_ry (a p : HQ) : Eqv (a.mul p).ry (a.mul p.ry) :=
  let d := pairLaw (qa.mul qb).ry (qa.mul qb.ry) rfl a p
  axes (d .w) (d .x) (d .y) (d .z)
def HQ.left_one (a : HQ) : Eqv (a.mul Q.unit.const) a :=
  let d := unary (qa.mul .unit) qa rfl a
  axes (d .w) (d .x) (d .y) (d .z)

def HQ.shift_laws {R : HQ → HQ → Prop} {a : HQ} (g : Graph R) (l : Local R a) :=
  let S := Shift R a
  have cast {p q} (e : Eqv p q) (h : S p) : S q := fun x y r =>
    g.left (h x y r) (plus_congr x.self e) (plus_congr y.self (mul_congr a.self e))
  have plusS {p q} (h : S p) (i : S q) : S (plus p q) := fun x y r =>
    g.left (i _ _ (h _ _ r)) (plus_assoc x p q)
      (trans (plus_assoc y _ _) (plus_congr y.self (symm (left_add a p q))))
  have turn (T : HQ → HQ) (step : ∀ x y, R x y → R (T x) (T y))
      (loop : ∀ x, Eqv (T (T (T (T x)))) x)
      (lin : ∀ x p : HQ, Eqv (T (x.plus p)) ((T x).plus (T p)))
      (comm : ∀ p : HQ, Eqv (T (a.mul p)) (a.mul (T p))) {p} (h : S p) : S (T p) :=
    fun x y r =>
      let t := step _ _ (h _ _ (step _ _ (step _ _ (step _ _ r))))
      g.left t (trans (lin _ _) (plus_congr (loop x) ((T p).self)))
        (trans (lin _ _) (plus_congr (loop y) (comm p)))
  have sx {p} : S p → S p.rx := turn rx (fun x y r => (l x y r).right.left)
    (fun _ => axes rfl rfl rfl rfl) (fun _ _ => axes rfl rfl rfl rfl)
    (left_rx a)
  have sy {p} : S p → S p.ry := turn ry (fun x y r => (l x y r).right.right)
    (fun _ => axes rfl rfl rfl rfl) (fun _ _ => axes rfl rfl rfl rfl)
    (left_ry a)
  have one : S Q.unit.const := fun x y r => g.left (l x y r).left (self _)
    (plus_congr y.self (symm (left_one a)))
  And.intro (@cast) (And.intro (@plusS) (And.intro (@sx) (And.intro (@sy) one)))

def HQ.sc (x : Rat) : HQ := .mk x .zero .zero .zero
def HQ.doubled (p : HQ) := p.plus p
def HQ.shift_grid {R : HQ → HQ → Prop} {a : HQ} (g : Graph R) (l : Local R a) (q : Hurwitz) :
    Shift R a q.value.doubled :=
  let ⟨move,combine,sx,sy,one⟩ := shift_laws g l
  let S := Shift R a
  have neg {p} (h : S p) : S p.opp := move (show Eqv p.rx.rx p.opp from axes rfl rfl rfl rfl) (sx (sx h))
  have scalar {x y z} (e : Eq (Rat.sum x y) z) : Eqv ((sc x).plus (sc y)) (sc z) :=
    e ▸ (show Eqv ((sc x).plus (sc y)) (sc (x.sum y)) from axes rfl rfl rfl rfl)
  have pos : ∀ n, S (sc ⟨⟨n,0⟩,0⟩) :=
    ind (move (p := Q.unit.const.plus Q.unit.const.opp) (axes rfl rfl rfl rfl)
      (combine one (neg one))) fun n h =>
      move (scalar (x := Rat.one) (y := ⟨⟨n,0⟩,0⟩)
        (congrArg (fun p => (⟨⟨p,0⟩,0⟩ : Rat)) (up (mul_one_r n)).2)) (combine (move (p := Q.unit.const) (axes rfl rfl rfl rfl) one) h)
  have axis (p n : Nat) : S (sc ⟨⟨p,n⟩,0⟩) :=
    let e := (add_zero_r (N.mul p 1)).2.trans (mul_one_r p).2
    let b := (mul_one_r n).2
    move (scalar (x := ⟨⟨p,0⟩,0⟩) (y := ⟨⟨0,n⟩,0⟩)
      (congrArg2 (fun u v => (⟨⟨u,v⟩,0⟩ : Rat)) e b))
      (combine (pos p) (move (p := (sc ⟨⟨n,0⟩,0⟩).opp) (axes rfl rfl rfl rfl) (neg (pos n))))
  let c := q.grid
  have A (i : Axis) : S (sc (c i)) := axis (q i).1 (q i).2
  let D := A .z
  let twice {p} (r : S p) := combine r r
  let h := combine (combine (combine (twice (A .w)) (neg D)) (sx (combine (twice (A .x)) D)))
    (combine (sy (combine (twice (A .y)) D)) (sy (sx D)))
  let t := Q.sc qa.z
  let b (i : Axis) := Q.sc ((qa i).sum (qa i))
  let m := ((b .w).sub t).add ((b .x).add t).rx
  let n := (((b .y).add t).ry).add t.rx.ry
  let e := unary (m.add n) (qa.hurwitz.add qa.hurwitz) rfl c
  let carry {p} (s : S p) (e : Eqv p q.value.doubled) := move e s
  carry h (axes (e .w) (e .x) (e .y) (e .z))

-- Rotate twice and then shift by 2p, an integral vector even on the half-grid.
def HQ.action_forced {R : HQ → HQ → Prop} {a : HQ} (g : Graph R) (l : Local R a)
    (q : Hurwitz) (y : HQ) (r : R q.value y) : Eqv y (a.mul q.value) :=
  let p := q.value
  let z := a.mul p
  let t := (l _ _ (l _ _ r).right.left).right.left
  have opposite : R p.opp y.opp := g.left t (axes rfl rfl rfl rfl) (axes rfl rfl rfl rfl)
  let s := shift_grid g l q _ _ opposite
  have reduce (x t : Rat) : Equal (x.neg.sum (x.sum t)) t := via (Rat.symm (Rat.sum_assoc x.neg x t))
    (via (addEq (Rat.sum_neg x.neg) (Rat.same t)) (Rat.zero_sum t))
  let h : Eqv y (y.opp.plus z.doubled) := g.right r (g.left s
    (fun i => (reduce (p i) (p i)).2) (plus_congr y.opp.self (left_add a p p)))
  fun i =>
    let t := Term.var 0
    let half := (Q.num 1 2).w
    have halve (x : Rat) : Equal ((half.2.1 (fun _ => x)).prod (x.sum x)) x := Term.check (fun _ => x) (half.prod (t.sum t)) t rfl
    (via (Rat.symm (halve (y i))) (via (mulEq (Rat.same _)
      (via (addEq (Rat.same (y i)) (liftEq (h i))) (reduce (y i).neg (z.doubled i))))
      (halve (z i)))).2

def HQ.action_exists (a : HQ) : And (Graph (fun x => Eqv (a.mul x))) (Local (fun x => Eqv (a.mul x)) a) :=
  ⟨⟨fun h e k => trans (symm (mul_congr a.self e)) (trans h k), fun h i => trans (symm h) i⟩,
    fun x y h => ⟨trans (left_add a x _) (plus_congr h (left_one a)),
      trans (symm (left_rx a x)) (axes (Rat.neg_congr (liftEq (h .x))).2 (h .w) (h .z)
        (Rat.neg_congr (liftEq (h .y))).2),
      trans (symm (left_ry a x)) (axes (Rat.neg_congr (liftEq (h .y))).2
        (Rat.neg_congr (liftEq (h .z))).2 (h .w) (h .x))⟩⟩

/-! ## What forces the squared norm?
A detector reads rational values on rational quaternions. It multiplies on
products and adds on perpendicular sums, for any representation of the result.
A single nonzero reading then determines every reading. -/
def Detector (F : HQ → Rat) :=
  Prod (∀ x y z : HQ, HQ.Eqv (x.mul y) z → Equal (F z) ((F x).prod (F y)))
    (∀ x y z : HQ, Equal (x.lit.dot y.lit).const.w .zero →
      HQ.Eqv (x.lit.add y.lit).const z → Equal (F z) ((F x).sum (F y)))

def Detector.sc (x : Rat) : HQ := .mk x .zero .zero .zero
def Detector.num (n : Nat) : Rat := ⟨⟨n,0⟩,0⟩
def Detector.serial {F} (h : Detector F) (v : Val) (a b c : Q) (e : (a.mul b).test c) :
    Equal (F (c.value v)) ((F (a.value v)).prod (F (b.value v))) :=
  let p := Q.check v _ _ e
  h.1 _ _ _ (axes (p .w) (p .x) (p .y) (p .z))
def Detector.split {F} (h : Detector F) (v : Val) (a b c : Q)
    (o : (a.dot b).test .zero) (e : (a.add b).test c) :
    Equal (F (c.value v)) ((F (a.value v)).sum (F (b.value v))) :=
  h.2 _ _ _ (liftEq (Q.check v _ _ o .w)) (Q.check v _ _ e)
def Detector.i := Q.basisI.const
def Detector.j := Q.basisI.rotate.const
def Detector.k := Q.basisI.rotate.rotate.const
def Detector.unit := Q.unit.const

-- A scalar reading cannot see a cyclic swap of two factors. Apply this
-- to the phase rotation to identify i, j, k, then use jk = i and ii = −1.
def Detector.basis {F} (h : Detector F) :
    Prod (Equal (F i) (F unit)) (Prod (Equal (F j) (F unit)) (Equal (F k) (F unit))) :=
  let f := h.serial (fun _ => .zero)
  let cyc (x y : Q) (a : (Q.phase.mul (x.mul Q.phase.conj)).test y) (b : ((x.mul Q.phase.conj).mul Q.phase).test x) :=
    via (f _ _ _ a) (via (Rat.prod_comm _ _) (Rat.symm (f _ _ _ b)))
  let l := cyc Q.basisI Q.basisI.rotate.rotate rfl rfl
  let r := cyc Q.basisI.rotate Q.basisI rfl rfl
  let neg := f .basisI .basisI Q.unit.neg rfl
  let e := via (f Q.basisI.rotate Q.basisI.rotate.rotate .basisI rfl)
    (via (mulEq (Rat.symm r) l) (Rat.symm neg))
  let u := via e (via neg (via (mulEq e e) (Rat.symm (f Q.unit.neg Q.unit.neg .unit rfl))))
  ⟨u, via (Rat.symm r) u, via l u⟩

def Detector.change {F} (h : Detector F) {x y : HQ} (e : x.Eqv y) : Equal (F x) (F y) :=
  let p := unary (.mul qa .unit) qa rfl x
  have a : (x.mul unit).Eqv x := axes (p .w) (p .x) (p .y) (p .z)
  via (h.1 x unit x a) (Rat.symm (h.1 x unit y (HQ.trans a e)))

def Detector.align {F} (h : Detector F) {x y : HQ} {z : Rat} (e : Equal (F y) z)
    (a : Equal x.w y.w) (b : Equal x.x y.x) (c : Equal x.y y.y) (d : Equal x.z y.z) : Equal (F x) z :=
  via (h.change (axes a.2 b.2 c.2 d.2)) e

def Detector.coords {F} (h : Detector F) (u : Equal (F unit) .one) (p : HQ) :
    Equal (F p) (((F (sc p.w)).sum (F (sc p.x))).sum ((F (sc p.y)).sum (F (sc p.z)))) :=
  let a := qa.re
  let b : Q := .mk Q.zero.w qa.x Q.zero.y Q.zero.z
  let y : Q := .mk Q.zero.w Q.zero.x qa.y Q.zero.z
  let z : Q := .mk Q.zero.w Q.zero.x Q.zero.y qa.z
  let v := p.envA
  let ax (t : Term) (q r : Q) (e : Equal (F (q.value v)) (F unit)) (m : ((Q.sc t).mul q).test r) :=
    let r := via (h.serial v _ _ _ m) (via (mulEq (Rat.same _) (via e u)) (Rat.prod_one _))
    via r (h.change (y := sc (t.2.1 v)) (axes rfl rfl rfl rfl))
  let orig : p.Eqv (qa.value v) := axes rfl rfl rfl rfl
  via (h.change orig) (via (h.split v (.add a b) (.add y z) qa rfl rfl)
    (addEq (via (h.split v a b (.add a b) rfl rfl) (addEq (h.align (Rat.same _) refl refl refl refl) (ax qa.x .basisI b (h.align h.basis.1 refl refl refl refl) rfl)))
      (via (h.split v y z (.add y z) rfl rfl) (addEq (ax qa.y Q.basisI.rotate y (h.align h.basis.2.1 refl refl refl refl) rfl)
        (ax qa.z Q.basisI.rotate.rotate z (h.align h.basis.2.2 refl refl refl refl) rfl)))))

-- (x + 1 + i)(1 + i) = x + (x + 2)i. The two readings determine
-- the next scalar from the preceding two, exactly as for squares.
def Detector.recursion {F} (h : Detector F) (u : Equal (F unit) .one) (x : Rat) :
    Equal ((F (sc x)).sum (F (sc ((x.sum .one).sum .one))))
      (((F (sc (x.sum .one))).sum .one).prod (Rat.one.sum .one)) :=
  let a := Q.sc (qa.w.sum Q.unit.w)
  let b := a.add .basisI
  let c := Q.unit.add .basisI
  let d : Q := .mk Q.zero.w (a.w.sum Q.unit.w) Q.zero.y Q.zero.z
  let f := (sc x).envA
  let i1 := h.align (x := Q.basisI.value f) (via h.basis.1 u) refl refl refl refl
  let u1 := h.align (x := Q.unit.value f) u refl refl refl refl
  let e := via (h.serial f b c (.add qa.re d) rfl)
    (mulEq (via (h.split f a .basisI b rfl rfl) (addEq (Rat.same _) i1))
      (via (h.split f .unit .basisI c rfl rfl) (addEq u1 i1)))
  let r := via (h.serial f (.sc d.x) .basisI d rfl) (via (mulEq (Rat.same _) i1) (Rat.prod_one _))
  let a1 := h.align (x := a.value f) (Rat.same (F (sc (x.sum .one)))) refl refl refl refl
  let a2 := h.align (x := (Q.sc d.x).value f) (Rat.same (F (sc ((x.sum .one).sum .one)))) refl refl refl refl
  let a0 := h.align (x := qa.re.value f) (Rat.same (F (sc x))) refl refl refl refl
  via (Rat.symm (addEq a0 (via r a2))) (via (Rat.symm (h.split f qa.re d (.add qa.re d) rfl rfl))
    (via e (mulEq (addEq a1 (Rat.same _)) (Rat.same _))))

def Rat.unsum {x y z : Rat} (h : Equal (x.sum y) (x.sum z)) : Equal y z :=
  let undo (a : Rat) := via (Rat.symm (Rat.sum_assoc x.neg x a))
    (via (addEq (via (Rat.sum_comm _ _) (Rat.sum_neg x)) (Rat.same _)) (Rat.zero_sum _))
  via (Rat.symm (undo y)) (via (addEq (Rat.same _) h) (undo z))

def Detector.step (x : Rat) :
    let y := x.sum .one
    let z := y.sum .one
    Equal ((x.prod x).sum (z.prod z)) (((y.prod y).sum .one).prod (Rat.one.sum .one)) :=
  let a := qa.w
  let b := a.sum Q.unit.w
  let c := b.sum Q.unit.w
  Term.check (sc x).envA ((a.prod a).sum (c.prod c))
    (((b.prod b).sum Q.unit.w).prod (Q.unit.w.sum Q.unit.w)) rfl

def Detector.onScalars {F} (h : Detector F) {x y : Rat} (e : Equal x y) :
    Equal (F (sc x)) (F (sc y)) := h.change (axes e.2 rfl rfl rfl)

def Detector.next (n : Nat) : Equal ((num n).sum .one) (num n.succ) :=
  let e := chain (add_succ_r (mul n 1) 0) (up (chain (add_zero_r _) (mul_one_r n)))
  binary add (binary mul e refl) refl

def Detector.whole {F} (h : Detector F) (u : Equal (F unit) .one) (n : Nat) :
    Equal (F (sc (num n))) ((num n).prod (num n)) :=
  let P (x : Rat) := Equal (F (sc x)) (x.prod x)
  let move {x y} (e : Equal x y) (p : P x) : P y :=
    via (Rat.symm (h.onScalars e)) (via p (mulEq e e))
  let zero := h.split (fun _ => .zero) .zero .zero .zero rfl rfl
  let z : P .zero := h.align (Rat.unsum (via (Rat.symm zero) (Rat.symm (Rat.sum_zero _)))) refl refl refl refl
  let one : P .one := h.align u refl refl refl refl
  let grow (x : Rat) (p : P x) (q : P (x.sum .one)) : P ((x.sum .one).sum .one) :=
    Rat.unsum (via (h.recursion u x)
      (via (mulEq (addEq q (Rat.same _)) (Rat.same _)) (via (Rat.symm (step x)) (addEq (Rat.symm p) (Rat.same _)))))
  (N1.nat_ind (fun k => Prod (P (num k)) (P (num k.succ))) n ⟨z,one⟩ (fun k ih =>
    ⟨ih.2, move (via (addEq (next k) (Rat.same _)) (next k.succ))
      (grow _ ih.1 (move (Rat.symm (next k)) ih.2))⟩)).1

def Detector.times {F} (h : Detector F) (x y : Rat) :
    Equal (F (sc (x.prod y))) ((F (sc x)).prod (F (sc y))) :=
  let e := pairLaw (.mul qa.re qb.re) (.sc (qa.w.prod qb.w)) rfl (sc x) (sc y)
  h.1 _ _ _ (axes (e .w) (e .x) (e .y) (e .z))

def Detector.frac (n d : Nat) : Rat := ⟨⟨n,0⟩,d⟩
def Detector.clear (n d : Nat) : Equal ((frac n d).prod (num d.succ)) (num n) :=
  let b := mul_one_r d.succ
  let c := chain (add_zero_r (mul n d.succ)) (rev (binary mul (refl (a := n)) b))
  binary add (chain (mul_one_r _) c) (rev (chain (mul_one_r _) (chain (add_zero_r _) (mul_zero_r n))))

def Detector.cancel {x y z t : Rat} (e : Equal (z.prod t) .one)
    (h : Equal (x.prod z) (y.prod z)) : Equal x y :=
  let undo (a : Rat) := via (Rat.prod_assoc a z t) (via (mulEq (Rat.same _) e) (Rat.prod_one _))
  via (Rat.symm (undo x)) (via (Rat.prod_right t h) (undo y))

-- Clear the positive denominator, then cancel its square.
def Detector.positive {F} (h : Detector F) (u : Equal (F unit) .one) (n d : Nat) :
    Equal (F (sc (frac n d))) ((frac n d).prod (frac n d)) :=
  let x := frac n d
  let y := num d.succ
  let t := frac 1 d
  let inv := via (Rat.prod_comm y t) (clear 1 d)
  let q := clear n d
  cancel (via (Rat.pair_prod y y t t) (mulEq inv inv))
    (via (mulEq (Rat.same _) (Rat.symm (h.whole u d.succ))) (via (Rat.symm (h.times x y))
      (via (h.onScalars q) (via (h.whole u n) (Rat.symm (via (Rat.pair_prod x x y y) (mulEq q q)))))))

def Detector.reduce (x : Rat) (e : LE x.n x.p) : Equal x (frac e.1 x.2) :=
  chain (add_zero_r _) (chain (binary mul (rev e.2) refl) (mul_dist_l _ _ _))
def Detector.signed (x : Rat) : Sum (Sigma Nat fun n => Equal x (frac n x.2))
    (Sigma Nat fun n => Equal x ((frac n x.2).prod Rat.one.neg)) :=
  let neg (n : Nat) := Term.check (sc (frac n x.2)).envA (qa.w.prod Q.unit.neg.w) qa.w.neg rfl
  (natCompare x.p x.n).fold (fun l => .inr ⟨l.1.succ, via (Rat.neg_congr (reduce x.neg ⟨l.1.succ,l.2⟩))
    (Rat.symm (neg l.1.succ))⟩)
    (fun e => .inl ⟨0,reduce x ⟨0,rev e⟩⟩) (fun g => .inl ⟨g.1.succ,reduce x ⟨g.1.succ,g.2⟩⟩)

def Detector.scalar {F} (h : Detector F) (u : Equal (F unit) .one) (x : Rat) :
    Equal (F (sc x)) (x.prod x) :=
  let ok {a : Rat} (e : Equal x a) (p : Equal (F (sc a)) (a.prod a)) :=
    via (h.onScalars e) (via p (Rat.symm (mulEq e e)))
  let o := via h.basis.1 u
  let neg := via (h.1 i i (sc Rat.one.neg) (axes rfl rfl rfl rfl)) (mulEq o o)
  (signed x).fold (fun p => ok p.2 (h.positive u p.1 x.2)) fun p =>
    let a := frac p.1 x.2
    ok p.2 (via (h.times a Rat.one.neg) (via (mulEq (h.positive u p.1 x.2) neg)
      (Rat.symm (Rat.pair_prod a Rat.one.neg a Rat.one.neg))))

def Detector.forced {F} (h : Detector F) (u : Equal (F unit) .one) (x : HQ) :
    Equal (F x) x.norm_sq.w :=
  let s := h.scalar u
  via (h.coords u x) (addEq (addEq (s x.w) (s x.x)) (addEq (s x.y) (s x.z)))

def Detector.inverse (x : Rat) (nz : Refutation (Equal x .zero)) :
    Sigma Rat fun t => Equal (x.prod t) .one :=
  let go (n d : Nat) : Equal ((frac n.succ d).prod (frac d.succ n)) .one :=
    let z := chain (add_zero_r (mul n.succ 0)) (mul_zero_r n.succ)
    let left := chain (mul_one_r (add (mul n.succ d.succ) 0)) (add_zero_r _)
    let right := add_zero_r (mul d.succ n.succ)
    chain (chain (add_zero_r _) left)
      (rev (chain (binary add (mul_one_l _) (chain (mul_one_r _) z))
        (chain right (mul_comm _ _))))
  (signed x).fold (fun p => match p with
    | ⟨.zero,e⟩ => abort (nz (via e refl))
    | ⟨.succ n,e⟩ => ⟨frac x.d n,via (Rat.prod_right _ e) (go n x.2)⟩)
    (fun p => match p with
    | ⟨.zero,e⟩ => abort (nz (via e refl))
    | ⟨.succ n,e⟩ => ⟨(frac x.d n).prod Rat.one.neg, via (Rat.prod_right _ e)
      (via (Rat.pair_prod _ _ _ _) (mulEq (go n x.2) refl))⟩)

def Detector.nonzero {F} (h : Detector F) (p : HQ) (nz : Refutation (Equal (F p) .zero)) :
    Equal (F unit) .one :=
  let ⟨_t,e⟩ := inverse (F p) nz
  let a := unary (.mul .unit qa) qa rfl p
  cancel e (via (Rat.symm (h.1 unit p p (axes (a .w) (a .x) (a .y) (a .z)))) (Rat.symm (Rat.one_prod _)))

def Detector.norm (x : HQ) := x.norm_sq.w
def Detector.congr {x y : HQ} (e : x.Eqv y) : Equal (norm x) (norm y) :=
  let sq (i : Axis) := mulEq (liftEq (e i)) (liftEq (e i))
  addEq (addEq (sq .w) (sq .x)) (addEq (sq .y) (sq .z))
def Detector.canonical : Detector norm :=
  ⟨fun x y _ e => via (Rat.symm (congr e))
    (liftEq (pairLaw (.normSq (.mul qa qb)) (.sc (qa.normSq.w.prod qb.normSq.w)) rfl x y .w)),
    fun x y _ o e =>
      let t := qa.normSq.add qb.normSq
      let u := qa.dot qb
      let r := pairLaw (.normSq (.add qa qb)) (t.add (u.add u)) rfl x y
      via (Rat.symm (congr e)) (via (liftEq (r .w))
        (via (addEq (Rat.same _) (addEq o o)) (Rat.sum_zero _)))⟩

-- This characterization includes existence and does not assume a unit reading.
def Detector.exact (F : HQ → Rat) :
    Equivalent (Prod (Detector F) (Sigma HQ fun p => Refutation (Equal (F p) .zero)))
      (∀ x, Equal (F x) (norm x)) :=
  ⟨fun ⟨h,p,nz⟩ => h.forced (h.nonzero p nz), fun a =>
    ⟨⟨fun x y z e => via (a z) (via (canonical.1 x y z e) (Rat.symm (mulEq (a x) (a y)))),
      fun x y z o e => via (a z) (via (canonical.2 x y z o e) (Rat.symm (addEq (a x) (a y))))⟩,
     unit, fun zero => clash (via (Rat.symm (a unit)) zero).2⟩⟩

/-! ## Positive definiteness and division -/
-- A sum of nonnegative terms can vanish only term by term.
def Rat.balanced {x : Rat} (h : Eqv x zero) : E x.p x.n :=
  chain (rev (mul_one_r _)) (chain (rev (add_zero_r _)) (chain h (mul_one_r _)))

def Rat.zeroTest (x : Rat) : Dec (Eqv x zero) :=
  (nat_dec x.p x.n).fold (fun e => .inl (of_zero _ e)) (fun n => .inr fun e => n (balanced e))

def Rat.vanish {x y : Rat} (a : NonNeg x) (b : NonNeg y) (e : Eqv (x.sum y) zero) :
    Prod (Eqv x zero) (Eqv y zero) :=
  let neg : NonNeg y.neg := nonneg_of_eqv (symm (cancel x y.neg e)) a
  let z : Eqv y zero := of_zero y ((split_le y.p y.n neg).fold id fun l =>
    abort (lt_ne (lt_then_le l b) refl))
  ⟨trans (cancel x y.neg e) (neg_congr z),z⟩

def Rat.noZeroDivisors {x y : Rat} (e : Eqv (x.prod y) zero) :
    Sum (Eqv x zero) (Eqv y zero) :=
  (zeroTest y).fold .inr fun ne =>
    .inl (Detector.cancel (Detector.inverse y ne).2 (trans e (symm (zero_prod y))))

def HQ.definite (x : HQ) :
    Equivalent (Equal (Detector.norm x) .zero) (∀ i, Equal (x i) .zero) :=
  let z (a b : Rat) := Rat.sum_nonneg (Rat.square_nonneg a) (Rat.square_nonneg b)
  let each {a b : Rat} (h : Equal ((a.prod a).sum (b.prod b)) .zero) :=
    let ⟨l,r⟩ := Rat.vanish (Rat.square_nonneg a) (Rat.square_nonneg b) h
    Prod.mk ((Rat.noZeroDivisors l).fold id id) ((Rat.noZeroDivisors r).fold id id)
  ⟨fun h =>
    let ⟨a,b⟩ := Rat.vanish (z x.w x.x) (z x.y x.z) h
    let ⟨w,i⟩ := each a
    let ⟨j,k⟩ := each b
    axes w i j k,
   fun h => Detector.congr (y := Q.zero.const) (fun i => (h i).2)⟩

def HQ.noZeroDivisors {a b : HQ} (h : Eqv (a.mul b) Q.zero.const) :
    Sum (∀ i, Equal (a i) .zero) (∀ i, Equal (b i) .zero) :=
  (Rat.noZeroDivisors (Rat.symm (Detector.canonical.1 a b _ h))).fold
    (fun z => .inl ((definite a).1 z)) (fun z => .inr ((definite b).1 z))

-- Scaling the conjugate by the reciprocal squared norm gives a two-sided inverse.
def HQ.division (x : HQ) :
    Sum (∀ i, Equal (x i) .zero) (Sigma HQ fun y =>
      Prod (∀ i, Equal ((x.mul y) i) (Q.unit.const i))
           (∀ i, Equal ((y.mul x) i) (Q.unit.const i))) :=
  (Rat.zeroTest (Detector.norm x)).fold (fun z => .inl ((definite x).1 z)) fun ne =>
    let ⟨t,h⟩ := Detector.inverse _ ne
    let q := (Q.sc qb.w).mul qa.conj
    let u := Q.sc (qa.normSq.w.prod qb.w)
    let p := Detector.sc t
    let l := pairLaw (qa.mul q) u rfl x p
    let r := pairLaw (q.mul qa) u rfl x p
    .inr ⟨q.value (x.envAB p),
      axes (via (liftEq (l .w)) h) (liftEq (l .x)) (liftEq (l .y)) (liftEq (l .z)),
      axes (via (liftEq (r .w)) h) (liftEq (r .x)) (liftEq (r .y)) (liftEq (r .z))⟩

def Q.mul_eval (a b : Q) : HQ.Eqv (a.mul b).const (a.const.mul b.const) :=
  axes rfl rfl rfl rfl
def HQ.phase_lifts :=
  let i := Q.basisI.const
  let j := Q.basisI.rotate.const
  let k := Q.basisI.rotate.rotate.const
  let t := Q.phase.const
  let ea := Q.check (fun _ => .zero) (Q.phase.mul Q.basisI) (Q.basisI.rotate.rotate.mul Q.phase) rfl
  let eb := Q.check (fun _ => .zero) (Q.phase.mul Q.basisI.rotate) (Q.basisI.mul Q.phase) rfl
  let a : Eqv (t.mul i) (k.mul t) := trans (symm (Q.mul_eval Q.phase Q.basisI)) (trans ea (Q.mul_eval Q.basisI.rotate.rotate Q.phase))
  let b : Eqv (t.mul j) (i.mul t) := trans (symm (Q.mul_eval Q.phase Q.basisI.rotate)) (trans eb (Q.mul_eval Q.basisI Q.phase))
  (atZero a, atZero b)

-- The rotation of two axes already determines the unit up to sign.
def Rat.unit_sign (g : Rat) (e : Eqv (g.prod g) one) :
    Sum (Eqv g one) (Eqv g.neg one) :=
  (natCompare g.n g.p).fold (fun l => .inl (square_lock g ⟨l.1.succ,l.2⟩ e))
    (fun l => .inl (square_lock g ⟨0,l⟩ e))
    (fun l => .inr (square_lock g.neg ⟨l.1.succ,l.2⟩
      (via (b := g.prod g) (prove g zero zero (fun x _ _ => x.neg.prod x.neg) (fun x _ _ => x.prod x) refl) e)))

def HQ.cycle_unique (q : HQ) (unit : Equal q.norm_sq.w .one)
    (hi : Eqv (q.mul Q.basisI.const) (Q.basisI.rotate.rotate.const.mul q))
    (hj : Eqv (q.mul Q.basisI.rotate.const) (Q.basisI.const.mul q)) :
    Sum (∀ i, Equal (q i) (Q.phase.const i)) (∀ i, Equal (q i) (Q.phase.neg.const i)) :=
  let v := q.envA
  let i := Q.basisI
  let j := i.rotate
  let k := j.rotate
  have y := via (Rat.symm (Term.check v (qa.mul i).x qa.w rfl))
    (via (liftEq (hi .x)) (Term.check v (k.mul qa).x qa.y.neg rfl))
  have z := via (Rat.symm (Term.check v (qa.mul j).y qa.w rfl))
    (via (liftEq (hj .y)) (Term.check v (i.mul qa).y qa.z.neg rfl))
  have x := via (Rat.symm (Term.check v (qa.mul j).z qa.x rfl))
    (via (liftEq (hj .z)) (Term.check v (i.mul qa).z qa.y rfl))
  let e := Rat.neg_congr y
  let ex := via x (Rat.symm e)
  let ey := Rat.symm e
  let ez := Rat.symm (Rat.neg_congr z)
  let t := qa.w.neg.sum qa.w.neg
  let r : Q := .mk qa.w qa.w.neg qa.w.neg qa.w.neg
  let s := fun {a b} (h : Equal a b) => mulEq h h
  let sq := via (Term.check v (t.prod t) r.normSq.w rfl)
    (via (addEq (addEq (Rat.same _) (s (Rat.symm ex))) (addEq (s (Rat.symm ey)) (s (Rat.symm ez)))) unit)
  let half := Q.phase.z
  let one := Q.unit.w
  let f := Term.check v (half.prod t) qa.w.neg rfl
  let g := Term.check v (half.prod one) half rfl
  (Rat.unit_sign _ sq).fold
    (fun h =>
      let a := via (Rat.symm f) (via (mulEq (Rat.same _) h) g)
      .inl (axes (Rat.neg_congr a) (via ex a) (via ey a) (via ez a)))
    (fun h =>
      let a := Rat.neg_congr (via (Rat.symm (Term.check v (half.prod t.neg) qa.w rfl))
         (via (mulEq (Rat.same _) h) g))
      .inr (axes (Rat.neg_congr a) (via ex a) (via ey a) (via ez a)))

/-! ## The stage-four witnesses -/
def compass_pinch_witness :=
  (atZero prime_norm_multiplicative, atZero ascending_worm_beats_swapped_compass_by_16,
    atZero pinch_16d_norm_explode, atZero pinch_8d_assoc_explode, atZero lyapunov_4d_exact_split)

def CompassPinch_U0 : Type := N1.statement compass_pinch_witness
def RussianDollStack_U4 := Prod (Type 4) (Prod (Type 3) (Prod (Type 2) (Type 1)))
def ftn_russian_doll_u4 : RussianDollStack_U4 := (Type 3, Type 2, Type 1, Type 0)
def ftn_theorem := (compass_pinch_witness, CD.unique_level, atZero CD.bridge, Detector.exact,
    HQ.definite, @HQ.noZeroDivisors, HQ.division,
    HQ.metric_rigidity, @K4.sharp, K4.damping, polarized_dn_completeness, ftn_russian_doll_u4)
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
def StageGuard s t := tensor (evidence (N1.ULift (LT s t)))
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
    let p : X.pos := ⟨N1.ULift.up ⟨0, .refl⟩, tick⟩
    Prod.mk (fun h : IsEmptyObj X => h.1 p)
      (fun m : Hom X (StageGuard s s top) => StageGuard_irreflexive s (m.1 p).1.2)
  ((fun h : IsEmptyObj top => h.1 tick), (fun h : IsPosOnly bottom => h tick),
    (fun h : IsSubSing two => points_distinct (h.1 left right)),
    (moved, twice), separated, guarded)

def dualLift X :
    let A := Lift (dual X)
    let B := dual (Lift X)
    Prod (Same A.pos B.pos) (Same A.neg B.neg) := ⟨.refl, .refl⟩

/-! ## Universal maps and polarized interaction -/
def Hom.transport (f : Hom X Y) (p : DN X.pos) : DN Y.pos :=
  fun k => p (fun x => k (f.1 x))
def Hom.build (f : Hom X Y) (stable : DN Y.pos → Y.pos) (p : DN X.pos) : Y.pos :=
  stable (f.transport p)
def Hom.kill (f : Hom X Y) (p : DN X.pos) : IsPosOnly Y :=
  fun r => f.transport p (fun y => Y.2.2 y r)

-- A map as a polarized object. A challenge supplies input and counter-witness.
def linear (X Y : (Polar : Type (u+1))) : Polar :=
  ⟨Hom X Y, Prod X.pos Y.neg, fun f q => Y.2.2 (f.1 q.1) q.2⟩
def interact X Y := dual (linear X (dual Y))

def curry (f : Hom (interact X Y) Z) : Hom X (linear Y Z) :=
  morphism (fun x => morphism (fun y => f.1 (x,y)) (fun z => (f.2.1 z).1 x))
    (fun q => (f.2.1 q.2).2.1 q.1)
def uncurry (f : Hom X (linear Y Z)) : Hom (interact X Y) Z :=
  morphism (fun p => (f.1 p.1).1 p.2)
    (fun z => morphism (fun x => (f.1 x).2.1 z) (fun y => f.2.1 (y,z)))

def curry_beta (f : Hom (interact X Y) Z) :
    Prod (∀ p, Same ((uncurry (curry f)).1 p) (f.1 p))
      (∀ r, Parallel ((uncurry (curry f)).2.1 r) (f.2.1 r)) :=
  ⟨fun _ => .refl, fun _ => .refl _⟩
def curry_eta (f : Hom X (linear Y Z)) :
    Prod (∀ p, Parallel ((curry (uncurry f)).1 p) (f.1 p))
      (∀ r, Same ((curry (uncurry f)).2.1 r) (f.2.1 r)) :=
  ⟨fun _ => .refl _, fun _ => .refl⟩

-- Every competing product with universal projections is isomorphic over X and Y.
def Cone (a : Hom P X) (b : Hom P Y) :=
  ∀ {W} (f : Hom W X) (g : Hom W Y), Sigma (Hom W P) fun h =>
    Prod (Parallel (compose h a) f) (Prod (Parallel (compose h b) g)
      (∀ k, Parallel (compose k a) f → Parallel (compose k b) g → Parallel k h))

def tensor_cone X Y : Cone (projectL X Y) (projectR X Y) := fun f g =>
  let laws := NPair_beta f g
  ⟨pair f g, laws.1, laws.2, fun k => NPair_unique k f g⟩

def tensor_rigid (a : Hom P X) (b : Hom P Y) (h : Cone a b) :
    Sigma (Hom (tensor X Y) P) fun k =>
      Prod (Parallel (compose k (pair a b)) (identity _))
        (Parallel (compose (pair a b) k) (identity _)) :=
  let ⟨k,l,r,_⟩ := h (projectL X Y) (projectR X Y)
  let ⟨_,_,_,uniq⟩ := h a b
  let i := uniq (identity P) (.refl a) (.refl b)
  let j := uniq (compose (pair a b) k)
    ⟨fun x => l.1 ((pair a b).1 x), fun r => ap (pair a b).2.1 (l.2 r)⟩
    ⟨fun x => r.1 ((pair a b).1 x), fun z => ap (pair a b).2.1 (r.2 z)⟩
  ⟨k, ⟨fun x => N1.PropLift.mk (congrArg2 Prod.mk (l.1 x).2 (r.1 x).2), splitSum l.2 r.2⟩,
    ⟨fun x => chain (j.1 x) (rev (i.1 x)), fun z => chain (j.2 z) (rev (i.2 z))⟩⟩

def chu_laws := (@Hom.build, @Hom.kill, @curry_beta, @curry_eta, tensor_cone, @tensor_rigid)

-- bottom is initial, but its categorical product with itself has two projections.
-- Therefore no object W represents maps out of (- × bottom) into bottom.
def noProductHom (W : Polar)
    (pack : Hom (tensor bottom bottom) bottom → Hom bottom W)
    (faithful : ∀ f g, Parallel (pack f) (pack g) → Parallel f g) : Void :=
  let f := projectL bottom bottom
  let g := projectR bottom bottom
  let a := NZero_unique (pack f)
  let b := NZero_unique (pack g)
  let h := faithful f g ⟨fun x => abort x, fun r => chain (a.2 r) (rev (b.2 r))⟩
  points_distinct (h.2 tick)

def IsEmptyObj.lift (h : IsEmptyObj X) : IsEmptyObj (Lift X) :=
  ⟨fun p => h.1 p.2, fun r => h.2 r.2⟩
def IsPosOnly.lift (h : IsPosOnly X) : IsPosOnly (Lift X) := fun r => h r.2
def top_positive : IsPosOnly top := id
def top_subsingleton : IsSubSing top :=
  ⟨Cycle.single (Cycle.single .refl), fun r => abort r⟩

-- Covariant Yoneda. Only the unit at the source and the action laws are needed.
def yoneda {O : Type u} {H : O → O → Type v} (a : O) (unit : H a a)
    (comp : ∀ {x y z}, H x y → H y z → H x z)
    (law : ∀ x (h : H a x), Same (comp unit h) h)
    (F : O → Type w) (act : ∀ {x y}, H x y → F x → F y)
    (fix : ∀ p, Same (act unit p) p)
    (run : ∀ x y (h : H a x) (g : H x y) p, Same (act (comp h g) p) (act g (act h p))) :
    let T := Sigma (∀ x, H a x → F x) fun α =>
      ∀ x y (h : H a x) (g : H x y), Same (α y (comp h g)) (act g (α x h))
    Sigma (F a → T) fun rep =>
      Prod (∀ p, Same ((rep p).1 a unit) p)
        (∀ α : T, ∀ x h, Same ((rep (α.1 a unit)).1 x h) (α.1 x h)) :=
  ⟨fun p => ⟨fun _ h => act h p, fun x y h g => run x y h g p⟩, fix,
   fun α x h => chain (rev (α.2 a x unit h)) (ap (α.1 x) (law x h))⟩

-- A natural operation on all outgoing maps is precomposition by a unique map.
def yoneda_full_faithful {O : Type u} {H : O → O → Type v} (unit : ∀ a, H a a)
    (comp : ∀ {x y z}, H x y → H y z → H x z)
    (l : ∀ a x (h : H a x), Same (comp (unit a) h) h)
    (r : ∀ a x (h : H a x), Same (comp h (unit x)) h)
    (assoc : ∀ a b c d (f : H a b) (g : H b c) (h : H c d),
      Same (comp f (comp g h)) (comp (comp f g) h)) (a b : O) :=
  yoneda (H := H) a (unit a) comp (l a) (H b) (fun h f => comp f h) (r b a)
    (fun x y h g p => assoc b a x y p h g)

def Parallel.trans {f g h : Hom X Y} (p : Parallel f g) (q : Parallel g h) : Parallel f h :=
  ⟨fun x => chain (p.1 x) (q.1 x), fun r => chain (p.2 r) (q.2 r)⟩

def Parallel.symm {f g : Hom X Y} (p : Parallel f g) : Parallel g f :=
  ⟨fun x => rev (p.1 x), fun r => rev (p.2 r)⟩

def polar_yoneda (A B : Polar) (α : ∀ X, Hom A X → Hom B X)
    (respect : ∀ X f g, Parallel f g → Parallel (α X f) (α X g))
    (natural : ∀ X Y f (h : Hom X Y), Parallel (α Y (compose f h)) (compose (α X f) h)) :
    let represents := fun u : Hom B A => ∀ X f, Parallel (α X f) (compose u f)
    Sigma (Hom B A) fun u => Prod (represents u) (∀ v, represents v → Parallel v u) :=
  ⟨α A (identity A), fun X f =>
    (respect X _ _ (NComp_unit_left f)).symm.trans (natural A X (identity A) f),
   fun v hv => ((hv A (identity A)).trans (NComp_unit_right v)).symm⟩

-- The neutral phase admits either extension. A resolved phase can only persist.
def Extends (q p : Option θ) := Sum (Same p none) (Same q p)
def ForcesNot (G : Option θ → Type) (p : Option θ) := ∀ q, Extends q p → Refutation (G q)

def split_forcing (s : θ) :
    let G := fun p => Same p (some s)
    let deny := ForcesNot G
    Prod (Prod (Refutation (G none)) (Refutation (deny none)))
      (Prod (Prod (G (some s)) (deny (some (ε s))))
        (∀ p, Sigma (Option θ) fun q => Prod (Extends q p) (Sum (G q) (deny q)))) :=
  let G := fun p => Same p (some s)
  let neutral (t : θ) (h : Same none (some t)) : Void :=
    N1.eq_ind _ none (fun x _ => Option.rec (motive := fun _ => Type) N1.Unit (fun _ => Void) x) tick _ h
  let resolved (t : θ) : ∀ q, Extends q (some t) → Same q (some t) :=
    fun _ => splitSum (fun h => abort (neutral t (rev h))) id
  let deny : ForcesNot G (some (ε s)) := fun q h k =>
    epsilon_no_fix s (ap (fun x => Option.rec (motive := fun _ => θ) s id x) (chain (rev k) (resolved _ q h)))
  let d (t : θ) := Sum (Same t s) (Same t (ε s))
  let sides : ∀ t, d t := @θ.cases (fun x => ∀ t, Sum (Same t x) (Same t (ε x)))
    (θ.cases (.inl refl) (.inr refl)) (θ.cases (.inr refl) (.inl refl)) s
  ⟨⟨neutral s, fun h => h (some s) (.inl refl) refl⟩, ⟨refl, deny⟩,
   Option.rec ⟨some s, .inl refl, .inl refl⟩ fun t =>
    ⟨some t, .inr refl, (sides t).fold (fun h => .inl (ap some h)) (fun h => .inr (h.2 ▸ deny))⟩⟩

def universal_laws := (CountNat, @counting_rigidity, @nno_unique, @yoneda,
  @yoneda_full_faithful, polar_yoneda, split_forcing)

-- A displayed predicate determines a unique lift exactly when its fibers are thin.
def Lifts {B : Type u} (P : B → Type v) :=
  ∀ (X : Type) (b : X → B) (_ : ∀ x, P (b x)),
    Sigma (X → Sigma B P) fun m => Prod (∀ x, Same (m x).1 (b x))
      (∀ n : X → Sigma B P, (∀ x, Same (n x).1 (b x)) → ∀ x, Same (n x) (m x))

def unique_lifts {B : Type u} (P : B → Type v) :
    Equivalent (Lifts P) (∀ b, Unique (P b)) :=
  ⟨fun lifts b p q =>
    let ⟨_, _, all⟩ := lifts N1.Unit (fun _ => b) (fun _ => p)
    let e := chain (all (fun _ => ⟨b, p⟩) (fun _ => refl) tick)
      (rev (all (fun _ => ⟨b, q⟩) (fun _ => refl) tick))
    let read (t : Sigma B P) (h : Eq t.1 b) : P b := Eq.rec (motive := fun c _ => P c) t.2 h
    N1.eq_ind (Sigma B P) ⟨b, p⟩ (fun t _ => ∀ h : Eq t.1 b, Same p (read t h)) (fun _ => refl) _ e rfl,
   fun thin _ b h =>
    let lift (x : B) (p : P x) (t : Sigma B P) (e : Same t.1 x) : Same t ⟨x, p⟩ :=
      N1.eq_ind _ t.1 (fun y _ => ∀ q : P y, Same t ⟨y, q⟩)
        (fun q => ap (fun r => Sigma.mk t.1 r) (thin _ t.2 q)) _ e p
    ⟨fun x => ⟨b x, h x⟩, fun _ => refl, fun n r x => lift _ _ (n x) (r x)⟩⟩

def pullback {A B D : Type} (f : A → D) (g : B → D) :
    Lifts (fun z : Prod A B => Same (f z.1) (g z.2)) :=
  (unique_lifts _).2 fun _ ⟨.unit, _⟩ ⟨.unit, _⟩ => refl

def terminal_iso {O : Type u} (H : O → O → Type v) (unit : ∀ a, H a a)
    (comp : ∀ {x y z}, H x y → H y z → H x z) (a b : O)
    (toA : ∀ x, H x a) (ua : ∀ x, Unique (H x a))
    (toB : ∀ x, H x b) (ub : ∀ x, Unique (H x b)) :
    Sigma (H a b) fun f => Sigma (H b a) fun g =>
      Prod (Same (comp f g) (unit a)) (Prod (Same (comp g f) (unit b))
        (Prod (∀ k, Same k f) (∀ h, Same h g))) :=
  ⟨toB a, toA b, ua a _ _, ub b _ _, fun k => ub a k _, fun h => ua b h _⟩

def lifting_laws := (@unique_lifts, @pullback, @terminal_iso)

/-! ## Which consequence relations admit a polarized presentation?

A context assigns a type of evidence to each claim. Identity uses a given
hypothesis. Substitution replaces every hypothesis of one derivation by
a derivation from another context. The set of claims and the relation
between contexts and claims are arbitrary. -/
def Consequence (A : Type u) := (A → Type u) → A → Type u
def Consequence.Rules {A : Type u} (C : Consequence A) :=
  Prod (∀ Γ a, Γ a → C Γ a)
    (∀ Γ Δ, (∀ a, Γ a → C Δ a) → ∀ b, C Γ b → C Δ b)

def Consequence.Models {A : Type u} (C : Consequence A) :=
  Sigma (A → Type u) fun M => ∀ a, C M a → M a

def Consequence.Satisfies {A : Type u} (M : A → (Polar : Type (u+1))) (Γ : A → Type u) :=
  ∀ a, Hom (evidence (Γ a)) (M a)

def Consequence.Represents {A : Type u} {I : Type (u+1)} (C : Consequence A)
    (view : I → A → (Polar : Type (u+1))) :=
  ∀ Γ a, Equivalent (C Γ a) (∀ i, Satisfies (view i) Γ → (view i a).pos)

def Consequence.canonical {A : Type u} (C : Consequence A) (i : Models C) (a : A) := evidence (i.1 a)
def Consequence.present {A : Type u} {C : Consequence A} (h : Rules C) :
    Represents C (canonical C) :=
  fun Γ a =>
    let free : Models C := ⟨C Γ,fun b => h.2 (C Γ) Γ (fun _ => id) b⟩
    ⟨fun d M env => M.2 a (h.2 Γ M.1 (fun x p => h.1 _ _ ((env x).1 p)) a d),
     fun valid => valid free (fun x => morphism (h.1 Γ x) (fun r p => r (h.1 Γ x p)))⟩

-- Arbitrary polarized worlds suffice in the reverse direction.
def Consequence.representation {A : Type u} (C : Consequence A) :
    Equivalent (Rules C) (Sigma (Type (u+1)) fun I =>
      Sigma (I → A → (Polar : Type (u+1))) (Represents C)) :=
  ⟨fun h => ⟨Models C, canonical C, present h⟩,
   fun ⟨_,view,w⟩ =>
    ⟨fun Γ a x => (w Γ a).2 (fun _ env => (env a).1 x),
     fun Γ Δ σ b d => (w Δ b).2 fun i env =>
       let act a x := (w Δ a).1 (σ a x) i env
       (w Γ b).1 d i (fun a => morphism (act a) (fun r x => (view i a).2.2 (act a x) r))⟩⟩

-- Extending a calculus reverses inclusion of its closed contexts.
def Consequence.inclusion {A : Type u} {C D : Consequence A} (h : Rules C) (k : Rules D) :
    Equivalent (∀ Γ a, C Γ a → D Γ a)
      (∀ M, (∀ a, D M a → M a) → ∀ b, C M b → M b) :=
  ⟨fun p M m a x => m a (p M a x),
   fun p Γ a x => (present k Γ a).2 fun i env =>
     (present h Γ a).1 x ⟨i.1,p i.1 i.2⟩ env⟩

-- The common content of *all* such relations is itself determined.
-- The calculus returning just its premises witnesses sharpness.
def Consequence.unavoidable {A : Type u} (Γ : A → Type u) (a : A) :
    Equivalent (∀ C : Consequence A, Rules C → C Γ a) (Γ a) :=
  ⟨fun all => all (fun Δ => Δ) ⟨fun _ _ => id,fun _ _ σ => σ⟩,fun p _ h => h.1 Γ a p⟩

-- Arbitrary premises and conclusions can be tested by ordinary evidence
-- objects. Each model of D tests that every C-derivation can be transported.
def Consequence.transport {A B : Type u} {C : Consequence A} {D : Consequence B}
    (h : Rules C) (k : Rules D) (f : A → B) :
    Equivalent (∀ Γ Δ, (∀ a, Γ a → D Δ (f a)) → ∀ b, C Γ b → D Δ (f b))
      (∀ M : Models D, ∀ a, C (fun x => M.1 (f x)) a → M.1 (f a)) :=
  ⟨fun copy M a d => M.2 _ (copy _ M.1 (fun _ => k.1 _ _) a d),
   fun models _ Δ σ b d =>
    let free : Models D := ⟨D Δ,fun a => k.2 (D Δ) Δ (fun _ => id) a⟩
    models free b (h.2 _ _ (fun a p => h.1 _ _ (σ a p)) b d)⟩

/-! ## Recognizing finite constructions by the relations they preserve -/
-- C labels constants, B labels binary operations. A unary operation can ignore
-- its second argument. The first summand carries an expression to greater depth.
def Formula (C B : Type u) (I : Type) : Nat → Type u :=
  ind (Sum C I) fun _ X => Sum X (Prod B (Prod X X))

def Formula.run {C B : Type u} {I : Type} {A : Type u} (c : C → A) (b : B → A → A → A) :
    ∀ n, Formula C B I n → (I → A) → A :=
  ind (splitSum (fun k _ => c k) (fun i x => x i)) fun _ recEval =>
    splitSum recEval (fun p x => b p.1 (recEval p.2.1 x) (recEval p.2.2 x))

-- Keep programs executable even when their subtrees have different depth bounds.
def Formula.Tree (C B : Type u) (I : Type) := Sigma Nat (Formula C B I)
def Formula.extend {C B : Type u} {I : Type} (p : Tree C B I) (k : Nat) : Formula C B I (add k p.1) :=
  N1.nat_ind (fun t => Formula C B I (add t p.1)) k p.2 (fun _ => .inl)
def Formula.node {C B : Type u} {I : Type} (k : B) (p q : Tree C B I) : Tree C B I :=
  ⟨(add q.1 p.1).succ, .inr (k,extend p q.1,(add_comm p.1 q.1).2 ▸ extend q p.1)⟩
def Formula.read {C B A : Type u} {I : Type} (c : C → A) (b : B → A → A → A)
    (x : I → A) (p : Tree C B I) := run c b p.1 p.2 x
def Formula.readNode {C B A : Type u} {I : Type} (c : C → A) (b : B → A → A → A)
    (x : I → A) (k : B) (p q : Tree C B I) :
    Same (read c b x (node k p q)) (b k (read c b x p) (read c b x q)) :=
  let unchanged (t : Tree C B I) : ∀ m, Same (run c b _ (extend t m) x) (read c b x t) :=
    ind refl (fun _ => id)
  let shift (n m) (h : Eq n m) (e : Formula C B I n) : Same (run c b m (h ▸ e) x) (run c b n e x) :=
    match h with | .refl _ => refl
  N1.PropLift.mk (congrArg2 (b k) (unchanged p q.1).2
    (chain (shift _ _ (add_comm p.1 q.1).2 (extend q p.1)) (unchanged q p.1)).2)

def Formula.Writes {C B : Type u} {I : Type} {A : Type u} (c : C → A) (b : B → A → A → A) (f : (I → A) → A) :=
  Sigma Nat fun n => Sigma (Formula C B I n) fun e => ∀ x, Same (run c b n e x) (f x)

def Formula.join {A : Type u} {C B : Type u} {I : Type} {c : C → A} {b : B → A → A → A} (k : B) {f g : (I → A) → A}
    (p : Writes c b f) (q : Writes c b g) : Writes c b (fun x => b k (f x) (g x)) :=
  let u : Tree C B I := ⟨p.1,p.2.1⟩
  let v : Tree C B I := ⟨q.1,q.2.1⟩
  ⟨(node k u v).1,(node k u v).2,fun x => chain (readNode c b x k u v)
    (N1.PropLift.mk (congrArg2 (b k) (p.2.2 x).2 (q.2.2 x).2))⟩

def Formula.Closed {C B : Type u} {J A : Type u} (c : C → A) (b : B → A → A → A) (R : (J → A) → Type u) :=
  Prod (∀ v w, R v → (∀ j, Same (v j) (w j)) → R w)
    (Prod (∀ k, R (fun _ => c k)) (∀ k v w, R v → R w → R (fun j => b k (v j) (w j))))

-- One relation suffices for the converse. Its columns are all finite expressions
-- observed simultaneously on every assignment of the variables.
def Formula.recognize {C B : Type u} {I : Type} {A : Type u} (c : C → A) (b : B → A → A → A) (f : (I → A) → A) :
    Equivalent (Writes c b f) (∀ (J : Type u) (R : (J → A) → Type u), Closed c b R →
      ∀ x : J → I → A, (∀ i, R (fun j => x j i)) → R (fun j => f (x j))) :=
  ⟨fun ⟨n,e,h⟩ _ R ⟨transport,seed,step⟩ x cols =>
    let holds : ∀ k (p : Formula C B I k), R (fun j => run c b k p (x j)) :=
      ind (splitSum seed cols) fun _ ih => splitSum ih (fun p => step p.1 _ _ (ih p.2.1) (ih p.2.2))
    transport _ _ (holds n e) (fun j => h (x j)),
   fun preserve => preserve (I → A) (Writes c b)
     ⟨fun _ _ ⟨n,e,h⟩ k => ⟨n,e,fun x => chain (h x) (k x)⟩,
      fun k => ⟨0,.inl k,fun _ => refl⟩,fun k _ _ => join k⟩
     id (fun i => ⟨0,.inr i,fun _ => refl⟩)⟩

-- B simulates D on all open expressions iff every B-invariant is a D-invariant.
def Formula.simulates {C B E D : Type u} {A : Type u} (c : C → A) (b : B → A → A → A)
    (e : E → A) (d : D → A → A → A) :
    Equivalent (∀ (I : Type) (f : (I → A) → A), Writes e d f → Writes c b f)
      (∀ (J : Type u) (R : (J → A) → Type u), Closed c b R → Closed e d R) :=
  ⟨fun convert J R h =>
    let constant k := convert Void (fun _ => e k) ⟨0,.inl k,fun _ => refl⟩
    let op k := convert θ (fun x => d k (x .τ) (x .π))
      ⟨1,.inr (k,N1.Sum.inr θ.τ,N1.Sum.inr θ.π),fun _ => refl⟩
    ⟨h.1, fun k => (recognize c b _).1 (constant k) J R h (fun _ => abort) (fun i => abort i),
      fun k v w u t => (recognize c b _).1 (op k) J R h
        (fun j s => s.choose (v j) (w j)) (θ.cases u t)⟩,
   fun transfer _ f g => (recognize c b f).2 fun J R h =>
     (recognize e d f).1 g J R (transfer J R h)⟩

/-! ## Uniform actions on arbitrary interpretations -/
def Formula.Action (C B : Type u) (I : Type) :=
  ∀ A : Type u, (C → A) → (B → A → A → A) → (I → A) → A
def Formula.Natural {C B : Type u} {I : Type} (F : Action C B I) :=
  ∀ (A D : Type u) (c : C → A) (b : B → A → A → A) (e : C → D) (d : B → D → D → D)
    (h : A → D), (∀ k, Same (h (c k)) (e k)) → (∀ k s t, Same (h (b k s t)) (d k (h s) (h t))) →
    ∀ x y, (∀ i, Same (h (x i)) (y i)) → Same (h (F A c b x)) (F D e d y)

def Formula.test {C B : Type u} {I : Type} (F : Action C B I) : Tree C B I :=
  F _ (fun k => ⟨0,.inl k⟩) node (fun i => ⟨0,.inr i⟩)
-- Evaluate once in the algebra of expressions. Every interpretation receives that very expression.
def Formula.uniform {C B : Type u} {I : Type} (F : Action C B I) :
    Equivalent (Natural F) (Sigma (Tree C B I) fun p =>
      ∀ (A : Type u) (c : C → A) (b : B → A → A → A) (x : I → A), Same (read c b x p) (F A c b x)) :=
  ⟨fun h =>
    ⟨test F,fun A c b x =>
      h (Tree C B I) A (fun k => ⟨0,.inl k⟩) node c b (read c b x)
        (fun _ => refl) (readNode c b x) (fun i => ⟨0,.inr i⟩) x (fun _ => refl)⟩,
   fun ⟨p,w⟩ A D c b e d h constants operations x y inputs =>
    let eval : ∀ n (t : Formula C B I n), Same (h (run c b n t x)) (run e d n t y) :=
      ind (splitSum constants inputs) fun _ ih => splitSum ih fun q =>
        chain (operations q.1 _ _) (N1.PropLift.mk (congrArg2 (d q.1) (ih q.2.1).2 (ih q.2.2).2))
    chain (rev (ap h (w A c b x))) (chain (eval p.1 p.2) (w D e d y))⟩

def Formula.determine {C B : Type u} {I : Type} (F G : Action C B I) (f : Natural F) (g : Natural G) :
    Equivalent (Same (test F) (test G))
      (∀ (A : Type u) (c : C → A) (b : B → A → A → A) (x : I → A), Same (F A c b x) (G A c b x)) :=
  ⟨fun eq A c b x => chain (rev (((uniform F).1 f).2 A c b x))
      (chain (ap (read c b x) eq) (((uniform G).1 g).2 A c b x)),
    fun h => h (Tree C B I) (fun k => ⟨0,.inl k⟩) node (fun i => ⟨0,.inr i⟩)⟩

-- The generic interpreter for a single transition is counting from zero.
def step_action (F : ∀ X : Type, (X → X) → X → X) :=
  ∀ (X Y : Type) (s : X → X) (t : Y → Y) (h : X → Y),
    (∀ x, Same (h (s x)) (t (h x))) → ∀ x, Same (h (F X s x)) (F Y t (h x))
def step_count (F : ∀ X : Type, (X → X) → X → X) :
    Equivalent (step_action F)
      (Sigma Nat fun n => Prod (∀ (X : Type) (s : X → X) (x : X), Same (F X s x) (nno_rec X x s n))
        (∀ m, (∀ (X : Type) (s : X → X) (x : X), Same (F X s x) (nno_rec X x s m)) → E m n)) :=
  ⟨fun h => ⟨F Nat Nat.succ 0,fun X s x => rev (h Nat X Nat.succ s (nno_rec X x s) (fun _ => refl) 0),
      fun m k => chain (rev (add_zero_r m)) (rev (k Nat Nat.succ 0))⟩,
   fun ⟨n,w,_⟩ X Y s t h e x =>
    let moves : ∀ k, Same (h (nno_rec X x s k)) (nno_rec Y (h x) t k) :=
      ind refl fun _ ih => chain (e _) (ap t ih)
    chain (ap h (w X s x)) (chain (moves n) (rev (w Y t (h x))))⟩

-- The two phases encode n and −(n+1), so zero occurs only once.
def Offset := Sum Nat Nat
def Offset.line : Iso Offset Offset :=
  let f : Offset → Offset := splitSum (fun n => .inl n.succ) (ind (.inl 0) (fun n _ => .inr n))
  let g : Offset → Offset := splitSum (ind (.inr 0) (fun n _ => .inl n)) (fun n => .inr n.succ)
  ⟨f, g, splitSum (fun _ => refl) (ind refl (fun _ _ => refl)),
    splitSum (ind refl (fun _ _ => refl)) (fun _ => refl)⟩

def Offset.run (s : Iso X X) (x : X) : Offset → X :=
  splitSum (nno_rec X x s.1) (nno_rec X (s.2.1 x) s.2.1)

def reversible_count (F : ∀ X : Type, Iso X X → X → X) :
    let agrees := fun i => ∀ X s x, Same (F X s x) (Offset.run s x i)
    Equivalent (∀ (X Y : Type) (s : Iso X X) (t : Iso Y Y) (h : X → Y),
      (∀ x, Same (h (s.1 x)) (t.1 (h x))) → ∀ x, Same (h (F X s x)) (F Y t (h x)))
      (Sigma Offset fun i => Prod (agrees i) (∀ j, agrees j → Same j i)) :=
  let L := Offset.line
  let o : Offset := .inl 0
  let read : ∀ i, Same (Offset.run L o i) i :=
    splitSum (ind refl fun _ h => ap L.1 h) (ind refl fun _ h => ap L.2.1 h)
  ⟨fun h => ⟨F Offset L o, fun X s x =>
      let run := Offset.run s x
      let step : ∀ i, Same (run (L.1 i)) (s.1 (run i)) :=
        splitSum (fun _ => refl) (ind (rev (s.2.2.2 x)) (fun n _ => rev (s.2.2.2 (run (.inr n)))))
      rev (h Offset X L s run step o),
      fun j k => rev (chain (k Offset L o) (read j))⟩,
   fun ⟨i,w,_⟩ X Y s t h e x =>
    let back y := chain (rev (t.2.2.1 (h (s.2.1 y))))
      (ap t.2.1 (chain (rev (e (s.2.1 y))) (ap h (s.2.2.2 y))))
    let moves : ∀ j, Same (h (Offset.run s x j)) (Offset.run t (h x) j) :=
      splitSum (ind refl fun _ ih => chain (e _) (ap t.1 ih))
        (ind (back x) fun _ ih => chain (back _) (ap t.2.1 ih))
    chain (ap h (w X s x)) (chain (moves i) (rev (w Y t (h x))))⟩

def Formula.digit (s : θ) : Nat := s.choose 1 0
def Formula.op (s : θ) := s.choose add mul
def Formula.Arith (C B : θ → Type) :=
  Writes (fun k : Sigma θ C => digit k.1) (fun k : Sigma θ B => op k.1) (I := θ)

-- Each of the four indispensable symbols has a relation preserved by the other three.
def Formula.obstruction {C B : θ → Type} {J : Type} {f} (h : Arith C B f)
    (P : Type) (R : (J → Nat) → Type) (eq : ∀ x y, R x → (∀ j, E (x j) (y j)) → R y)
    (seed : ∀ s, C s → Sum P (R (fun _ => digit s)))
    (step : ∀ s, B s → ∀ x y, R x → R y → Sum P (R (fun j => op s (x j) (y j))))
    (v : J → θ → Nat) (cols : ∀ i, R (fun j => v j i)) (fails : Not0 (R (fun j => f (v j)))) : P :=
  let handle (z : J → Nat) := Sum P (R z)
  let keep {x y} (g : R x → handle y) (p : handle x) : handle y := p.fold .inl g
  ((recognize _ _ f).1 h J handle
    ⟨fun _ _ p e => keep (fun r => .inr (eq _ _ r e)) p, fun k => seed k.1 k.2,
     fun k x y p q => keep (fun a => keep (step k.1 k.2 x y a) q) p⟩ v (fun i => .inr (cols i))).fold id
      (fun r => abort (fails r))

def Formula.independence (C B : θ → Type)
    (num : ∀ s, Arith C B (fun _ => digit s))
    (ops : ∀ s, Arith C B (fun x => op s (x .τ) (x .π))) :
    Prod (∀ s, C s) (∀ s, B s) :=
  let pair {P : Type} (R : Nat → Type) (e : ∀ x y, R x → E x y → R y)
      (seed : ∀ s, C s → Sum P (R (digit s)))
      (step : ∀ s, B s → ∀ x y, R x → R y → Sum P (R (op s x y)))
      (a : Nat) (p : R a) (f) (w : Arith C B f) (deny : Not0 (R (f (fun _ => a)))) :=
    obstruction w P (fun x : N1.Unit → Nat => R (x tick)) (fun _ _ l h => e _ _ l (h tick))
      seed (fun s k x y => step s k (x tick) (y tick)) (fun _ _ => a) (fun _ => p) deny
  let one := pair (fun x => E x 0) (fun _ _ h e => chain (rev e) h)
    (θ.cases .inl (fun _ => .inr refl))
    (fun s _ _ _ x y => .inr (chain (binary (op s) x y) (θ.cases (P := fun i => E (op i 0 0) 0) refl refl s)))
    0 refl _ (num .τ) (fun h => clash h.2)
  let nz : ∀ x y, nonzero x → nonzero y → Prod (nonzero (add x y)) (nonzero (mul x y))
    | 0,_,x,_ => abort (x refl)
    | .succ _,0,_,y => abort (y refl)
    | .succ _,.succ _,_,_ => ⟨fun h => clash h.2,fun h => clash h.2⟩
  let zero := pair nonzero (fun _ _ h e => e.2 ▸ h)
    (θ.cases (fun _ => .inr (fun h => clash h.2)) .inl)
    (θ.cases (fun _ i j p q => .inr (nz i j p q).1) (fun _ i j p q => .inr (nz i j p q).2))
    1 (fun h => clash h.2) _ (num .π) (fun h => h refl)
  let plus := pair (fun x => Sum (E x 0) (E x 1))
    (fun _ _ h e => e.2 ▸ h) (θ.cases (fun _ => .inr (.inr refl)) (fun _ => .inr (.inl refl)))
    (θ.cases (fun k _ _ _ _ => .inl k) (fun _ _ j p q => .inr (p.fold
      (fun z => .inl (ap (mul · j) z)) (fun o =>
        N1.eq_ind Nat j (fun t _ => Sum (E t 0) (E t 1)) q _ (rev (chain (ap (mul · j) o) (mul_one_l j)))))))
    1 (.inr refl) _ (ops .τ) (fun h => h.fold (fun e => clash e.2) (fun e => clash (ap pred_nat e).2))
  let affine (v : Nat → Nat) := E (add (v 0) (v 2)) (add (v 1) (v 1))
  let shuffle a b c d := chain (add_assoc a b (add c d)) (chain (ap (add a) (add_swap b c d))
    (rev (add_assoc a c (add b d))))
  let times := obstruction (ops .π) (B .π) affine
    (fun _ _ l h => chain (rev (binary add (h 0) (h 2))) (chain l (binary add (h 1) (h 1))))
    (fun _ _ => .inr refl)
    (θ.cases (fun _ _ _ p q => .inr (chain (shuffle _ _ _ _) (chain (binary add p q) (shuffle _ _ _ _))))
      (fun k _ _ _ _ => .inl k)) (fun n _ => n) (fun _ => refl) (fun e => clash (ap pred_nat (ap pred_nat e)).2)
  ⟨θ.cases one zero,θ.cases plus times⟩

/-! ## Reflection -/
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

def ftn_v2_stage6_core :=
  (ftn1_root, (atZero k4_1plus3_prime_above_9_4,
    hq_compass, hq_s4, hq_laver, hq_hopf, hq_sink, hurwitz_laws,
    atZero HQ.action_exists, atZero (@HQ.action_forced)), evidence Type)
def ref_stage6 := (N1.atStage 6 ftn_v2_stage6_core).next.proof

def polarClosure (X : Polar) (p : X.pos) :
    Prod (Refutation (Hom X (dual X))) (Hom (dual X) X) :=
  ⟨fun m => X.2.2 p (m.1 p), morphism (fun _ => p) (fun _ => p)⟩

def ftn_v2_theorem := (ref_stage6, polarClosure top tick)
def ftn_v2_consistent := ftn_v2_theorem.2.1
def ftn_v2_explosion := ftn_v2_theorem.2.2
def closure := (N1.atStage 7 ftn_v2_theorem).next.proof
def fromSix (p : P) := (N1.atStage 6 p).next.next.proof
def irreducible := fromSix generators
def elevator := fromSix dualLift
def pi01 := fromSix verified
def scaffold_witnesses :=
  (irreducible, closure, elevator, pi01)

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

/-! ## Splitting and diagonal escape -/
def Branch := Nat → θ
def Follows (length : P → Nat) (bits : P → Branch) (y : Branch) (p : P) :=
  ∀ i, LT i (length p) → Same (y i) (bits p i)

-- A growing chain of finite observations determines every coordinate.
def fusion (length : P → Nat) (bits : P → Branch) (walk : Nat → P)
    (grow : ∀ n, LT (length (walk n)) (length (walk n.succ)))
    (keep : ∀ n, Follows length bits (bits (walk n.succ)) (walk n)) :
    Sigma Branch fun y => Prod (∀ n, LT n (length (walk n.succ))) (∀ n, Follows length bits y (walk n)) :=
  let size n := length (walk n)
  let next {i n} (hi : LE i (size n)) : LT i (size n.succ) :=
    let ⟨a, h⟩ := grow n
    ⟨add a hi.1, chain (up (chain (add_assoc _ _ _) (ap (add a) hi.2))) h⟩
  let bound : ∀ n, LE n (size n) := ind ⟨size 0, add_zero_r _⟩ (fun _ h => asLater (next h))
  let later i n (h : LT i (size n)) : ∀ d, Prod (LT i (size (add d n)))
      (Same (bits (walk (add d n)) i) (bits (walk n) i)) :=
    ind ⟨h, refl⟩ fun _ r =>
      ⟨next ⟨r.1.1.succ, r.1.2⟩, chain (keep _ i r.1) r.2⟩
  let hit i := next (bound i)
  ⟨fun i => bits (walk i.succ) i, hit, fun n i h =>
    chain (rev (later i i.succ (hit i) n).2)
      (chain (ap (fun k => bits (walk k) i) (add_comm n i.succ)) (later i n h i.succ).2)⟩

def Through (length : P → Nat) (bits : P → Branch) (D : Nat → P → Type) (y : Branch) :=
  ∀ n, Sigma P fun p => Prod (D n p) (Prod (LT n (length p)) (Follows length bits y p))

def SplitFamily (S : Branch → Type u) :=
  Sigma (Branch → Branch) fun decode => Prod
    (∀ x : Branch, Sigma Branch fun y => Prod (S y) (∀ n, Same (decode y n) (x n)))
    (∀ e : Nat → Branch, Sigma Branch fun y => Prod (S y)
      (∀ n, Sigma Nat fun i => Not0 (Same (e n i) (y i))))

-- Each fork may pass through an arbitrarily long extension satisfying requirement n.
def splitFrontier (length : P → Nat) (bits : P → Branch) (D : Nat → P → Type)
    (root : P) (step : Nat → P → θ → P)
    (fork : ∀ n p b, let q := step n p b
      Prod (LT (length p) (length q)) (Prod (Follows length bits (bits q) p)
        (Prod (Same (bits q (length p)) b) (D n q)))) : SplitFamily (Through length bits D) :=
  let trace (choose : Nat → P → θ) := ind (motive := fun _ => P) root fun n p => step n p (choose n p)
  let realize (choose : Nat → P → θ) :
      Sigma Branch fun y => Prod (Through length bits D y) (∀ n, Same (y (length (trace choose n))) (choose n (trace choose n))) :=
    let w := trace choose
    let adv n := fork n (w n) (choose n (w n))
    let ⟨y, bound, keep⟩ := fusion length bits w (fun n => (adv n).1) (fun n => (adv n).2.1)
    ⟨y, (fun n => ⟨w n.succ, (adv n).2.2.2, bound n, keep n.succ⟩),
      fun n => chain (keep n.succ _ (adv n).1) (adv n).2.2.1⟩
  let decode (y : Branch) n := y (length (trace (fun _ p => y (length p)) n))
  let embed (x : Branch) : Sigma Branch fun y => Prod (Through length bits D y) (∀ n, Same (decode y n) (x n)) :=
    let ⟨y, meets, read⟩ := realize (fun n _ => x n)
    let recover := fun p => y (length p)
    let sync : ∀ n, Same (trace (fun _ => recover) n) (trace (fun k _ => x k) n) :=
      ind refl fun n ih => chain (ap (fun p => step n p (recover p)) ih) (ap (step n _) (read n))
    ⟨y, meets, fun n => chain (ap recover (sync n)) (read n)⟩
  let escape (e : Nat → Branch) : Sigma Branch fun y => Prod (Through length bits D y)
      (∀ n, Sigma Nat fun i => Not0 (Same (e n i) (y i))) :=
    let take := fun n p => ε (e n (length p))
    let ⟨y, meets, read⟩ := realize take
    ⟨y, meets, fun n => ⟨length (trace take n), fun eq => epsilon_no_fix _ (chain eq (read n))⟩⟩
  ⟨decode, embed, escape⟩

def Prefix := Prod Nat Branch
def Prefix.push (p : Prefix) (b : θ) : Prefix :=
  (p.1.succ, fun i => (nat_dec i p.1).fold (fun _ => b) (fun _ => p.2 i))

def Prefix.read (p : Prefix) (b : θ) (i : Nat) :
    Prod (E i p.1 → Same ((push p b).2 i) b) (LT i p.1 → Same ((push p b).2 i) (p.2 i)) :=
  let claim (d : Dec (E i p.1)) := let bit := d.fold (fun _ => b) (fun _ => p.2 i)
    Prod (E i p.1 → Same bit b) (LT i p.1 → Same bit (p.2 i))
  splitSum (P := claim) (fun h => ⟨fun _ => refl, fun l => abort (lt_ne l h)⟩)
    (fun f => ⟨fun h => abort (f h), fun _ => refl⟩) (nat_dec i p.1)

-- A specified extension for each dense requirement leaves enough room for every binary code.
def denseFrontier (D : Nat → Prefix → Type)
    (dense : ∀ n p, Sigma Prefix fun q => Prod (LE p.1 q.1)
      (Prod (Follows (fun r : Prefix => r.1) (fun r => r.2) q.2 p) (D n q))) :=
  let step n p b := dense n (Prefix.push p b)
  splitFrontier (fun p : Prefix => p.1) (fun p => p.2) D (0, fun _ => θ.τ) (fun n p b => (step n p b).1)
    fun n p b =>
      let ⟨⟨d,eq⟩, keep, ok⟩ := (step n p b).2
      ⟨⟨d, chain (rev (add_succ_r d p.1)) eq⟩,
       fun i l => chain (keep i ⟨l.1.succ,up l.2⟩) ((Prefix.read p b i).2 l),
       chain (keep p.1 ⟨0,refl⟩) ((Prefix.read p b p.1).1 refl), ok⟩

-- Removing any listed family leaves a pointwise copy of the whole binary space.
def cohenEscape (e : Nat → Branch) :
    SplitFamily (fun y => ∀ n, Sigma Nat fun i => Not0 (Same (e n i) (y i))) :=
  let D n (q : Prefix) := Sigma Nat fun i => Prod (LT i q.1) (Not0 (Same (e n i) (q.2 i)))
  let ⟨decode, encode, avoid⟩ := denseFrontier D fun n p =>
    let b := ε (e n p.1)
    ⟨Prefix.push p b, ⟨1,refl⟩, (fun i l => (Prefix.read p b i).2 l),
      p.1, ⟨0,refl⟩, fun h => epsilon_no_fix _ (chain h ((Prefix.read p b p.1).1 refl))⟩
  let pass {A : Branch → Type} (r : Sigma Branch fun y => Prod
      (Through (fun p : Prefix => p.1) (fun p => p.2) D y) (A y)) :=
    let miss (n : Nat) : Sigma Nat fun i => Not0 (Same (e n i) (r.1 i)) :=
      let ⟨_, ⟨i, l, ne⟩, _, keep⟩ := r.2.1 n
      ⟨i, fun h => ne (chain h (keep i l))⟩
    (miss, r.2.2)
  ⟨decode, fun x => ⟨(encode x).1, pass (encode x)⟩, fun f => ⟨(avoid f).1, pass (avoid f)⟩⟩

-- An observer confined to a set of rows misses a fresh bit in one step.
def supportEscape (J : I → Type v) (i : I) (fresh : Refutation (J i))
    (dec : ∀ j, Sum (Same j i) (Refutation (Same j i)))
    (read : (I → Branch) → θ)
    (support : ∀ x y, (∀ j, J j → ∀ k, Same (x j k) (y j k)) → Same (read x) (read y))
    (n : Nat) (p : I → Branch) :
    Sigma (I → Branch) fun q => Prod (∀ j k, LT k n → Same (q j k) (p j k))
      (Not0 (Same (read q) (q i n))) :=
  let b := ε (read p)
  let write j (d : Sum (Same j i) (Refutation (Same j i))) : Branch :=
    d.fold (fun _ => (Prefix.push (n,p j) b).2) (fun _ => p j)
  let q j := write j (dec j)
  let old j k (l : LT k n) := splitSum (P := fun d => Same (write j d k) (p j k))
    (fun _ => (Prefix.read (n,p j) b k).2 l) (fun _ => refl) (dec j)
  let fixed j (hj : J j) k := splitSum (P := fun d => Same (p j k) (write j d k))
    (fun e => abort (fresh (e.2 ▸ hj))) (fun _ => refl) (dec j)
  let hit := splitSum (P := fun d => Same (write i d n) b)
    (fun _ => (Prefix.read (n,p i) b n).1 refl) (fun f => abort (f refl)) (dec i)
  ⟨q, old, fun h => epsilon_no_fix _ (chain (support p q fixed) (chain h hit))⟩

/-! ## Capacity of a universe lift -/
def Carries (A : Type u) (B : Type v) :=
  Sigma (B → Option A) fun read => ∀ a, Sigma B fun b => Same (read b) (some a)
def Carries.identity (A : Type u) : Carries A A := ⟨some, fun a => ⟨a,refl⟩⟩
def Carries.compose (f : Carries A B) (g : Carries B C) : Carries A C :=
  let run (o : Option B) := Option.rec (motive := fun _ => Option A) none f.1 o
  ⟨fun c => run (g.1 c), fun a =>
    let ⟨b,h⟩ := f.2 a
    let ⟨c,k⟩ := g.2 b
    ⟨c, chain (ap run k) h⟩⟩
def Carries.allData (A B : Type u) :
    Equivalent (Carries A B) (∀ T : Type u, Carries T A → Carries T B) :=
  ⟨fun h _ g => Carries.compose g h, fun h => h A (Carries.identity A)⟩

-- No small family contains a copy of the predicates on its total space.
def Carries.noSmallFamily (A : Type u) (F : A → Type u) :
    Sigma (Type u) fun X => ∀ a, (i : X → F a) → (∀ x y, Eq (i x) (i y) → Eq x y) → Void :=
  let S := Sigma A F
  ⟨S → Prop, fun a i inj =>
    let code (p : S → Prop) : S := ⟨a, i p⟩
    let faithful (p q) (h : Eq (code p) (code q)) : Eq p q :=
      inj p q (Eq.rec (motive := fun (t : S) (e : Eq (code p) t) => Eq (cast (congrArg F (congrArg (fun r : S => r.1) e)) (i p)) t.2) rfl h)
    let d (s : S) := ∀ p : S → Prop, Eq (code p) s → Not (p s)
    let n : Not (d (code d)) := fun h => h d rfl h
    False.elim (n (fun p e h => n (Eq.ndrec (motive := fun f : S → Prop => f (code d)) h (faithful p d e))))⟩

def Carries.noSmallUniverse (A : Type u) : Refutation (Carries (Type u) A) :=
  fun h =>
    let unpack (o : Option (Type u)) := Option.rec (motive := fun _ => Type u) A id o
    let ⟨X,miss⟩ := Carries.noSmallFamily A (fun a => unpack (h.1 a))
    let ⟨a,hit⟩ := h.2 X
    let deny := Eq.ndrec (motive := fun B => (i : X → B) → (∀ x y, Eq (i x) (i y) → Eq x y) → Void)
      (miss a) (congrArg unpack hit.2)
    deny id (fun _ _ e => e)

def Carries.tagged (A : Type u) :=
  let B := Prod (Type u) A
  let tag : Carries A B := ⟨fun p => some p.2, fun a => ⟨⟨A,a⟩,refl⟩⟩
  let exposes : Equivalent (Carries (Type u) B) A :=
    ⟨fun h => (h.2 A).1.2, fun a => ⟨fun p => some p.1, fun X => ⟨⟨X,a⟩,refl⟩⟩⟩
  let back : Equivalent (Carries B A) (Refutation A) :=
    ⟨fun h a => Carries.noSmallUniverse A (Carries.compose (exposes.2 a) h), fun n => ⟨fun _ => none, fun p => abort (n p.2)⟩⟩
  (tag, exposes, back)

def Carries.diagonal (A : Type u) : Refutation (Carries (A → Prop) A) :=
  fun h =>
    let row (o : Option (A → Prop)) := Option.rec (motive := fun _ => A → Prop) (fun _ => False) id o
    let d := fun a => Not (row (h.1 a) a)
    let ⟨x, e⟩ := h.2 d
    let opposite : Eq (row (h.1 x) x) (d x) := congrArg (fun o => row o x) e.2
    let n : d x := fun p => cast opposite p p
    False.elim (n (cast opposite.symm n))

def Carries.noLast (A : Type u) :
    Sigma (Type u) fun B => Prod (Carries A B) (Prod (Refutation (Carries B A))
      (Prod (Carries (A → Prop) B) (Refutation (Carries (A → Prop) A)))) :=
  let B := Sum A (A → Prop)
  let old : Carries A B := ⟨fun b => b.fold some (fun _ => none), fun a => ⟨.inl a,refl⟩⟩
  let new : Carries (A → Prop) B := ⟨fun b => b.fold (fun _ => none) some, fun p => ⟨.inr p,refl⟩⟩
  ⟨B, old, fun back => Carries.diagonal A (Carries.compose new back), new, Carries.diagonal A⟩

def Carries.wrapper (A : Type u) :
    let B := (N1.ULift A : Type (max u v))
    Prod (Carries A B) (Carries B A) :=
  ⟨⟨fun x => some x.2, fun a => ⟨⟨.unit,a⟩,refl⟩⟩,
    ⟨fun a => some ⟨.unit,a⟩, fun ⟨.unit,a⟩ => ⟨a,refl⟩⟩⟩

def liftCapacity (X : Polar) :=
  (Carries.tagged X.pos, Carries.tagged X.neg)

def pi01_collapse :=
  let Laws := Type _
  let U : Laws := Type _
  let collapse (check : Nat → θ) (h : DN (N1.ULift (∀ n, Same (check n) .τ) : U)) n :=
    downward_pi01_collapse (check n) (fun deny => h (fun all => deny ⟨all.1, all.2 n⟩))
  ((PUnit.unit : (Cycle.State 1 : Laws)), collapse)

/-! ## The four pillars -/
def strict_stage_irreflexive := StageGuard_irreflexive
def Irreducibility_witness :=
  (irreducible, strict_stage_irreflexive, prime_non_degeneracy, Formula.independence)
def Decomposition_witness :=
  let Laws := Type _
  let U : Laws := Type _
  (PrimeArithmetic_witness, PolynomialReflection_witness, closure,
    (zero_ne_truth : (_ : Laws)), (all_universe_closure : (_ : U)))

def PhaseDichotomy_witness :=
  (finite_no_self_succ, add_cancel_l, finite_no_hotel, hilbert_hotel_iso, disprove_cardinal_cancellation)
def pairAt {A B : Type u} (a : A) (b : B) := (a,b)
def fourAt {A B C D : Type u} (a : A) (b : B) (c : C) (d : D) := (a,b,c,d)
def VerticalFrontier_witness :=
  fourAt (lift_witnesses, liftCapacity) pi01_collapse downward_refutation_collapse
    (polarity_escape, strict_stage_irreflexive)

def ftn_v2_4pillar_theorem :=
  (Irreducibility_witness, Decomposition_witness, PhaseDichotomy_witness, VerticalFrontier_witness)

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
  let persist : Persistent D := fun s t e => splitSum (stable s t) fun r d =>
    write t (.inr r) (lt_then_le (read s (.inr r) d) e)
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

-- Vary the ordinary interpretation as well as its presentation. Exactly
-- the earlier certificates survive, since the empty interpretation is allowed.
def Stages.unavoidable {A : Type} (t : Nat) (c : Sum A Nat) :
    Equivalent (∀ (H : A → Type) (D : Judgment A), Maximal H D → D t c)
      (Derives (fun _ => Void) t c) :=
  ⟨fun h => h _ _ (maximalIff.2 (realized _)),
   fun e H _ m => (characterize (maximalIff.1 m)).2 t c
     (splitSum (P := fun x => Derives (fun _ => Void) t x → Derives H t x)
       (fun _ => abort) (fun _ => id) c e)⟩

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

/-! ## Recovering the clock from proof histories

Even when the translation of claims is untyped, the first appearance of
a claim distinguishes certificates from ordinary assertions. -/
def Stages.Fresh (D : Judgment A) s t c := Prod (D t c) (Not0 (D s c))
def Stages.recoverOrder (p : Persistent D) (g : Grows D) s t :
    Equivalent (LT s t) (Sigma _ (Fresh D s t)) :=
  ⟨fun l => let ⟨c,h,f⟩ := g s
            ⟨c,p _ t (asLater l) c h,f⟩,
   fun ⟨c,h,f⟩ => (natCompare s t).fold id (fun e => abort (f (e.2.symm ▸ h)))
     (fun l => abort (f (p t s ⟨l.1.succ,l.2⟩ c h)))⟩

def Stages.openAtEveryStage (a : Sound H D) (n : NoSelf D) s :
    Sigma _ fun c => Prod (Truth H D c) (Not0 (D s c)) := ⟨.inr s,safe a s,n s⟩
def Stages.sameEventually (a : Sound H D) (b : Complete H D) (u : Sound H V) (v : Complete H V) c :
    Equivalent (Sigma Nat fun t => D t c) (Sigma Nat fun t => V t c) :=
  let carry {X Y} (x : Sound H X) (y : Sound H Y) (z : Complete H Y) :
      Sigma Nat (fun t => X t c) → Sigma Nat (fun t => Y t c) :=
    fun ⟨t,h⟩ => z c (splitSum (P := fun w => Truth H X w → Truth H Y w) (fun _ => id)
      (fun s _ => safe y s) c (x t c h))
  ⟨carry a u v,carry u a b⟩

def Stages.oneNewClaim {H} {D : Judgment A} (m : Maximal H D) (s : Nat) (c : Sum A Nat) :
    Equivalent (Fresh D s s.succ c) (N1.Eq _ c (.inr s)) :=
  let ⟨read,write⟩ := characterize (maximalIff.1 m)
  let locate : ∀ x, Fresh D s s.succ x → N1.Eq _ x (.inr s) :=
    splitSum (fun a h => abort (h.2 (write s (.inl a) (read s.succ _ h.1))))
      (fun r h => (split_le r s (lt_succ_le r s (read s.succ _ h.1))).fold (ap N1.Sum.inr)
        (fun l => abort (h.2 (write s (.inr r) l))))
  ⟨locate c,fun e => e.2.symm ▸ (Prod.mk (write s.succ (.inr s) ⟨0,refl⟩) (m.1.2.2 s))⟩

-- Any strictly increasing surjection of the stages is the identity.
def Stages.clockRigid (r : Nat → Nat) (onto : ∀ t, Sigma Nat fun s => E (r s) t)
    (strict : ∀ s t, LT s t → LT (r s) (r t)) : ∀ s, E (r s) s :=
  strong_ind (fun s => E (r s) s) fun s ih =>
    let ⟨k,e⟩ := onto s
    (natCompare k s).fold
      (fun l => abort (lt_ne l (chain (rev (ih k l)) e)))
      (fun h => chain (ap r (rev h)) e)
      (fun l =>
        let q : LT (r s) s := e.2 ▸ strict s k l
        abort (lt_ne (strict _ _ q) (ih (r s) q)))

def Stages.Agrees (D : Judgment A) (V : Judgment B) (r : Nat → Nat) (f : Sum A Nat → Sum B Nat) :=
  ∀ t c, Equivalent (D t c) (V (r t) (f c))
def Stages.Translation (H : A → Type) (K : B → Type) (f : Sum A Nat → Sum B Nat) :=
  Prod (∀ a, Sigma B fun b => Prod (N1.Eq _ (f (.inl a)) (.inl b)) (Equivalent (H a) (K b)))
    (∀ s, N1.Eq _ (f (.inr s)) (.inr s))

def Stages.rigidity {H : A → Type} {K : B → Type} (d : Maximal H D) (v : Maximal K V)
    (r : Nat → Nat) (onto : ∀ t, Sigma Nat fun s => E (r s) t) f :
    Equivalent (Agrees D V r f) (Prod (∀ t, E (r t) t) (Translation H K f)) :=
  let dl := maximalIff.1 d
  let vl := maximalIff.1 v
  let ⟨read,write⟩ := characterize dl
  let ⟨get,put⟩ := characterize vl
  ⟨fun h =>
    let fixed := clockRigid r onto fun s t l =>
      let ⟨c,p,n⟩ := (recoverOrder d.1.2.1 dl.2.2.2 s t).1 l
      (recoverOrder v.1.2.1 vl.2.2.2 _ _).2 ⟨f c,(h t c).1 p,fun x => n ((h s c).2 x)⟩
    let atT : Agrees D V id f := fun t c => Eq.ndrec (motive := fun z => Equivalent (D t c) (V z (f c))) (h t c) (fixed t).2
    let atom a (x : Sum B Nat) (eq : ∀ t, Equivalent (D t (.inl a)) (V t x)) :
        Sigma B fun b => Prod (N1.Eq _ x (.inl b)) (Equivalent (H a) (K b)) :=
      splitSum (P := fun y => (∀ t, Equivalent (D t (.inl a)) (V t y)) →
          Sigma B fun b => Prod (N1.Eq _ y (.inl b)) (Equivalent (H a) (K b)))
        (fun b w => ⟨b,refl,fun p => get 0 _ ((w 0).1 (write 0 _ p)),
          fun p => read 0 _ ((w 0).2 (put 0 _ p))⟩)
        (fun s w => abort (v.1.2.2 s ((w s).1 (write s (.inl a)
          (read s.succ _ ((w s.succ).2 (put s.succ (.inr s) ⟨0,refl⟩))))))) x eq
    ⟨fixed,fun a => atom a _ (fun t => atT t (.inl a)), fun s =>
      (oneNewClaim v s _).1 ⟨(atT s.succ _).1 (write _ (.inr s) ⟨0,refl⟩),
        fun x => d.1.2.2 s ((atT s _).2 x)⟩⟩,
   fun ⟨fixed,atoms,cert⟩ t c =>
    let same : ∀ x, Equivalent (Derives H t x) (Derives K t (f x)) :=
      splitSum (fun a => let ⟨_,e,h⟩ := atoms a
                         e.2.symm ▸ h)
        (fun s => (cert s).2.symm ▸ (Prod.mk (id (alpha := LT s t)) id))
    Eq.ndrec (motive := fun z => Equivalent (D t c) (V z (f c))) (Prod.mk (fun x => put t _ ((same c).1 (read t c x)))
      (fun x => write t c ((same c).2 (get t (f c) x)))) (fixed t).2.symm⟩

/-! ## Arithmetic proofs at each stage -/
def Omega.Claim := Sigma Nat fun n => Prod (Form n) (Nat → Nat)
def Omega.interpret (x : Claim) := Holds x.1 x.2.1 x.2.2
def Omega.atTime (D : Stages.Judgment Claim) (t : Nat) : Judgment := fun n a r => D t (.inl ⟨n,a,r⟩)

-- Rule closure suffices in place of assuming completeness for ordinary claims.
def Omega.stageMaximal {D} (adm : Stages.Admissible interpret D) (growth : Stages.Grows D)
    (rules : ∀ t, Closed (atTime D t)) : Stages.Maximal interpret D :=
  let read := Stages.upperBound adm
  let write (t : Nat) (x : Claim) : interpret x → D t (.inl x) :=
    complete (rules t) x.1 x.2.1 x.2.2
  let stable : Stages.Stable D := fun s t x d => write t x (read s (.inl x) d)
  Stages.maximalIff.2 (Stages.meets ⟨read, fun t => splitSum (write t)
    (fun s => (Stages.clock adm.2.1 adm.2.2 stable growth s t).2)⟩)

def Omega.rulesOfExact {J} (read : Included J Holds) (write : Included Holds J) : Closed J :=
  ⟨fun l r h => write 0 l r (soundRules.1 l r h),fun k =>
   let ⟨literal,both,either,all,one⟩ := soundRules.2 k
   ⟨fun l r h => write k.succ _ r (literal l r h),
    fun a b r x y => write k.succ _ r (both a b r (read k a r x) (read k b r y)),
    fun a b r h => write k.succ _ r (either a b r
      (h.fold (fun x => .inl (read k a r x)) (fun y => .inr (read k b r y)))),
    fun a r h => write k.succ _ r (all a r (fun i => read k a _ (h i))),
    fun a r i h => write k.succ _ r (one a r i (read k a _ h))⟩⟩

def Omega.stageIff (D : Stages.Judgment Claim) :
    Equivalent (Stages.Maximal interpret D)
      (Prod (Stages.Admissible interpret D) (Prod (Stages.Grows D) (∀ t, Closed (atTime D t)))) :=
  ⟨fun m =>
    let req := Stages.maximalIff.1 m
    let ⟨read,write⟩ := Stages.characterize req
    ⟨m.1,req.2.2.2,fun t => rulesOfExact
      (fun n a r => read t (.inl ⟨n,a,r⟩))
      (fun n a r => write t (.inl ⟨n,a,r⟩))⟩,
   fun ⟨adm,growth,rules⟩ => stageMaximal adm growth rules⟩

/-! ## Exactly which stage laws force the judgment?

Each switch is a phase, τ selecting a law and π omitting it. The first
six are the requirements above. We also allow eventual certification,
unbounded change and inclusion of every admissible rival. -/
def Stages.On (s : θ) := N1.Eq θ s .τ
def Stages.Basis a b p n g k z :=
  Prod (On a) (Prod (On p) (Prod (On n) (Sum (On z) (Prod (On b) (Prod (On g) (On k))))))

def Stages.Determines (H : A → Type) a b p n g k l e z :=
  ∀ D : Judgment A, (On a → Sound H D) → (On b → Complete H D) →
    (On p → Persistent D) → (On n → NoSelf D) → (On g → Grows D) → (On k → Stable D) →
    (On l → ∀ s, Sigma Nat fun t => Prod (LT s t) (D t (.inr s))) →
    (On e → ∀ s, Sigma Nat fun t => Prod (LT s t) (Sigma (Sum A Nat) fun c => Prod (D t c) (Not0 (D s c)))) →
    (On z → ∀ E, Admissible H E → Included E D) → Same D (Derives H)

def Stages.sufficient (h : Basis a b p n g k z) : Determines H a b p n g k l e z :=
  fun D sound complete persist noSelf grows stable _ _ sat =>
    let adm : Admissible H D := ⟨sound h.1, persist h.2.1, noSelf h.2.2.1⟩
    h.2.2.2.fold (fun s => ⟨upperBound adm, sat s _ (realized H).1⟩)
      (fun q => characterize ⟨adm, complete q.1, stable q.2.2, grows q.2.1⟩)

def Stages.table (P : Nat → A → Type) (R : Nat → Nat → Type) : Judgment A :=
  fun t => splitSum (P t) (fun s => R s t)

def Stages.tableSound {P : Nat → A → Type} (R) (h : ∀ t a, P t a → H a) : Sound H (table P R) :=
  fun t => splitSum (h t) (fun s _ x deny d => deny (h s x d))
def Stages.tableFull {P : Nat → A → Type} (h : ∀ a, H a → Sigma Nat fun t => P t a)
    (r : ∀ s, Sigma Nat fun t => R s t) : Complete H (table P R) :=
  splitSum h (fun s _ => r s)
def Stages.saturate (h : Included (Derives H) D) E (a : Admissible H E) : Included E D :=
  fun t c x => h t c (upperBound a t c x)
def Stages.advance {D : Judgment A} (x : Grows D) (s : Nat) : Sigma Nat (fun t => Prod (LT s t) (Sigma _ fun c => Prod (D t c) (Not0 (D s c)))) :=
  ⟨s.succ, ⟨0, refl⟩, x s⟩
def Stages.mono (l : LE s t) (v : LT r s) : LT r t :=
  lt_then_le v l
def Stages.demand (x : θ) (h : Not0 (On x) → Void) : On x :=
  tau_of_not_pi x (fun e => h (fun f => tau_ne_pi (chain (rev f) e)))

-- Both a true and a false atom are needed to test the two directions.
def Stages.necessary {H : A → Type} {x y : A} (yes : H x) (no : Not0 (H y))
    (det : Determines H a b p n g k l e z) : Basis a b p n g k z :=
  let gap (s : Nat) : LT s s.succ := ⟨0, refl⟩
  let certify s : Sigma Nat fun t => Prod (LT s t) (LT s t) := ⟨_, gap s, gap s⟩
  let full s : Sigma Nat fun t => LT s t := ⟨_, gap s⟩
  let change (P : A → Type) : Grows (Derives P) := (realized P).2.2.2
  -- Admit every atom, including the false one.
  let sound := demand a fun off =>
    let all := fun _ : A => N1.Unit
    let h := det (Derives all) (fun u => abort (off u))
      (fun _ => tableFull (fun _ _ => ⟨0,tick⟩) full)
      (fun _ => (realized all).1.2.1) (fun _ => StageGuard_irreflexive)
      (fun _ => change all) (fun _ _ _ _ => id) (fun _ => certify) (fun _ => advance (change all))
      (fun _ => saturate (fun _ => splitSum (fun _ _ => tick) (fun _ => id)))
    no (h.1 0 (.inl y) tick)
  -- Admit certificates at every stage except the one they name.
  let persist := demand p fun off =>
    let D := table (fun _ => H) (fun s t => Not0 (E s t))
    let grow : Grows D := fun s => ⟨.inr s, lt_ne (gap s), fun f => f refl⟩
    let h := det D (fun _ => tableSound _ (fun _ _ => id))
      (fun _ => tableFull (fun _ d => ⟨0,d⟩) (fun s => ⟨_, lt_ne (gap s)⟩))
      (fun u => abort (off u)) (fun _ _ f => f refl) (fun _ => grow) (fun _ _ _ _ => id)
      (fun _ s => ⟨_, gap s, lt_ne (gap s)⟩) (fun _ => advance grow)
      (fun _ => saturate (fun _ => splitSum (fun _ => id) (fun _ => lt_ne)))
    clash (h.1 0 (.inr 1) (fun q => clash q.2)).2.2
  -- Admit each certificate one step early.
  let self := demand n fun off =>
    let D := table (fun _ => H) LE
    let grow : Grows D := fun s => ⟨.inr s.succ, ⟨0,refl⟩, fun r => StageGuard_irreflexive s
      ⟨r.1,chain (rev (add_succ_r r.1 s)) r.2⟩⟩
    let h := det D (fun _ => tableSound _ (fun _ _ => id))
      (fun _ => tableFull (fun _ d => ⟨0,d⟩) (fun s => ⟨s,0,refl⟩))
      (fun _ _ _ r => splitSum (fun _ => id) (fun _ q =>
        ⟨add r.1 q.1, chain (add_assoc _ _ _) (chain (ap (add r.1) q.2) r.2)⟩))
      (fun u => abort (off u)) (fun _ => grow) (fun _ _ _ _ => id)
      (fun _ s => ⟨_, gap s, 1, refl⟩) (fun _ => advance grow)
      (fun _ => saturate (fun _ => splitSum (fun _ => id) (fun _ r => ⟨r.1.succ,r.2⟩)))
    StageGuard_irreflexive 0 (h.1 0 (.inr 0) ⟨0,refl⟩)
  let rest (offZ : Not0 (On z)) :=
    -- Reject every atom, including the true one.
    let complete := demand b fun off =>
      let none := fun _ : A => Void
      let h := det (Derives none) (fun _ => tableSound _ (fun _ _ => abort)) (fun u => abort (off u))
        (fun _ => (realized none).1.2.1) (fun _ => StageGuard_irreflexive)
        (fun _ => change none) (fun _ _ _ _ => id) (fun _ => certify) (fun _ => advance (change none))
        (fun u => abort (offZ u))
      h.2 0 (.inl x) yes
    -- Delay certificates one extra step. Every stage still has a later extension.
    let late s t := LT (Nat.succ s) t
    let delay s : Sigma Nat fun t => late s t := ⟨_, gap s.succ⟩
    let later s : Sigma Nat fun t => Prod (LT s t) (late s t) := ⟨_, ⟨1,refl⟩, gap s.succ⟩
    let deny s (v : late s s) := StageGuard_irreflexive s ⟨v.1.succ,
      chain (up (rev (add_succ_r v.1 s))) v.2⟩
    let grows := demand g fun off =>
      let h := det (table (fun _ => H) late) (fun _ => tableSound _ (fun _ _ => id))
        (fun _ => tableFull (fun _ d => ⟨0,d⟩) delay)
        (fun _ _ _ r => splitSum (fun _ => id) (fun _ => mono r))
        (fun _ => deny) (fun u => abort (off u)) (fun _ _ _ _ => id) (fun _ => later)
        (fun _ s => ⟨_, (later s).2.1, .inr s, gap s.succ, deny s⟩) (fun u => abort (offZ u))
      StageGuard_irreflexive 1 (h.2 1 (.inr 0) (gap 0))
    -- Fill the first missing step with a newly admitted true atom.
    let stable := demand k fun off =>
      let D := table (fun t a => Prod (LT 0 t) (H a)) late
      let grow : Grows D := ind ⟨.inl x, ⟨gap 0,yes⟩,fun d => StageGuard_irreflexive 0 d.1⟩
        (fun s _ => ⟨.inr s,gap s.succ,StageGuard_irreflexive s.succ⟩)
      let h := det D (fun _ => tableSound _ (fun _ _ d => d.2))
        (fun _ => tableFull (fun _ d => ⟨1,gap 0,d⟩) delay)
        (fun _ _ _ r => splitSum (fun _ d => ⟨mono r d.1,d.2⟩) (fun _ => mono r))
        (fun _ => deny) (fun _ => grow) (fun u => abort (off u)) (fun _ => later)
        (fun _ => advance grow) (fun u => abort (offZ u))
      StageGuard_irreflexive 0 (h.2 0 (.inl x) yes).1
    (complete,grows,stable)
  ⟨sound,persist,self,
    θ.cases (P := fun s => N1.Eq θ z s → Sum (On z) (Prod (On b) (Prod (On g) (On k))))
      (fun e => .inl e) (fun e => .inr (rest (fun u => tau_ne_pi (chain (rev u) e)))) z refl⟩

def Stages.exactBasis {H : A → Type} {x y : A} (yes : H x) (no : Not0 (H y))
    (a b p n g k l e z : θ) : Equivalent (Determines H a b p n g k l e z) (Basis a b p n g k z) :=
  ⟨necessary yes no, sufficient⟩

def Stages.uniformBasis (a b p n g k l e z : θ) :
    Equivalent (∀ {A : Type} (H : A → Type), Determines H a b p n g k l e z) (Basis a b p n g k z) :=
  let H (s : θ) := s.choose N1.Unit Void
  ⟨fun all => necessary (H := H) (x := .τ) (y := .π) tick id (all H), fun h _ _ => sufficient h⟩

/-! ## Recovering primitive moves from persistent observations -/
def Transport.Paths {X : Type u} (R : X → X → Type u) (x : X) : Nat → X → Type u :=
  ind (Same x) fun _ prev z => Sigma _ fun y => Prod (prev y) (R y z)
def Transport.Reach {X : Type u} (R : X → X → Type u) (x y : X) := Sigma Nat fun n => Paths R x n y
def Transport.here : Reach R x x := ⟨0, .refl⟩
def Transport.step (p : Reach R x y) (e : R y z) : Reach R x z := ⟨p.1.succ, y, p.2, e⟩
def Transport.walk {X : Type u} {R : X → X → Type u} {x : X} (P : X → Type v) (start : P x)
    (next : ∀ a b, Reach R x a → R a b → P a → P b) {y} (p : Reach R x y) : P y :=
  N1.nat_ind (fun n => ∀ z, Paths R x n z → P z) p.1 (fun _ e => e.2 ▸ start)
    (fun n ih z ⟨a, path, r⟩ => next a z ⟨n, path⟩ r (ih a path)) y p.2
def Transport.join (p : Reach R x y) (q : Reach R y z) : Reach R x z :=
  walk (Reach R x) p (fun _ _ _ e h => step h e) q

-- Only soundness and persistence are required of rival observers.
def Transport.Observer (X : Type u) := (X → Type u) → X → Type u
def Transport.Valid {X : Type u} (R : X → X → Type u) (D : Observer X) :=
  Prod (∀ P x, D P x → P x) (∀ P x y, R x y → D P x → D P y)
def Transport.Includes (D E : Observer X) := ∀ P x, E P x → D P x
def Transport.Maximal R (D : Observer X) :=
  Prod (Valid R D) (∀ E, Valid R E → Includes E D → Includes D E)
def Transport.guarantee {X : Type u} (R : X → X → Type u) : Observer X := fun P x => ∀ y, Reach R x y → P y
def Transport.bound (h : Valid R D) : Includes (guarantee R) D := fun P _ d y p =>
  h.1 P y (walk (D P) d (fun a b _ => h.2 P a b) p)
def Transport.realized {X : Type u} (R : X → X → Type u) : Maximal R (guarantee R) :=
  ⟨⟨fun _ x h => h x here, fun _ _ _ e h z p => h z (join (step here e) p)⟩,
   fun _ v _ => bound v⟩
def Transport.characterize (h : Maximal R D) P x : Equivalent (D P x) (guarantee R P x) :=
  ⟨bound h.1 P x, h.2 _ (realized R).1 (bound h.1) P x⟩
def Transport.Below (D : Observer X) (x y : X) := ∀ P, D P x → D P y
def Transport.recover (h : Maximal R D) x y : Equivalent (Below D x y) (Reach R x y) :=
  ⟨fun le => h.1.1 _ y (le (Reach R x) ((characterize h _ x).2 (fun _ => id))),
   fun p P d => walk (D P) d (fun a b _ => h.1.2 P a b) p⟩
def Transport.fresh (h : Maximal R D) x y :
    Equivalent (Sigma _ fun P => Prod (D P y) (Refutation (D P x))) (Refutation (Reach R y x)) :=
  ⟨fun ⟨P,d,n⟩ p => n ((recover h y x).2 p P d),
   fun deny => ⟨Reach R y, (characterize h _ y).2 (fun _ => id), fun d => deny (h.1.1 _ x d)⟩⟩

-- A direct move is compulsory precisely when there is no intermediate state.
def Transport.Presents {X : Type u} (R S : X → X → Type u) :=
  ∀ x y, Equivalent (Reach R x y) (Reach S x y)
def Transport.sameGuarantees {X : Type u} {R S : X → X → Type u} {D F : Observer X}
    (d : Maximal R D) (e : Maximal S F) :
    Equivalent (Prod (Includes D F) (Includes F D)) (Presents R S) :=
  let path {R S : X → X → Type u} {D F} (a : Maximal R D) (b : Maximal S F) (f : Includes D F) (g : Includes F D)
      x y (p : Reach R x y) := (recover b x y).1 fun P h => g P y ((recover a x y).2 p P (f P x h))
  ⟨fun h x y => ⟨path d e h.1 h.2 x y, path e d h.2 h.1 x y⟩, fun p =>
    ⟨fun P x h => (characterize d P x).2 fun y r => bound e.1 P x h y ((p x y).1 r),
     fun P x h => (characterize e P x).2 fun y r => bound d.1 P x h y ((p x y).2 r)⟩⟩

def Transport.Cover {X : Type u} (R : X → X → Type u) (x y : X) := Prod (Reach R x y) (Prod (Refutation (Same x y))
  (∀ z, Reach R x z → Reach R z y → Sum (Same z x) (Same z y)))
def Transport.forced (c : Cover R x y) (same : Presents R S) : S x y :=
  walk (fun z => Same z y → S x y) (fun e => abort (c.2.1 e))
    (fun a _ p e ih t =>
      let q : Reach S a y := t.2 ▸ step here e
      (c.2.2 a ((same x a).2 p) ((same a y).2 q)).fold (fun l => l.2 ▸ t.2 ▸ e) ih)
    ((same x y).1 c.1) .refl
def Transport.replace (edges : ∀ a b, R a b → Reach S a b) (p : Reach R x y) : Reach S x y :=
  walk (Reach S x) here (fun a b _ e h => join h (edges a b e)) p
def Transport.forcedIff {X : Type u} (R : X → X → Type u)
    (dec : ∀ a b : X, Sum (Same a b) (Refutation (Same a b))) (x y : X) :
    Equivalent (∀ S, Presents R S → S x y) (Cover R x y) :=
  let drop (a b : X) := Prod (Reach R a b) (Same a x → Same b y → Void)
  let blocked (force : ∀ S, Presents R S → S x y) (detour : Reach drop x y) :=
    let write a b (e : R a b) : Reach drop a b :=
      (dec a x).fold (fun l => (dec b y).fold (fun r => l.2.symm ▸ r.2.symm ▸ detour)
        (fun n => step here ⟨step here e, fun _ => n⟩))
        (fun n => step here ⟨step here e, fun p _ => n p⟩)
    (force drop (fun _ _ => ⟨replace write, replace (R := drop) (fun _ _ e => e.1)⟩)).2 .refl .refl
  ⟨fun force => ⟨step here (force R (fun _ _ => ⟨id,id⟩)), fun e => blocked force (e.2 ▸ here),
    fun z p q => (dec z x).fold .inl fun nx => (dec z y).fold .inr fun ny =>
      abort (blocked force (step (step here ⟨p, fun _ => ny⟩) ⟨q, fun a _ => nx a⟩))⟩,
   fun c _ => forced c⟩

-- On a strict chain the least presentation consists of exactly the single ticks.
def Transport.Tick (a b : Nat) := E a.succ b
def Transport.ticks x y : Equivalent (Reach Tick x y) (LE x y) :=
  ⟨walk (LE x) ⟨0, .refl⟩ (fun _ _ _ e h => ⟨h.1.succ, chain (up h.2) e⟩),
   fun ⟨k, e⟩ => e.2 ▸ N1.nat_ind (fun n => Reach Tick x (add n x)) k here
     (fun _ p => step p .refl)⟩
def Transport.single (x : Nat) : Cover Tick x x.succ :=
  ⟨step here .refl, fun e => finite_no_self_succ x (rev e), fun z p q =>
    (split_le x z ((ticks _ _).1 p)).fold (fun e => .inl (rev e)) fun l =>
      (split_le z x.succ ((ticks _ _).1 q)).fold .inr fun r =>
        let k := lt_succ_le z x r
        abort (lt_ne ⟨add k.1 l.1, chain (up (add_assoc _ _ _))
          (chain (rev (add_succ_r _ _)) (chain (ap (add k.1) l.2) k.2))⟩ (refl (a := x)))⟩
def Transport.Minimal (R : X → X → Type u) :=
  ∀ S, Presents R S → (∀ x y, S x y → R x y) → ∀ x y, R x y → S x y
def Transport.clock (R : Nat → Nat → Type) (order : ∀ x y, Equivalent (Reach R x y) (LE x y)) :
    Equivalent (Minimal R) (∀ x y, Equivalent (R x y) (Tick x y)) :=
  let same : Presents Tick R := fun x y =>
    ⟨fun p => (order x y).2 ((ticks x y).1 p), fun p => (ticks x y).2 ((order x y).1 p)⟩
  let need {S} (p : Presents Tick S) x y (e : Tick x y) : S x y :=
    e.2 ▸ forced (single x) p
  ⟨fun m x y => ⟨m Tick (fun a b => swap (same a b)) (need same) x y, need same x y⟩,
   fun h _ p _ x y r => need (fun a b => ⟨fun q => (p a b).1 ((same a b).1 q),
     fun q => (same a b).2 ((p a b).2 q)⟩) x y ((h x y).1 r)⟩

-- Expanding by one, invariance under adjoining a positive factor and one
-- failed comparison between positive sizes determine the entire order.
def Transport.FiniteLaws (R : Nat → Nat → Type) :=
  Prod (∀ n, Reach R n n.succ) (Prod
    (∀ (c a b : Nat), Equivalent (Reach R a b) (Reach R (mul a c.succ) (mul b c.succ)))
    (Sigma Nat fun u => Sigma Nat fun v => Not0 (Reach R u.succ v.succ)))

-- If k+1 reaches k then every n reaches k. For n ≥ k scale the move
-- by n+1, expand (n+1)k to n(k+1), and cancel the common factor k+1.
def Transport.finiteOrder (h : FiniteLaws R) a b : Equivalent (Reach R a b) (LE a b) :=
  let ⟨expand, scale, _u, v, deny⟩ := h
  let mono {x y} (l : LE x y) := replace (R := Tick)
    (fun i _ e => e.2 ▸ expand i) ((ticks x y).2 l)
  let collapse k (back : Reach R (Nat.succ k) k) : Void :=
    let shrink (n : Nat) (l : LE k n) : Reach R n.succ n :=
      let p := (scale n k.succ k).1 back
      let q : Reach R (mul n.succ k.succ) (mul n.succ k) :=
        (mul_comm k n.succ).2 ▸ (mul_comm k.succ n.succ).2 ▸ p
      let gap : LE (mul n.succ k) (mul n k.succ) := ⟨l.1,
        chain (rev (add_assoc l.1 k (mul n k))) (chain
          (ap (fun z => add z (mul n k)) l.2) (rev (mul_succ_r n k)))⟩
      (scale k _ _).2 (join q (mono gap))
    let all : ∀ n, Reach R n k :=
      ind (mono ⟨k, add_zero_r k⟩) fun n ih => (natCompare k n).fold
        (fun l => join (shrink n ⟨l.1.succ, l.2⟩) ih)
        (fun e => join (shrink n ⟨0, e⟩) ih) (fun l => mono (asLater l))
    let le : LE k (mul v.succ k.succ) := ⟨(mul v k.succ).succ, up (add_comm _ _)⟩
    deny ((scale k _ _).2 (join (all _) (mono le)))
  ⟨fun p => (natCompare a b).fold (fun l => ⟨l.1.succ, l.2⟩) (fun e => ⟨0,e⟩)
    (fun l => abort (collapse b (join (mono (asLater l)) p))), mono⟩
def Transport.forcedTicks (h : FiniteLaws R) := clock R (finiteOrder h)

def Transport.finiteIff (R : Nat → Nat → Type) :
    Equivalent (FiniteLaws R) (∀ a b, Equivalent (Reach R a b) (LE a b)) :=
  let scale (c : Nat) {x y} (l : LE x y) : LE (mul x c.succ) (mul y c.succ) :=
    ⟨mul l.1 c.succ, chain (rev (mul_dist_l _ _ _)) (ap (fun z => mul z c.succ) l.2)⟩
  let cancel (c a b : Nat) (p : LE (mul a c.succ) (mul b c.succ)) : LE a b :=
    (natCompare a b).fold (fun l => ⟨l.1.succ, l.2⟩) (fun e => ⟨0,e⟩) fun l =>
      let q := scale c (asLater l)
      let g := add p.1 q.1
      let r := chain (add_assoc _ _ _) (chain (ap (add p.1) q.2) p.2)
      abort (lt_ne ⟨add g c, chain (up (add_assoc g c _)) (chain (rev (add_succ_r g _)) r)⟩
        (refl (a := mul b c.succ)))
  ⟨finiteOrder, fun h => ⟨fun n => (h n _).2 ⟨1, .refl⟩,
    fun c a b => ⟨fun p => (h _ _).2 (scale c ((h _ _).1 p)),
      fun p => (h _ _).2 (cancel c a b ((h _ _).1 p))⟩,
    1, 0, fun p => StageGuard_irreflexive 1
      (let l := (h _ _).1 p
       ⟨l.1, chain (rev (add_succ_r l.1 _)) l.2⟩)⟩⟩

/-! ## Recovering strict advance from capacity, duality and duration -/
-- The stages of predicate capacity can be recovered without timestamps.
def Carries.move (A B : Type u) : Type (u+1) := Prod (Cycle.State 1 : Type (u+1)) (Carries A B)
def Carries.observe {D : Transport.Observer (Type u)} (m : Transport.Maximal move D) (A B : Type u) :
    Equivalent (Transport.Below D A B) (Carries A B) :=
  ⟨fun h => Transport.walk (Carries A) (identity A) (fun _ _ _ k p => compose p k.2)
      ((Transport.recover m A B).1 h),
   fun p => (Transport.recover m A B).2 (Transport.step Transport.here ⟨.unit,p⟩)⟩
def Carries.test {D : Transport.Observer (Type u)} (m : Transport.Maximal move D) (T A : Type u) :
    Equivalent (D (move T) A) (Carries T A) :=
  ⟨fun p => (m.1.1 _ _ p).2, fun h => (Transport.characterize m _ _).2 fun _ r =>
    ⟨.unit, compose h ((observe m _ _).1 ((Transport.recover m _ _).2 r))⟩⟩

def Carries.tower (A : Type u) := nno_rec (Type u) A (fun X => (noLast X).1)
def Carries.predicateClock {D : Transport.Observer (Type u)} (m : Transport.Maximal move D) (A : Type u) (s t : Nat) :
    Equivalent (D (move (tower A s → Prop)) (tower A t)) (LT s t) :=
  let F := tower A
  let keep i j (le : LE i j) : Transport.Below D (F i) (F j) :=
    Transport.walk (R := Transport.Tick) (fun k => Transport.Below D (F i) (F k)) (fun _ => id)
      (fun k _ _ e p => e.2 ▸ fun P h => (observe m _ _).2 (noLast (F k)).2.1 P (p P h))
      ((Transport.ticks i j).2 le)
  let deny h := (noLast (F s)).2.2.2.2 ((test m _ _).1 h)
  ⟨fun d => (natCompare s t).fold id (fun e => abort (deny (e.2.symm ▸ d)))
    (fun l => abort (deny (keep t s ⟨l.1.succ, l.2⟩ _ d))),
   fun l => keep s.succ t (asLater l) _ ((test m _ _).2 (noLast (F s)).2.2.2.1)⟩

-- Two independent ways to measure the same strict advance.
def Carries.timing {D : Transport.Observer (Type u)} (m : Transport.Maximal move D)
    {E : Stages.Judgment B} (h : Stages.Maximal H E) (A : Type u) (s t : Nat) :
    Equivalent (D (move (tower A s → Prop)) (tower A t)) (E t (.inr s)) :=
  let a := predicateClock m A s t
  let b := Stages.characterize (Stages.maximalIff.1 h)
  ⟨fun p => b.2 t (.inr s) (a.1 p), fun q => a.2 (b.1 t (.inr s) q)⟩

-- Any clock gaining one tick per step records duration faithfully.
def advance {A : Type u} (step : A → A) (x : A) := nno_rec A x step
def durationFaithful {A} (step : A → A) (height : A → Nat)
    (tickLaw : ∀ x, E (height (step x)) (height x).succ) (x : A) (a b : Nat) :
    Equivalent (Same (advance step x a) (advance step x b)) (E a b) :=
  let elapsed : ∀ n, E (height (advance step x n)) (add (height x) n) :=
    ind (rev (add_zero_r _)) (fun n ih =>
      chain (tickLaw _) (chain (up ih) (rev (add_succ_r _ n))))
  ⟨fun eq => add_cancel_l (height x) a b (chain (rev (elapsed a)) (chain (ap height eq) (elapsed b))),
   ap (advance step x)⟩

def primeDuration {A} (step : A → A) (height : A → Nat)
    (tickLaw : ∀ x, E (height (step x)) (height x).succ) (x : A) (k : Nat) (pos : nonzero k) :
    Sigma Factors fun xs =>
      Prod (Same (advance step x (product xs)) (advance step x k))
        (∀ ys, Same (advance step x (product ys)) (advance step x k) → SameMultiset xs ys) :=
  let faithful n := durationFaithful step height tickLaw x n k
  let ⟨xs,h⟩ := factor_nonzero k pos
  ⟨xs, (faithful _).2 h, fun ys e => fta_uniqueness xs ys (chain h (rev ((faithful _).1 e)))⟩
def polynomialTime {A} (step : A → A) (x : A) (i j) (e : Expr i) (f : Expr j)
    (h : Same (norm i e) (norm j f)) (rho : Nat → Nat) :=
  ap (advance step x) (semiring_reflection i j e f h rho)

def durationUnique {s t} : Unique (LT s t)
  | ⟨a, .unit, h⟩, ⟨b, .unit, k⟩ =>
    let e := add_cancel_l s a b (chain (add_comm s a) (chain (succ_inj_sym _ _ ⟨.unit,h.trans k.symm⟩) (add_comm b s)))
    N1.eq_ind Nat a (fun n _ => ∀ w : Eq (add n s).succ t, Same (⟨a,.unit,h⟩ : LT s t) ⟨n,.unit,w⟩) (fun _ => .refl) b e k

def PolarIso X Y := Sigma (Hom X Y) fun f => Sigma (Hom Y X) fun g =>
  Prod (Parallel (compose f g) (identity X)) (Parallel (compose g f) (identity Y))

def dualGate {G : Type u} (single : Unique G) (p : G) (X : (Polar : Type (u+1))) :
    PolarIso (dual (tensor (evidence G) X)) (tensor (evidence G) (dual X)) :=
  let read {A : Type u} : Sum (Refutation G) A → Prod G A :=
    splitSum (fun deny => abort (deny p)) (fun a => (p,a))
  let write {A : Type u} (q : Prod G A) : Sum (Refutation G) A := .inr q.2
  let back {A : Type u} : ∀ q : Sum (Refutation G) A, Same (write (read q)) q :=
    splitSum (fun deny => abort (deny p)) (fun _ => .refl)
  let forth {A : Type u} (q : Prod G A) : Same (read (write q)) q :=
    ap (fun g => (g, q.2)) (single p q.1)
  ⟨morphism read read, morphism write write, ⟨back, forth⟩, ⟨forth, back⟩⟩

def liftedUnique {s t} : Unique (N1.ULift (LT s t) : Type u)
  | ⟨.unit,h⟩, ⟨.unit,k⟩ => ap N1.ULift.up (durationUnique h k)

def dualLaterIff s t X :
    Equivalent (PolarIso (dual (StageGuard s t X)) (StageGuard s t (dual X))) (StageLT s t) :=
  let fail (m : Hom (dual (StageGuard s t X)) (StageGuard s t (dual X))) (e : LE t s) : Void :=
    let deny (l : LT s t) : Void :=
      let h := chain (add_assoc l.1.succ e.1 t) (chain (ap (add l.1.succ) e.2) l.2)
      StageGuard_irreflexive t ⟨add l.1 e.1,h⟩
    deny (m.1 (.inl (fun p => deny p.2))).1.2
  ⟨fun i => (natCompare s t).fold id (fun e => abort (fail i.1 ⟨0,rev e⟩))
      (fun l => abort (fail i.1 ⟨l.1.succ,l.2⟩)),
   fun p => dualGate liftedUnique (N1.ULift.up p) X⟩

def Stages.guardedDuality (h : Requirements H D) s t X :
    Equivalent (PolarIso (dual (StageGuard s t X)) (StageGuard s t (dual X))) (D t (.inr s)) :=
  let gate := dualLaterIff s t X
  let claim := characterize h
  ⟨fun i => claim.2 t _ (gate.1 i), fun d => gate.2 (claim.1 t (.inr s) d)⟩

-- Every admitted reflection is dated by one and only one multiset of primes.
def Stages.primeEdge (h : Requirements H D) s t :
    Equivalent (D t (.inr s)) (Sigma Factors fun xs => Prod (E (add s (product xs)) t)
      (∀ ys, E (add s (product ys)) t → SameMultiset xs ys)) :=
  let law := characterize h
  ⟨fun d =>
    let ⟨k,e⟩ := law.1 t (.inr s) d
    let ⟨xs,rep⟩ := fta_existence k
    let hit := chain (ap (add s) rep) (chain (add_comm s k.succ) e)
    ⟨xs,hit,fun ys y => fta_uniqueness xs ys (add_cancel_l s _ _ (chain hit (rev y)))⟩,
   fun ⟨xs,hit,_⟩ =>
    let gap : ∀ n, nonzero n → E (add s n) t → LT s t := fun
      | 0,nz,_ => abort (nz .refl)
      | .succ k,_,e => ⟨k,chain (add_comm k.succ s) e⟩
    law.2 t (.inr s) (gap _ ((primes_complete _).1 ⟨xs,.refl⟩) hit)⟩

def dualTensorObstruction (i : PolarIso (dual (tensor top top)) (tensor bottom bottom)) : Void :=
  let l := i.1.2.1 left
  let r := i.1.2.1 right
  let unit : Unique N1.Unit := Cycle.single (Cycle.single .refl)
  let same := N1.PropLift.mk (congrArg2 Prod.mk (unit l.1 r.1).2 (unit l.2 r.2).2)
  let back := i.2.2.2.2
  points_distinct (chain (rev (back left)) (chain (ap i.2.1.2.1 same) (back right)))

def time_laws := (@durationFaithful, @primeDuration, @polynomialTime, dualLaterIff,
  @Stages.guardedDuality, @Stages.primeEdge, dualTensorObstruction)

/-! ## Numbers as actions

Composition adds the durations. Repeating a whole block multiplies them.
The counter distinguishes any two durations, even when a particular
transition is periodic. -/
def advance.chain {A : Type u} (s : A → A) (x : A) (m n : Nat) :
    Same (advance s x (add m n)) (advance s (advance s x n) m) :=
  ind (motive := fun j => Same (advance s x (add j n)) (advance s (advance s x n) j))
    refl (fun _ => ap s) m

def advance.blocks {A : Type u} (s : A → A) (x : A) (m n : Nat) :
    Same (advance s x (mul m n)) (advance (fun a => advance s a n) x m) :=
  ind (motive := fun j => Same (advance s x (mul j n)) (advance (fun a => advance s a n) x j))
    refl (fun j h => N1.chain (advance.chain s x n (mul j n)) (ap (fun a => advance s a n) h)) m

def Hurwitz.act (q : Hurwitz) {A : Type u} (s : A → A) (x : A) := advance s x q.norm
def Hurwitz.action_product (p q : Hurwitz) {A : Type u} (s : A → A) (x : A) :
    Same ((p.times q).act s x) (p.act (q.act s) x) :=
  chain (ap (advance s x) (norm_product p q)) (advance.blocks s x p.norm q.norm)

-- The law for rational readouts and the law for discrete steps coincide on the order.
def Hurwitz.duration (p : Hurwitz) (n : Nat) :
    Equivalent (∀ F, Detector F → (Sigma HQ fun q => Refutation (Equal (F q) .zero)) →
        Equal (F p.value) (Rat.whole n))
      (∀ (A : Type) (s : A → A) (x : A), Same (p.act s x) (advance s x n)) :=
  let norm := (Detector.exact Detector.norm).2 (fun _ => Rat.same _)
  ⟨fun h _ s x => ap (advance s x) (HQ.norm_unique (a := p.value) (b := p.value)
      (fun _ => rfl) p.integral.2 (h _ norm.1 norm.2)),
   fun h F laws nz =>
    let eq := chain (rev (add_zero_r p.norm)) (chain (h Nat Nat.succ 0) (add_zero_r n))
    via ((Detector.exact F).1 ⟨laws,nz⟩ p.value)
      (Eq.ndrec (motive := fun t => p.value.HasNorm t) p.integral.2 eq.2)⟩

/-! ## From rules to a unique history

The hypotheses below mention neither semantic truth nor a particular
clock for certificates. At zero the arithmetic rules are available.
At every stage arithmetic proofs admit induction into any family closed
under those rules. The other three conditions govern changes of stage.
-/
def Omega.Presentation (D : Stages.Judgment Claim) :=
  Prod (Closed (atTime D 0))
    (Prod (∀ J, Closed J → ∀ t, Included (atTime D t) J)
      (Prod (Stages.Persistent D) (Prod (Stages.NoSelf D) (Stages.Grows D))))

def Omega.reference := Stages.Derives interpret

def Omega.characterize (D : Stages.Judgment Claim) :
    Equivalent (Presentation D) (Stages.Same D reference) :=
  ⟨fun ⟨start,induction,p,n,g⟩ =>
    let read t (a : Claim) := induction Holds soundRules t a.1 a.2.1 a.2.2
    let write t (a : Claim) (d : interpret a) :=
      p 0 t ⟨t,add_zero_r t⟩ (.inl a) (complete start _ _ _ d)
    let stable : Stages.Stable D := fun s t a d => write t a (read s a d)
    let gap := Stages.clock p n stable g
    ⟨fun t => splitSum (read t) (fun s => (gap s t).1),
     fun t => splitSum (write t) (fun s => (gap s t).2)⟩,
   fun h =>
    let ⟨adm,_,_,g⟩ := Stages.meets (H := interpret) h
    ⟨rulesOfExact (fun i a r => h.1 0 (.inl ⟨i,a,r⟩)) (fun i a r => h.2 0 (.inl ⟨i,a,r⟩)),
     fun _ rules t i a r d => complete rules i a r (h.1 t (.inl ⟨i,a,r⟩) d),
     adm.2.1,adm.2.2,g⟩⟩

def Omega.existsUnique :
    Sigma (Stages.Judgment Claim) fun V =>
      Prod (Presentation V) (∀ D, Equivalent (Presentation D) (Stages.Same D V)) :=
  ⟨reference,(characterize reference).2 ⟨fun _ _ => id,fun _ _ => id⟩,characterize⟩

def Omega.maximalHistory {D} (h : Presentation D) : Stages.Maximal interpret D :=
  Stages.maximalIff.2 (Stages.meets ((characterize D).1 h))

-- A proof, an observation of a change, and a capacity comparison give
-- independent tests of the same strict order. The latter compares types
-- through decoders and makes no reference to proof admission.
def Omega.recover {D} (h : Presentation D) (A : Type u) s t :
    let event := D t (.inr s)
    Prod (Equivalent event (Sigma _ (Stages.Fresh D s t)))
      (Equivalent event (Carries (Carries.tower A s → Prop) (Carries.tower A t))) :=
  let ⟨_,_,p,_,g⟩ := h
  let order := Stages.recoverOrder p g s t
  let ⟨read,write⟩ := (characterize D).1 h
  let judge := Transport.realized Carries.move
  let compare := Carries.test judge (Carries.tower A s → Prop) (Carries.tower A t)
  let timing := Carries.timing judge (maximalHistory h) A s t
  ⟨⟨fun d => order.1 (read t (.inr s) d), fun e => write t (.inr s) (order.2 e)⟩,
   ⟨fun d => compare.1 (timing.2 d), fun k => timing.1 (compare.2 k)⟩⟩

-- At each stage, the source's safety has a later witness and no proof
-- at the source. The quantified claims range over this calculus.
def Omega.certification {D} (h : Presentation D) s :
    Prod (Stages.Safe interpret D s)
      (Prod (Not0 (D s (.inr s))) (D s.succ (.inr s))) :=
  let m := maximalHistory h
  ⟨Stages.safe m.1.1 s,m.1.2.2 s,((characterize D).1 h).2 s.succ (.inr s) ⟨0,refl⟩⟩

-- The model exists. Uniqueness compares judgments by transporting evidence
-- in both directions, without equating the implementations of proofs.
def Omega.Foundation (D : Stages.Judgment Claim) :=
  Prod (Presentation D)
    (Prod (∀ V, Equivalent (Presentation V) (Stages.Same V D))
      (Prod (∀ t n a r, Equivalent (atTime D t n a r) (Proof n a r))
        (∀ (A : Type) s t, Equivalent (D t (.inr s))
          (Carries (Carries.tower A s → Prop) (Carries.tower A t)))))

def Omega.foundation : Sigma (Stages.Judgment Claim) Foundation :=
  let ⟨D,h,unique⟩ := existsUnique
  let ⟨read,write⟩ := (characterize D).1 h
  ⟨D,h,unique,fun t n a r =>
    ⟨fun d => (exact n a r).2 (read t (.inl ⟨n,a,r⟩) d),
     fun p => write t (.inl ⟨n,a,r⟩) ((exact n a r).1 p)⟩,
   fun A s t => (recover h A s t).2⟩

/-! ## Synthesis -/
def stage_laws := (@Stages.realized, @Stages.rigidity, @Stages.oneNewClaim,
  @Stages.openAtEveryStage, @Stages.sameEventually, @Stages.recoverOrder,
  @Stages.exactBasis, Stages.uniformBasis, @Stages.clock, @Stages.maximalIff,
  @Stages.agreement, @Stages.unavoidable, @Stages.reference, @Stages.verifier)

def position_laws :=
  let U := Type _
  ((polarity_basis : (P : θ → U) → _), epsilon_twice, epsilon_no_fix,
    position_period, (point_morphism : (s t : Option θ) → (_ : U)), @signLE_reverse)

def phase_laws :=
  (HQ.phase_lifts, HQ.cycle_unique, atZero HQ.phase_faithful, atZero HQ.phase_conjugate, atZero HQ.phase_square,
    atZero HQ.phase_cubic, atZero HQ.phase_unit)

def polarized_maps := fourAt NDual_involution @NComp_unit_left @NComp_unit_right
  (fourAt @NComp_assoc @NPair_beta @NPair_unique (pairAt @NCopair_beta @NCopair_unique))
def generator_laws := (irreducible, @IsEmptyObj.lift, @IsPosOnly.lift, top_positive, top_subsingleton, @NTop_unique, @NZero_unique,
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
def construction_laws :=
  (@Consequence.representation, @Consequence.inclusion, @Consequence.transport, @Consequence.unavoidable,
    @Formula.uniform, @Formula.determine,
    @Formula.recognize, @Formula.simulates,
    step_count, reversible_count, chu_laws, noProductHom, universal_laws, lifting_laws)

def arithmetic_laws :=
  (Omega.exact, Omega.unique, Omega.stageIff, Omega.primeDivisor_proof, Omega.consistent,
    @Omega.recover, @Omega.certification)

def evolution_laws :=
  (@Transport.recover, @Transport.sameGuarantees, @Transport.forcedIff, Transport.finiteIff,
    @Transport.forcedTicks, @Carries.timing, time_laws, stage_laws, @binding_exact,
    @advance.chain, @advance.blocks, @Hurwitz.action_product, Hurwitz.duration)

def frontier_laws :=
  (@splitFrontier, denseFrontier, cohenEscape, @supportEscape, Carries.noSmallFamily,
    Carries.noLast, diagonal_laws)

-- The first projection exhibits the unique arithmetic history. The other
-- projections carry the actual arguments for each family of constructions.
def FTN :=
  (Omega.foundation, ftn_v2_4pillar_theorem, construction_laws, arithmetic_laws,
    evolution_laws, frontier_laws, position_laws, phase_laws, generator_laws, polarized_maps, counting_laws)

-- The original four pillars remain separately accessible.
def foundation := ftn_v2_4pillar_theorem
def FTN_staged := N1.atStage 8 FTN
def FTN_binding (t : Nat) : Equivalent (Binding t FTN_staged) (StageLT 8 t) := binding_exact t FTN_staged

/-! ## Axiom Audit (`#print axioms` -- Literal Zero Axioms) -/
#print axioms Consequence.unavoidable
#print axioms Consequence.transport
#print axioms Omega.existsUnique
#print axioms Omega.recover
#print axioms Omega.certification
#print axioms Omega.foundation
#print axioms reversible_count
#print axioms HQ.action_forced
#print axioms HQ.action_exists
#print axioms Hurwitz.action_product
#print axioms Hurwitz.duration
#print axioms Consequence.representation
#print axioms Consequence.inclusion
#print axioms Formula.uniform
#print axioms Formula.determine
#print axioms step_count
#print axioms CD.bridge
#print axioms HQ.definite
#print axioms HQ.noZeroDivisors
#print axioms HQ.division
#print axioms Detector.exact
#print axioms HQ.cycle_unique
#print axioms primes_unique_basis
#print axioms bounded_incomplete
#print axioms counting_rigidity
#print axioms nno_unique
#print axioms universal_laws
#print axioms lifting_laws
#print axioms tensor_rigid
#print axioms chu_laws
#print axioms noProductHom
#print axioms Formula.recognize
#print axioms Formula.simulates
#print axioms Formula.independence
#print axioms Omega.exact
#print axioms Omega.consistent
#print axioms Omega.primeDivisor_proof
#print axioms Omega.stageIff
#print axioms CD.unique_level
#print axioms HQ.metric_rigidity
#print axioms K4.sharp
#print axioms hurwitz_laws
#print axioms Stages.unavoidable
#print axioms Stages.rigidity
#print axioms Stages.oneNewClaim
#print axioms Stages.uniformBasis
#print axioms Stages.exactBasis
#print axioms Transport.forcedIff
#print axioms Transport.sameGuarantees
#print axioms Transport.finiteIff
#print axioms Transport.forcedTicks
#print axioms splitFrontier
#print axioms cohenEscape
#print axioms supportEscape
#print axioms Carries.noSmallFamily
#print axioms liftCapacity
#print axioms Carries.timing
#print axioms time_laws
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
