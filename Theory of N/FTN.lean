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

What can be recovered from the way constructions interact?

* Preserving homomorphisms forces a single finite expression. On a single
  transition, it forces a count, signed when reversible (`Formula.uniform`,
  `step_count`, `reversible_count`).
* The arithmetic rules, proof induction, persistence, growth and a ban on
  self-certification determine one history up to mutual derivability.
  A new claim, certification of the earlier stage and capacity to encode
  its predicates detect the same strict order (`Omega.foundation`, `Omega.recover`).
* In the signed Cayley–Dickson tower, associativity with noncommutativity
  singles out dimension four. A shift and two turns force the product on
  Hurwitz inputs. A nonzero multiplicative reading additive on orthogonal
  sums forces the squared norm (`HQ.action_forced`, `Detector.exact`).

The ω-rule needs evidence for every natural. The stage laws alone force
only earlier certificates (`Stages.unavoidable`). Minimality of stage 8
and equivalence of all foundations remain open.
-/

-- Positions are successive ticks or simultaneous labels.
def Position {A : Type} : List A → Type u
  | .nil => PProd (PUnit : Type u) False
  | .cons _ rest => rest.recOn (motive := fun _ => Type u) PUnit (fun _ _ => Option)

def Cycle.State : Cycle → Type u := Position

def θ : Type := Cycle.State 2
def θ.τ : θ := none
def θ.π : θ := some PUnit.unit

def Cycle.single := @PUnit.rec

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
def Void : Type := Cycle.State []
def Point : Type := Cycle.State 1
def tick : Point := PUnit.unit

def PropLift (P : Prop) : Type u := PProd (Cycle.State 1) P
def PropLift.mk {P : Prop} (proof : P) : PropLift P := ⟨PUnit.unit, proof⟩

def ULift (A : Type u) : Type (max u v) := Prod ((Cycle.State 1 : Type v)) A
def ULift.up {A : Type u} (x : A) : ULift A := ⟨PUnit.unit, x⟩

-- The two ticks select which payload is present, even across universes.
def Sum (A : Type u) (B : Type v) :=
  Sigma θ (fun s => s.choose (ULift A : Type (max u v)) (ULift B : Type (max v u)))

def Sum.inl {A : Type u} {B : Type v} (a : A) : Sum A B := ⟨.τ, .unit, a⟩
def Sum.inr {A : Type u} {B : Type v} (b : B) : Sum A B := ⟨.π, .unit, b⟩
def Same {A : Type u} (x y : A) : Type u := PropLift (Eq x y)
def Same.refl {a : A} : Same a a := ⟨.unit,rfl⟩

def Staged (s : Nat) (P : Sort u) := Same s s → P
def Staged.mk {s : Nat} {P : Sort u} (p : P) : Staged s P := fun _ => p
def Staged.proof (p : Staged s P) : P := p .refl

def atStage (s : Nat) {P : Type u} := @Staged.mk s P

/-! ### Projections and structural induction -/
def fst := @Sigma.fst
def snd := @Sigma.snd
def abort {C : Type u} (e : Void) : C := False.elim e.2

def indAt (motive : Nat → Type u) (s : Nat) := @Nat.recOn motive s

def Sum.cases {A : Type u} {B : Type v} {P : Sum A B → Sort w}
    (left : ∀ a, P (.inl a)) (right : ∀ b, P (.inr b)) : ∀ x, P x
  | ⟨none, ⟨.unit, a⟩⟩ => left a
  | ⟨some .unit, ⟨.unit, b⟩⟩ => right b

def Sum.fold {A : Type u} {B : Type v} {C : Sort w} (x : Sum A B) (left : A → C) (right : B → C) : C :=
  @Sum.cases A B (fun _ => C) left right x
def eq_ind (A : Type u) (x : A) (motive : ∀ y, Same x y → Type v)
    (base : motive x .refl) : ∀ y pf, motive y pf
  | _, ⟨.unit, .refl _⟩ => base
def rev (h : Same x y) : Same y x := ⟨h.1,h.2.symm⟩
def ap (f : A → B) {x y} (h : Same x y) : Same (f x) (f y) := ⟨.unit,congrArg f h.2⟩
def chain (h : Same x y) (k : Same y z) : Same x z := ⟨h.1,h.2.trans k.2⟩
def splitSum := @Sum.cases

def Polar : Type (u + 1) := Sigma (Type u) fun P => Sigma (Type u) fun R => P → R → Void

/-! ## Constructive arithmetic and proof by reflection -/
def Refutation (P : Type u) := P → Void
def Not0 : Type → Type := Refutation
def E := @Same Nat
def ind := @Nat.rec
def refl := @Same.refl
def up := @ap Nat Nat Nat.succ

def clash := @Nat.noConfusion

def iterate a b (f : Nat → Nat) := indAt (fun _ => Nat) a b (fun _ => f)
def add a b := iterate a b Nat.succ
def mul a b := iterate a 0 (add b)

def CommLaw (op : Nat → Nat → Nat) := ∀ a b, E (op a b) (op b a)
def AssocLaw (op : Nat → Nat → Nat) := ∀ x y z, E (op (op x y) z) (op x (op y z))

def add_zero_r : ∀ a, E (add a 0) a := ind refl (fun _ => up)
def add_succ_r : ∀ a b, E (add a b.succ) (add a b).succ :=
  ind (fun _ => refl) (fun _ ih b => up (ih b))
def add_assoc : AssocLaw add :=
  ind (fun _ _ => refl) (fun _ ih b c => up (ih b c))
def mul_one_l : ∀ n, E (mul 1 n) n := add_zero_r
def mul_one_r : ∀ n, E (mul n 1) n := add_zero_r

def mul_dist_l : ∀ a b c, E (mul (add a b) c) (add (mul a c) (mul b c)) :=
  ind (fun _ _ => refl) fun _ ih b c =>
    chain (ap (add c) (ih b c)) (rev (add_assoc _ _ _))

def mul_assoc : AssocLaw mul :=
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
def Prime p := Prod (GtOne p) (∀ d, Divides d p → Sum (E d 1) (E d p))

def pred_nat : Nat → Nat := ind 0 (fun k _ => k)
def succ_inj_sym (a b : Nat) (h : E a.succ b.succ) := ap pred_nat h

def add_cancel_l : ∀ c a b, E (add c a) (add c b) → E a b :=
  ind (fun _ _ => id) (fun _ ih a b h => ih a b (ap pred_nat h))

def add_comm : CommLaw add :=
  ind (fun b => rev (add_zero_r b)) fun k ih b =>
    chain (up (ih b)) (rev (add_succ_r b k))
def shape p (h : GtOne p) : E p h.1.succ.succ := chain (rev h.2) (add_comm h.1 2)
def prime_non_degeneracy p (prime : Prime p) : Prod (Not0 (E p 0)) (Not0 (E p 1)) :=
  let shape := (shape p prime.1).2
  ⟨fun e => clash (e.2.symm.trans shape), fun e => clash (congrArg pred_nat (e.2.symm.trans shape))⟩

def mul_zero_r : ∀ a, E (mul a 0) 0 := ind refl (fun _ => id)
def swap_of_comm op (assoc : AssocLaw op) (comm : CommLaw op) a b c :=
  chain (rev (assoc a b c)) (chain (ap (op · c) (comm a b)) (assoc b a c))
def add_swap := swap_of_comm add add_assoc add_comm

def mul_succ_r : ∀ a b, E (mul a b.succ) (add a (mul a b)) :=
  ind (fun _ => refl) fun _ ih b =>
    up (chain (ap (add b) (ih b)) (add_swap _ _ _))
def mul_comm : CommLaw mul :=
  ind (fun b => rev (mul_zero_r b)) fun k ih b =>
    chain (ap (add b) (ih b)) (rev (mul_succ_r b k))

def mul_cancel_r_pos (c : Nat) : ∀ a b, E (mul a c.succ) (mul b c.succ) → E a b
  | 0,0,_ => refl
  | 0,.succ _,h | .succ _,0,h => clash h.2
  | .succ i,.succ j,h => up (mul_cancel_r_pos c i j (add_cancel_l c.succ _ _ h))

def mul_cancel_l (c : Nat) a b (h : E (mul c.succ a) (mul c.succ b)) :=
  mul_cancel_r_pos c a b (chain (mul_comm _ _) (chain h (mul_comm _ _)))
def reflectAt (op : Nat → Nat → Nat) z (unit : ∀ a, E (op a z) a)
    a b (h : ∀ x, E (op a x) (op b x)) := chain (rev (unit a)) (chain (h z) (unit b))
def cayley_add_reflect := reflectAt add 0 add_zero_r
def cayley_mul_reflect := reflectAt mul 1 mul_one_r

-- Keep the remainder first so one more tick reduces by definition.
def Division a d := Sigma Nat fun q => Sigma Nat fun r => Prod (LE r d) (E a (add r (mul q d.succ)))
def division_step a d : Division a d → Division a.succ d
  | ⟨q,_,⟨0,e⟩,h⟩ => ⟨q.succ,0,⟨d,add_zero_r d⟩, up (chain h (ap (add · _) e))⟩
  | ⟨q,r,⟨.succ k,e⟩,h⟩ => ⟨q,r.succ,⟨k,chain (add_succ_r k r) e⟩, up h⟩
def euclid_div a d := indAt (Division · d) a ⟨0,0,⟨d,add_zero_r d⟩,refl⟩ (division_step · d)

def LT i n := Sigma Nat (fun g => E (add g i).succ n)
def Dec (P : Type) := Sum P (Not0 P)

def split_le i n : LE i n → Sum (E i n) (LT i n)
  | ⟨0, h⟩ => .inl h
  | ⟨.succ g, h⟩ => .inr ⟨g, h⟩

def lt_then_le (l : LT r s) (e : LE s t) : LT r t :=
  ⟨add e.1 l.1, chain (up (add_assoc _ _ _))
    (chain (rev (add_succ_r _ _)) (chain (ap (add _) l.2) e.2))⟩

def lt_succ_le i (n : Nat) (l : LT i n.succ) : LE i n := ⟨l.1, ap pred_nat l.2⟩
def extendTable {P : Nat → Type} {n} (prev : ∀ i, LT i n → P i) (now : P n) i (h : LE i n) : P i :=
  (split_le i n h).fold (fun e => e.2.symm ▸ now) (prev i)

def strong_ind (P : Nat → Type) (step : ∀ n, (∀ i, LT i n → P i) → P n) n :=
  let table : ∀ k i, LT i k → P i := ind (fun _ h => clash h.2.2)
    (fun k ih i h => extendTable ih (step k ih) i (lt_succ_le i k h))
  step n (table n)

def Scan (P : Nat → Type) n := Sum
  (Sigma Nat fun i => Prod (LE i n) (Prod (P i) (∀ j, LT j i → Not0 (P j)))) (∀ i, LE i n → Not0 (P i))
def bounded_minimum P (dec : ∀ i, Dec (P i)) : ∀ n, Scan P n :=
  let visit k (prev : ∀ i, LT i k → Not0 (P i)) : Scan P k :=
    (dec k).fold (fun p => .inl ⟨k, ⟨0, refl⟩, p, prev⟩) (fun np => .inr (extendTable prev np))
  ind (visit 0 (fun _ l => clash l.2.2)) fun k ih =>
    ih.fold (fun ⟨i, ⟨g, h⟩, rest⟩ => .inl ⟨i, ⟨g.succ, up h⟩, rest⟩)
      (fun miss => visit k.succ (fun i l => miss i (lt_succ_le i k l)))

def raise (l : LT a b) : LT a.succ b.succ :=
  ⟨l.1, up (chain (add_succ_r l.1 a) l.2)⟩
def lt_ne (l : LT a b) (e : E a b) : Void :=
  clash (add_cancel_l a 0 l.1.succ (chain (add_zero_r a)
    (chain e (chain (rev l.2) (add_comm l.1.succ a))))).2
def finite_no_self_succ n : Refutation (E n.succ n) := fun e => lt_ne ⟨0, e⟩ refl

def order a b s := bySign s (LT a b) (E a b) (LT b a)
def NatComparison a b := Sigma (Option θ) (order a b)
def natCompare : ∀ a b, NatComparison a b :=
  ind (ind ⟨none,refl⟩ (fun j _ => ⟨some .π,j,up (add_zero_r j)⟩)) fun a ih =>
    ind ⟨some .τ,a,up (add_zero_r a)⟩ fun b _ =>
      ⟨(ih b).1, θ.phases (P := fun t => order a b t → order a.succ b.succ t)
        up raise raise _ (ih b).2⟩
def natSign a b := (natCompare a b).1
def natOrder a b : order a b (natSign a b) := (natCompare a b).2

def natSign_reverse : ∀ a b, Same (natSign b a) (Option.map ε (natSign a b))
  | 0,0 | 0,.succ _ | .succ _,0 => refl
  | .succ i,.succ j => natSign_reverse i j

def NatComparison.fold {a b} {C : Sort u} (c : NatComparison a b)
    (lt : LT a b → C) (eq : E a b → C) (gt : LT b a → C) : C :=
  θ.phases (P := fun s => order a b s → C) eq gt lt c.1 c.2

def nat_dec a b : Dec (E a b) :=
  (natCompare a b).fold (fun h => .inr (lt_ne h)) Sum.inl (fun h => .inr fun e => lt_ne h (rev e))
def quotBound (d : Nat) n q (h : E (mul q d.succ) n) : LE q n :=
  ⟨mul q d, chain (add_comm _ _) (chain (rev (mul_succ_r q d)) h)⟩

def dec_divides : ∀ d n, Dec (Divides d n)
  | 0,0 => .inl (div_zero 0)
  | 0,.succ _ => .inr fun ⟨q,h⟩ => clash ((mul_zero_r q).2.symm.trans h.2)
  | .succ k, n =>
    let scan := bounded_minimum (fun q => E (mul q k.succ) n) (fun _ => nat_dec _ _) n
    scan.fold (fun ⟨q, _, h, _⟩ => .inl ⟨q, h⟩)
      (fun miss => .inr fun ⟨q, h⟩ => miss q (quotBound k n q h) h)

def divBound d (k : Nat) : Divides d k.succ → LE d k.succ
  | ⟨0, h⟩ => clash h.2
  | ⟨.succ q, h⟩ => ⟨mul q d, chain (add_comm _ _) h⟩

def lower {i j : Nat} (l : LT i.succ j.succ) : LT i j :=
  ⟨l.1, chain (rev (add_succ_r l.1 i)) (succ_inj_sym _ _ l.2)⟩
def exists_prime_divisor (k : Nat) : Sigma Nat (fun p => Prod (Prime p) (Divides p k.succ.succ)) :=
  let n := k.succ.succ
  let scan := bounded_minimum (fun i => Divides i.succ.succ n) (fun _ => dec_divides _ _) k
  scan.fold (fun ⟨i, _, hit, earlier⟩ => ⟨i.succ.succ, ⟨⟨i, add_comm i 2⟩, fun
    | 0, ⟨q,h⟩ => clash ((mul_zero_r q).2.symm.trans h.2)
    | .succ 0, _ => .inl refl
    | .succ (.succ j), h => (split_le _ _ (divBound _ i.succ h)).fold Sum.inr
      (fun l => abort (earlier j (lower (lower l)) (div_trans _ _ _ h hit)))⟩, hit⟩)
    (fun miss => abort (miss k ⟨0, refl⟩ (div_refl n)))

-- A factor carries its own certificate of primality.
def generatorProduct {S : Nat → Type} : List (Sigma Nat S) → Nat := List.fold 1 (fun p _ n => mul n p.1)
def Generates S n := Sigma (List (Sigma Nat S)) fun w => E (generatorProduct w) n
def Factors := List (Sigma Nat Prime)
def product := generatorProduct (S := Prime)
def Factorization := Generates Prime

def nonzero n := Not0 (E n 0)

def fta_existence : ∀ k : Nat, Factorization k.succ :=
  strong_ind (fun k => Factorization k.succ) fun
    | 0, _ => ⟨.nil, refl⟩
    | .succ k, ih =>
      match exists_prime_divisor k with
      | ⟨_, _, 0, h⟩ => clash h.2
      | ⟨p, hp, .succ u, h⟩ =>
        let w := hp.1.1
        let bound := quotBound w.succ _ u.succ ((shape p hp.1).2 ▸ h)
        let ⟨v,e⟩ := ih u (lower ⟨add w (mul u w.succ), bound.2⟩)
        ⟨.cons ⟨p,hp⟩ v, chain (ap (mul · p) e) h⟩

def factor_nonzero : ∀ n, nonzero n → Factorization n
  | 0,h => abort (h refl)
  | .succ k,_ => fta_existence k

def cancel_blocks d g : ∀ v q, E (mul q d) (add (mul v d) g) → Divides d g
  | 0,q,h => ⟨q,h⟩
  | .succ _,0,h => ⟨0,(split_le g 0 ⟨_,rev h⟩).fold rev (fun l => clash l.2.2)⟩
  | .succ i,.succ j,h => cancel_blocks d g i j (add_cancel_l d _ _ (chain h (add_assoc _ _ _)))

def binary (op : Nat → Nat → Nat) {a b c d} (h : E a b) (k : E c d) :=
  chain (ap (op · c) h) (ap (op b) k)

def mul_dist_r c x y :=
  chain (mul_comm c (add x y)) (chain (mul_dist_l x y c)
    (binary add (mul_comm x c) (mul_comm y c)))

def Bezout a b g := Sigma Nat fun u => Sigma Nat fun v =>
  Sum (E (mul u a) (add (mul v b) g)) (E (mul v b) (add (mul u a) g))

def Common a b g := Prod (Divides g a) (Divides g b)
def Greatest a b g := ∀ d, Common a b d → Divides d g
def GCD a b := Sigma Nat fun g => Prod (Common a b g) (Prod (Greatest a b g) (Bezout a b g))

-- Scaling one Bézout identity gives the greatest-divisor property and Euclid’s lemma.
def scaleBezout {a b g d c} (bez : Bezout a b g) (da : Divides d (mul a c))
    (db : Divides d (mul b c)) : Divides d (mul g c) :=
  let ⟨u, v, gap⟩ := bez
  let scale x k (dx : Divides d (mul x c)) := div_trans d _ _ dx ⟨k, rev (mul_assoc k x c)⟩
  let diff {x y} (dx : Divides d (mul x c)) (dy : Divides d (mul y c)) (e : E x (add y g)) :=
    cancel_blocks d (mul g c) dy.1 dx.1 (dx.2.2.symm ▸ dy.2.2.symm ▸ chain (ap (mul · c) e) (mul_dist_l y g c))
  let X := scale a u da
  let Y := scale b v db
  gap.fold (diff X Y) (diff Y X)

def translate {c x y X Y g} (hx : E X (add c x)) (hy : E Y (add c y))
    (h : E x (add y g)) : E X (add Y g) :=
  hx.2.symm ▸ hy.2.symm ▸ chain (ap (add c) h) (rev (add_assoc c y g))

def euclid_gcd_bezout a b : GCD a b :=
  strong_ind (fun k => ∀ t, GCD t k) (fun
    | 0, _, t => ⟨t, ⟨div_refl t, div_zero t⟩, (fun _ h => h.1), 1, 0, .inl (mul_one_l t)⟩
    | .succ d, rec, t =>
      let b := d.succ
      let ⟨q,r,⟨gap,bound⟩,e⟩ := euclid_div t d
      let h := chain e (add_comm _ _)
      let ⟨g, ⟨gb, gr⟩, _, u, v, sub⟩ := rec r ⟨gap, up bound⟩ b
      let hx := mul_dist_l (mul v q) u b
      let hy := chain (ap (mul v) h) (chain (mul_dist_r _ _ _) (ap (add · _) (rev (mul_assoc v q b))))
      let bez : Bezout t b g := ⟨v, add (mul v q) u, sub.fold
        (fun e => .inr (translate hx hy e)) (fun e => .inl (translate hy hx e))⟩
      let gbq := div_trans g b _ gb ⟨q,refl⟩
      let ga : Divides g t := ⟨add gbq.1 gr.1, chain (mul_dist_l _ _ g) (chain (binary add gbq.2 gr.2) (rev h))⟩
      ⟨g, ⟨ga, gb⟩, (fun d ⟨x, y⟩ => (mul_one_r g).2 ▸ scaleBezout (c := 1) (d := d) bez
        ((mul_one_r t).2.symm ▸ x) ((mul_one_r b).2.symm ▸ y)), bez⟩) b a

def product_swap u p b :=
  chain (mul_assoc u p b) (chain (ap (mul u) (mul_comm p b)) (rev (mul_assoc u b p)))

def euclid_lemma p a b (prime : Prime p) (h : Divides p (mul a b)) :
    Sum (Divides p a) (Divides p b) :=
  let ⟨g, ⟨gp, ga⟩, _, bez⟩ := euclid_gcd_bezout p a
  (prime.2 g gp).fold (fun e => .inr ((mul_one_l b).2 ▸ e.2 ▸ scaleBezout bez ⟨b, mul_comm b p⟩ h))
    (fun e => .inl (e.2 ▸ ga))

def indicator t p := cond (isNeutral (natSign t p)) 1 0
def count t := sparseEval add 0 (fun p : Sigma Nat Prime => indicator t p.1)

def nonunit p (hp : Prime p) (h : Divides p 1) : Void :=
  let ⟨k,e⟩ := divBound p 0 h
  let z := chain (ap (add · k) (rev (shape p hp.1))) (chain (add_comm _ _) e)
  clash (congrArg pred_nat z.2)

def Removed p v := Sigma Factors fun w =>
  Prod (E (product v) (mul (product w) p)) (∀ t, E (count t v) (add (indicator t p) (count t w)))

def remove_prime p (hp : Prime p) : ∀ v, Divides p (product v) → Removed p v :=
  List.rec (fun h => abort (nonunit p hp h)) fun ⟨q,hq⟩ v ih h =>
    (euclid_lemma p (product v) q hp h).fold (fun dt =>
      let ⟨w,prod,counts⟩ := ih dt
      ⟨.cons ⟨q,hq⟩ w, chain (ap (mul · q) prod) (product_swap _ _ _),
        fun t => chain (ap (add _) (counts t)) (add_swap _ _ _)⟩)
      (fun dh => (hq.2 p dh).fold (fun e => abort ((prime_non_degeneracy p hp).2 e))
        (fun e => e.2.symm ▸ (⟨v,refl,fun _ => refl⟩ : Removed q (.cons ⟨q,hq⟩ v))))

def SameMultiset v w := ∀ t, E (count t v) (count t w)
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
def sparseMerge (cmp : A → A → Option θ) (join : A → A → List A → List A) :=
  List.fold id fun x xs left => List.fold (.cons x xs) fun y ys right =>
    bySign (cmp x y) (.cons x (left (.cons y ys))) (join x y (left ys)) (.cons y right)

def bySign_sound {A : Type} (P : A → Type) {neg zero pos : A} :
    (p : Option θ) → P neg → (Eq p .none → P zero) → P pos → P (bySign p neg zero pos) :=
  θ.phases (fun _ h _ => h rfl) (fun _ _ h => h) (fun h _ _ => h)

def sparseMerge_sound {A R : Type} (Equal : R → R → Type) (same : ∀ a, Equal a a)
    (sym : ∀ {x y}, Equal x y → Equal y x) (via : ∀ {x y z}, Equal x y → Equal y z → Equal x z)
    op (lift : ∀ {a b c d}, Equal a c → Equal b d → Equal (op a b) (op c d))
    (assoc : ∀ a b c, Equal (op (op a b) c) (op a (op b c)))
    (comm : ∀ a b, Equal (op a b) (op b a))
    z (unit : ∀ a, Equal (op z a) a)
    (f : A → R) cmp join
    (both : let ev := sparseEval op z f
      ∀ x y r, Eq (cmp x y) none → Equal (ev (join x y r)) (op (op (f x) (f y)) (ev r))) :
    let ev := sparseEval op z f
    ∀ a b, Equal (ev (sparseMerge cmp join a b)) (op (ev a) (ev b)) :=
  have swap a b c := via (sym (assoc a b c)) (via (lift (comm a b) (same _)) (assoc _ _ _))
  have map x {a b} (h : Equal a b) := lift (same x) h
  have pair a b c d := via (assoc a b (op c d)) (via (map a (swap b c d)) (sym (assoc _ _ _)))
  List.rec (fun _ => sym (unit _)) fun x xs left =>
    let ev := sparseEval op z f
    let a := ev (.cons x xs)
    List.rec (sym (via (comm a z) (unit _))) fun y ys right =>
      let b := List.cons y ys
      bySign_sound (fun r => Equal (ev r) (op a (ev b))) (cmp x y)
        (via (map _ (left b)) (sym (assoc _ _ _)))
        (fun h => via (both x y _ h)
          (via (map _ (left ys)) (pair _ _ _ _)))
        (via (map _ right) (swap _ _ _))

def together (x y : A) t := List.cons x (.cons y t)
def merge (cmp : A → A → Option θ) := sparseMerge cmp together
def merge_sound (cmp : A → A → Option θ) op z v (unit : ∀ a, E (op z a) a)
    (assoc : AssocLaw op) (comm : ∀ a b, E (op a b) (op b a)) :=
  sparseMerge_sound E (fun _ => refl) rev chain op (binary op) assoc comm z unit v cmp together
    fun _ _ _ _ => rev (assoc _ _ _)

-- Extend a function on monomials linearly. Applying this twice gives multiplication.
def poly_eval (rho : Nat → Nat) := sparseEval add 0 (sparseEval mul 1 rho)
def extend := sparseEval (A := Mono) (merge monoSign) .nil
def poly_mul p q := extend (fun x => extend (fun y => .cons (merge natSign y x) .nil) q) p

def Atom := Sum θ Nat
def Expr : Nat → Type := ind Atom fun _ A => Sum Atom (Sum (Prod A A) (Prod A A))

def expr_fold C (atom : Atom → C) (plus times : C → C → C) : ∀ n, Expr n → C :=
  ind atom fun k recEval =>
    let apply (f : C → C → C) (p : Prod (Expr k) (Expr k)) := f (recEval p.1) (recEval p.2)
    splitSum atom (splitSum (apply plus) (apply times))

def eval rho := expr_fold Nat (splitSum (θ.cases 1 0) rho) add mul
def atom_norm : Atom → Poly := splitSum (θ.cases (.cons .nil .nil) .nil) (fun i => .cons (.cons i .nil) .nil)
def norm := expr_fold Poly atom_norm (merge monoSign) poly_mul

def polyAddSound rho := merge_sound monoSign add 0 (sparseEval mul 1 rho) (fun _ => refl) add_assoc add_comm
def poly_mul_sound rho a b : let ev := poly_eval rho
    E (ev (poly_mul a b)) (mul (ev a) (ev b)) :=
  let v := sparseEval mul 1 rho
  let ev := poly_eval rho
  have linear (f : Mono → Poly) k (h : ∀ x, E (ev (f x)) (mul (v x) k)) :
      ∀ p, E (ev (extend f p)) (mul (ev p) k) :=
    List.rec refl fun x _ ih =>
      chain (polyAddSound rho _ _) (chain (binary add (h x) ih) (rev (mul_dist_l _ _ _)))
  have product := merge_sound natSign mul 1 rho mul_one_l mul_assoc mul_comm
  linear _ _ (fun x => chain (linear (fun y => .cons (merge natSign y x) .nil) (v x)
      (fun y => chain (add_zero_r _) (product y x)) b) (mul_comm _ _)) a

def norm_sound rho : ∀ n (e : Expr n), E (poly_eval rho (norm n e)) (eval rho n e) :=
  have atom : ∀ z, E (poly_eval rho (atom_norm z)) (eval rho 0 z) :=
    splitSum (θ.cases refl refl) fun i => chain (add_zero_r _) (mul_one_r (rho i))

  ind atom fun _ ih => splitSum atom (splitSum
    (fun p => chain (polyAddSound rho _ _) (binary add (ih p.1) (ih p.2)))
    (fun p => chain (poly_mul_sound rho _ _) (binary mul (ih p.1) (ih p.2))))

def semiring_reflection i j e f
    (h : Same (norm i e) (norm j f)) rho :=
  chain (rev (norm_sound rho i e)) (chain (ap (poly_eval rho) h) (norm_sound rho j f))

def cayley_add_comp := add_assoc
def cayley_mul_comp := mul_assoc

def Equivalent (A : Type u) (B : Type v) := Prod (A → B) (B → A)

/-! ## The unique basis for multiplicative generation -/
def GeneratesAll S := ∀ n, nonzero n → Generates S n

def generator_forced S p (hp : Prime p) (d : Generates S p) : S p :=
  List.rec (motive := fun w => E (generatorProduct w) p → S p)
    (fun e => abort ((prime_non_degeneracy p hp).2 (rev e)))
    (fun ⟨a,sa⟩ _ ih e => (hp.2 a ⟨_,e⟩).fold
      (fun h => ih (chain (rev (mul_one_r _)) (h.2 ▸ e)))
      (fun h => h.2 ▸ sa)) d.1 d.2

def generates_iff S : Equivalent (GeneratesAll S) (∀ p, Prime p → S p) :=
  ⟨fun all p hp => generator_forced S p hp (all p (prime_non_degeneracy p hp).1),
   fun contains n nz =>
     let ⟨v,h⟩ := factor_nonzero n nz
     h.2 ▸ List.rec (motive := fun w => Generates S (product w)) ⟨.nil,refl⟩
       (fun p _ ih => ⟨.cons ⟨p.1,contains p.1 p.2⟩ ih.1,ap (mul · p.1) ih.2⟩) v⟩

def prime_dec : ∀ n, Dec (Prime n)
  | 0 => .inr fun hp => clash (shape _ hp.1).2
  | 1 => .inr fun hp => clash (congrArg pred_nat (shape _ hp.1).2)
  | .succ (.succ n) =>
    let ⟨p,hp,d⟩ := exists_prime_divisor n
    (nat_dec p n.succ.succ).fold (fun h => .inl (h.2 ▸ hp))
      (fun ne => .inr fun h => (h.2 p d).fold (prime_non_degeneracy p hp).2 ne)

def Without (S : Nat → Type) a p := Prod (S p) (Not0 (E p a))
def MultiplicativeBasis S :=
  Prod (GeneratesAll S) (∀ a, S a → Prod (nonzero a) (Not0 (Generates (Without S a) a)))

def primes_unique_basis S :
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
  | 0 => ⟨0, fun p hp ⟨g,e⟩ => clash (chain (ap (add · g) (rev (shape p hp.1))) (chain (add_comm _ _) e)).2⟩
  | .succ n =>
    let ⟨t,ih⟩ := common_multiple n
    ⟨add t (mul n t.succ), fun p hp l => (split_le p n.succ l).fold
      (fun e => ⟨t.succ, e.2.symm ▸ mul_comm t.succ n.succ⟩)
      (fun lt => div_trans _ _ _ (ih p hp (lt_succ_le p n lt)) ⟨n.succ,refl⟩)⟩

def bounded_incomplete (S : Nat → Type) n (bound : ∀ p, S p → LE p n) :
    Sigma Nat fun p => Prod (Prime p) (Not0 (Generates S p)) :=
  let ⟨t,all⟩ := common_multiple n
  let ⟨p,hp,q,h⟩ := exists_prime_divisor t
  ⟨p,hp,fun d =>
    let ⟨v,e⟩ := all p hp (bound p (generator_forced S p hp d))
    nonunit p hp (cancel_blocks p 1 v q
      (chain h (chain (up (rev e)) (add_comm 1 (mul v p)))))⟩

def primes_complete n : Equivalent (Generates Prime n) (nonzero n) :=
  ⟨fun ⟨v,h⟩ e =>
    List.rec (motive := fun w => nonzero (product w)) (fun k => clash k.2)
      (fun ⟨p,hp⟩ w ih k => ih (mul_cancel_r_pos hp.1.1.succ (product w) 0 ((shape p hp.1).2 ▸ k))) v (chain h e),
   factor_nonzero n⟩

/-! ## Arithmetic witnesses -/
def statement {A : Type u} (_ : A) := A

def PrimeArithmetic_witness := (add_cancel_l, mul_cancel_l, euclid_div, dec_divides,
  exists_prime_divisor, euclid_gcd_bezout, euclid_lemma, fta_existence, fta_uniqueness,
  generates_iff, primes_complete, primes_unique_basis, bounded_incomplete)

def PrimeArithmetic := statement PrimeArithmetic_witness
def PrimeArithmetic_witness_staged := atStage 8 PrimeArithmetic_witness

def PolynomialReflection_witness := (cayley_add_comp, cayley_mul_comp, cayley_add_reflect,
  cayley_mul_reflect, norm_sound, semiring_reflection)
def PolynomialReflection := statement PolynomialReflection_witness
def PolynomialReflection_witness_staged := atStage 8 PolynomialReflection_witness

/-! ## Finite rooms and Hilbert’s hotel -/
def Iso (A B : Type u) := Sigma (A → B) fun f => Sigma (B → A) fun g =>
  Prod (∀ a, Same (g (f a)) a) (∀ b, Same (f (g b)) b)
def nno_rec (X : Type u) (z : X) (step : X → X) : Nat → X := ind z (fun _ => step)

def nno_universal (X : Type u) (z : X) (step : X → X) :
    let advances := fun (f : Nat → X) => ∀ n : Nat, Same (f n.succ) (step (f n))
    Sigma (Nat → X) fun f => Prod (Same (f 0) z) (Prod (advances f)
      (∀ g : Nat → X, Same (g 0) z → advances g → ∀ n, Same (g n) (f n))) :=
  ⟨nno_rec X z step, refl, fun _ => refl, fun _ start next =>
    ind start (fun k ih => chain (next k) (ap step ih))⟩

-- A rigid clock determines every counting map.
def Counts {A B : Type} (z : A) (s : A → A) (b : B) (t : B → B) (f : A → B) :=
  Prod (Same (f z) b) (∀ a, Same (f (s a)) (t (f a)))

def UniqueMap (P : (A → B) → Type) (f : A → B) :=
  ∀ g, P g → ∀ a, Same (g a) (f a)

def Counting (z : A) s (b : B) t :=
  Sigma (A → B) fun f => Prod (Counts z s b t f)
    (UniqueMap (Counts z s b t) f)

def NNO (z : A) s := ∀ (B : Type) (b : B) t, Counting z s b t

def CountNat (A : Type) (z : A) s : Counting 0 Nat.succ z s :=
  let ⟨f, h, k, unique⟩ := nno_universal A z s
  ⟨f, ⟨h, k⟩, fun g c => unique g c.1 c.2⟩

def followClock (c : Counts z s 0 Nat.succ g) (b : B) t :
    Counts z s b t (fun a => nno_rec B b t (g a)) :=
  ⟨ap (nno_rec B b t) c.1, fun a => ap (nno_rec B b t) (c.2 a)⟩

def Counting.rigid (z : A) s :=
  Prod (Sigma (A → Nat) (Counts z s 0 Nat.succ)) (UniqueMap (Counts z s z s) id)

def counting_rigidity (z : A) s : Equivalent (NNO z s) (Counting.rigid z s) :=
  ⟨fun h =>
    let u := (h A z s).2.2
    let v := h Nat 0 Nat.succ
    ⟨⟨v.1, v.2.1⟩, fun f c a => chain (u f c a) (rev (u id ⟨refl, fun _ => refl⟩ a))⟩,
   fun ⟨⟨g, clock⟩, rigid⟩ B b t =>
    let f := nno_rec A z s
    let back := rigid _ (followClock clock z s)
    ⟨_, followClock clock b t, fun k c a =>
      chain (ap k (rev (back a)))
        ((CountNat B b t).2.2 (fun n => k (f n)) ⟨c.1, fun n => c.2 (f n)⟩ (g a))⟩⟩

def nno_unique (z : A) s (h : NNO z s) :
    let P := Counts 0 Nat.succ z s
    let Q := Counts z s 0 Nat.succ
    Sigma (Iso Nat A) fun e => Prod (P e.1) (Prod (Q e.2.1)
      (Prod (UniqueMap P e.1) (UniqueMap Q e.2.1))) :=
  let f := nno_rec A z s
  let ⟨g, c, unique⟩ := h Nat 0 Nat.succ
  let back := ((counting_rigidity z s).1 h).2 _ (followClock c z s)
  let u := (CountNat A z s).2
  ⟨⟨f, g, ind c.1 (fun n ih => chain (c.2 (f n)) (up ih)), back⟩, u.1, c, u.2, unique⟩

def epsilon_twice : ∀ s, Same (ε (ε s)) s := θ.cases refl refl
def position_period s n := epsilon_twice (nno_rec θ s ε n)
def polarity_basis (P : θ → Type u) (closed : ∀ s, P s → P (ε s)) : Equivalent (∀ s, P s) (P .τ) :=
  ⟨fun all => all .τ, fun seed => θ.cases seed (closed .τ seed)⟩

def Extra := Sum Point
def Rooms := nno_rec Type Void Extra
def Rooms.head {A : Type} : Extra A := .inl .unit
def Rooms.tail {A : Type} (a : A) : Extra A := .inr a
def Rooms.split {A : Type} {P : Extra A → Type u}
    (h : P Rooms.head) (t : ∀ a, P (Rooms.tail a)) : ∀ x, P x :=
  splitSum (Cycle.single h) t
def Rooms.cases {A : Type} (P : Extra A → Type u) (x : Extra A) :=
  fun h t => @Rooms.split A P h t x

def Rooms.delete {A : Type} : ∀ r x : Extra A, Not0 (Same x r) → A :=
  Rooms.split (Rooms.split (fun h => abort (h refl)) (fun a _ => a))
    (fun a => Rooms.split (fun _ => a) (fun b _ => b))
def Rooms.delete_injective {A : Type} : (r x y : Extra A) →
    (hx : Not0 (Same x r)) → (hy : Not0 (Same y r)) →
    (h : Same (Rooms.delete r x hx) (Rooms.delete r y hy)) → Same x y :=
  Rooms.split
    (Rooms.split (fun _ hx => abort (hx refl)) fun _ =>
      Rooms.split (fun _ hy => abort (hy refl)) (fun _ _ _ => ap Rooms.tail))
    (fun _ => Rooms.split
      (Rooms.split (fun _ _ _ => refl) fun _ _ hy h => abort (hy (ap Rooms.tail (rev h))))
      (fun _ => Rooms.split (fun hx _ h => abort (hx (ap Rooms.tail h))) (fun _ _ _ => ap Rooms.tail)))

def finite_no_embedding : ∀ n (f : Extra (Rooms n) → Rooms n),
    (inj : ∀ x y, Same (f x) (f y) → Same x y) → Void :=
  ind (fun f _ => f Rooms.head) fun k ih f inj =>
    let reflect := fun (x : Rooms k.succ) y e =>
      eq_ind _ (Rooms.tail x) (fun z _ => z.fold (fun _ => Void) (Same x))
        refl y (inj (Rooms.tail x) y e)
    let away := fun x => reflect x Rooms.head
    ih (fun x => Rooms.delete (f Rooms.head) (f (Rooms.tail x)) (away x)) fun x y e =>
      reflect x (Rooms.tail y) (Rooms.delete_injective _ _ _ (away x) (away y) e)

def finite_no_hotel n : Iso (Extra (Rooms n)) (Rooms n) → Void
  | ⟨f, g, left, _⟩ => finite_no_embedding n f fun x y h =>
    chain (rev (left x)) (chain (ap g h) (left y))

def hh_to : Extra Nat → Nat := Rooms.split 0 Nat.succ
def hh_from : Nat → Extra Nat := ind Rooms.head (fun n _ => Rooms.tail n)
def hilbert_hotel_iso : Iso (Extra Nat) Nat :=
  ⟨hh_to, hh_from, Rooms.split refl (fun _ => refl),
    ind refl (fun _ _ => refl)⟩
def disprove_cardinal_cancellation (cancel : ∀ X : Type, Refutation (Iso (Extra X) X)) :=
  cancel Nat hilbert_hotel_iso

def liftEq := @PropLift.mk

/-! ## Arithmetic with the ω-rule -/
def assign {A : Type} (x : A) (r : Nat → A) : Nat → A := ind x (fun i _ => r i)
-- De Bruijn variables, θ for ∧/∨ and ∀/∃, negation at literals.
def Omega.Term := Sigma Nat Expr
def Omega.Lit := Prod (Prod θ θ) (Prod Term Term)
def Omega.Node F := Prod θ (Sum (Prod F F) F)
def Omega.Form : Nat → Type := ind Lit fun _ F => Sum Lit (Node F)
def Omega.Judgment := ∀ n, Form n → (Nat → Nat) → Type
def Omega.test (s : Prod θ θ) (x y : Nat) :=
  s.1.choose (s.2.choose (E x y) (Not0 (E x y))) (s.2.choose (LE x y) (LT y x))
def Omega.read (f : ∀ n, Expr n → Nat) (l : Lit) :=
  let v (t : Term) := f t.1 t.2
  test l.1 (v l.2.1) (v l.2.2)
def Omega.atom l r := read (eval r) l
def Omega.check l r := read (fun n e => poly_eval r (norm n e)) l
def Omega.step {F : Type} (J : F → (Nat → Nat) → Type) (p : Node F) r :=
  p.2.fold
    (fun ⟨a,b⟩ => p.1.choose (Prod (J a r) (J b r)) (Sum (J a r) (J b r)))
    (fun a => p.1.choose (∀ i, J a (assign i r)) (Sigma Nat fun i => J a (assign i r)))
def Omega.Holds : Judgment := ind atom fun _ ih => splitSum atom (step ih)

-- A rule requires its immediate premises only. Leaves check polynomials.
def Omega.Included (J K : Judgment) := ∀ n a r, J n a r → K n a r
def Omega.Closed (J : Judgment) :=
  Prod (∀ l r, check l r → J 0 l r)
    (∀ k (a : Form (Nat.succ k)) r, a.fold check (step (J k)) r → J (Nat.succ k) a r)

theorem Omega.reflection (l : Lit) r : Eq (check l r) (atom l r) :=
  congrArg2 (test l.1) (norm_sound r _ l.2.1.2).2 (norm_sound r _ l.2.2.2).2

def Omega.mapStep {F} {J K : F → (Nat → Nat) → Type} (f : ∀ a r, J a r → K a r) :
    ∀ p r, step J p r → step K p r
  | ⟨none,⟨none,.unit,a,b⟩⟩,r,h => ⟨f a r h.1,f b r h.2⟩
  | ⟨some .unit,⟨none,.unit,a,b⟩⟩,r,h =>
    h.fold (fun x => .inl (f a r x)) (fun y => .inr (f b r y))
  | ⟨none,⟨some .unit,.unit,a⟩⟩,_,h => fun i => f a _ (h i)
  | ⟨some .unit,⟨some .unit,.unit,a⟩⟩,_,h => ⟨h.1,f a _ h.2⟩

def Omega.rulesOfExact {J} (read : Included J Holds) (write : Included Holds J) : Closed J :=
  let leaf l r h := (reflection l r ▸ h : atom l r)
  ⟨fun l r h => write 0 l r (leaf l r h), fun k => splitSum
    (fun l r h => write _ _ _ (leaf l r h)) (fun p r h => write _ _ _ (mapStep (read k) p r h))⟩
def Omega.soundRules : Closed Holds := rulesOfExact (fun _ _ _ => id) (fun _ _ _ => id)
def Omega.complete {J : Judgment} (rules : Closed J) : Included Holds J :=
  let leaf l r h := ((reflection l r).symm ▸ h : check l r)
  ind (fun l r h => rules.1 l r (leaf l r h)) fun k ih => splitSum
    (fun l r h => rules.2 k _ r (leaf l r h)) (fun p r h => rules.2 k _ r (mapStep ih p r h))

def Omega.Proof n a r := ∀ J : Judgment, Closed J → J n a r
def Omega.exact n a r : Equivalent (Proof n a r) (Holds n a r) :=
  ⟨fun d => d Holds soundRules, fun h _ rules => complete rules n a r h⟩

def Omega.maximal J (sound : Included J Holds) n a r h := (exact n a r).2 (sound n a r h)
def Omega.unique J (sound : Included J Holds) (closed : Closed J) n a r :
    Equivalent (J n a r) (Proof n a r) := ⟨maximal J sound n a r,fun d => d J closed⟩

-- ∀x ∃p. 2 ≤ p ∧ (∃q. q*p = x+2) ∧ ∀d ∀q. q*d ≠ p ∨ d = 1 ∨ d = p.
def Omega.primeDivisor : Form 8 :=
  let var (i : Nat) : Atom := .inr i
  let one : Atom := .inl .τ
  let v i : Term := ⟨0,var i⟩
  let times : Term := ⟨1,Sum.inr (.inr (var 0,var 1))⟩
  let two : Expr 1 := Sum.inr (.inl (one,one))
  let next : Term := ⟨2,Sum.inr (.inl (Sum.inl (var 2),two))⟩
  let bind (k : Nat) s (a : Form k) : Form k.succ := Sum.inr (s,.inr a)
  let join (k : Nat) s (a b : Form k) : Form k.succ := Sum.inr (s,.inl (a,b))
  let factors := bind 3 .π (Sum.inl ((.τ,.τ),times,next))
  let prime : Form 4 := bind 3 .τ (bind 2 .τ (join 1 .π (Sum.inl ((.τ,.π),times,v 2))
    (join 0 .π ((.τ,.τ),v 1,⟨0,one⟩) ((.τ,.τ),v 1,v 2))))
  bind 7 .τ (bind 6 .π (join 5 .τ (Sum.inl ((.π,.τ),⟨1,two⟩,v 0)) (join 4 .τ factors prime)))

def Omega.primeDivisor_proof (r : Nat → Nat) : Proof 8 primeDivisor r :=
  (exact 8 primeDivisor r).2 fun x =>
    let ⟨p,hp,q,e⟩ := exists_prime_divisor x
    ⟨p,hp.1,⟨q,chain e (add_comm 2 x)⟩,fun d k =>
      (nat_dec (mul k d) p).fold (fun h => .inr (hp.2 d ⟨k,h⟩)) Sum.inl⟩

def Omega.consistent (r : Nat → Nat) :
    Refutation (Proof 0 ((.τ,.τ),⟨0,Sum.inl .π⟩,⟨0,Sum.inl .τ⟩) r) :=
  fun d => clash ((exact 0 _ r).1 d).2

/-! ## Signed fractions -/
-- ((p,n),k) denotes (p − n)/(k + 1).
def Rat := Prod (Prod Nat Nat) Nat
def Rat.p (x : Rat) := x.1.1
def Rat.n (x : Rat) := x.1.2
def Rat.d (x : Rat) := x.2.succ
def Rat.zero : Rat := ⟨⟨0,0⟩,0⟩
def Rat.one : Rat := ⟨⟨1,0⟩,0⟩
def Rat.neg (x : Rat) : Rat := ⟨⟨x.n,x.p⟩,x.2⟩
def Rat.join (x y : Rat) (a b : Nat) : Rat := ⟨⟨a,b⟩, pred_nat (mul x.d y.d)⟩
def Rat.prod (x y : Rat) := x.join y (add (mul x.p y.p) (mul x.n y.n)) (add (mul x.p y.n) (mul x.n y.p))
def Rat.cross (x y : Rat) := add (mul x.p y.d) (mul y.n x.d)
def Rat.sum (x y : Rat) := x.join y (x.cross y.neg) (x.neg.cross y)
def Rat.Eqv (x y : Rat) := E (x.cross y) (y.cross x)
def Rat.same x : Eqv x x := refl
def Rat.symm (h : Eqv x y) : Eqv y x := rev h

-- Certify each coordinate by a natural polynomial.
def Track r := Sigma Poly fun p => Sigma Nat fun n => E (poly_eval r p) n
def Track.var r (i : Nat) : Track r := ⟨atom_norm (.inr i), r i, norm_sound r 0 (.inr i)⟩
def Track.plus {r} (x y : Track r) : Track r := ⟨merge monoSign x.1 y.1, add x.2.1 y.2.1, chain
  (merge_sound monoSign add 0 (sparseEval mul 1 r) (fun _ => refl) add_assoc add_comm _ _) (binary add x.2.2 y.2.2)⟩

def Track.times {r} (x y : Track r) : Track r := ⟨poly_mul x.1 y.1, mul x.2.1 y.2.1, chain
  (poly_mul_sound r _ _) (binary mul x.2.2 y.2.2)⟩
def Track.check {r} (x y : Track r) (h : Same x.1 y.1) :=
  chain (rev x.2.2) (chain (ap (poly_eval r) h) y.2.2)
def Form r := Prod (Prod (Track r) (Track r)) (Track r)
def Form.var r (i : Nat) : Form r := ⟨⟨Track.var r i, Track.var r i.succ⟩, Track.var r i.succ.succ⟩
def Form.neg {r} (x : Form r) : Form r := ⟨⟨x.1.2,x.1.1⟩,x.2⟩
def Form.cross {r} (x y : Form r) := (x.1.1.times y.2).plus (y.1.2.times x.2)
def Form.sum {r} (x y : Form r) : Form r := ⟨⟨x.cross y.neg,x.neg.cross y⟩,x.2.times y.2⟩
def Form.prod {r} (x y : Form r) : Form r :=
  let f (z : Form r) := (x.1.1.times z.1.1).plus (x.1.2.times z.1.2)
  ⟨⟨f y,f y.neg⟩,x.2.times y.2⟩
def Form.check {r} (x y : Form r) := Track.check (x.cross y) (y.cross x)
def Rat.bind (x : Rat) r := assign x.p (assign x.n (assign x.d r))

def Rat.env a b c := bind a (bind b (bind c id))
def Rat.prove a b c (f g : let F := Form (env a b c)
    F → F → F → F) :=
  Form.check (f (.var _ 0) (.var _ 3) (.var _ 6)) (g (.var _ 0) (.var _ 3) (.var _ 6))
def Rat.sum_comm a b : Eqv (sum a b) (sum b a) :=
  prove a b zero (fun x y _ => x.sum y) (fun x y _ => y.sum x) refl
def Rat.prod_comm a b : Eqv (prod a b) (prod b a) :=
  prove a b zero (fun x y _ => x.prod y) (fun x y _ => y.prod x) refl
def Rat.sum_assoc a b c : Eqv (sum (sum a b) c) (sum a (sum b c)) :=
  prove a b c (fun x y z => (x.sum y).sum z) (fun x y z => x.sum (y.sum z)) refl
def Rat.prod_assoc a b c : Eqv (prod (prod a b) c) (prod a (prod b c)) :=
  prove a b c (fun x y z => (x.prod y).prod z) (fun x y z => x.prod (y.prod z)) refl
def Rat.sum_prod a b c : Eqv (prod (sum a b) c) (sum (prod a c) (prod b c)) :=
  prove a b c (fun x y z => (x.sum y).prod z) (fun x y z => (x.prod z).sum (y.prod z)) refl
def Rat.of_zero (x : Rat) (h : E x.p x.n) : Eqv x zero :=
  chain (add_zero_r _) (binary mul h refl)

def Rat.sum_neg a := of_zero (sum a (neg a)) (add_comm _ _)
def Rat.zero_sum a : Eqv (sum zero a) a :=
  let f n := binary mul (mul_one_r n) (rev (mul_one_l a.d))
  binary add (f a.p) (rev (f a.n))
def Rat.one_prod a : Eqv (prod one a) a :=
  let f n := binary mul (chain (add_zero_r (mul 1 n)) (mul_one_l _)) (rev (mul_one_l a.d))
  binary add (f a.p) (rev (f a.n))
def Track.transfer {r} (x y p q : Track r) (e : E p.2.1 q.2.1)
    (h : Same x.1 p.1) (k : Same y.1 q.1) :=
  chain (x.check p h) (chain e (rev (y.check q k)))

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
def Rat.sum_right c (h : Eqv a b) : Eqv (a.sum c) (b.sum c) :=
  let r := env a b c
  let x := Form.var r 0
  let y := Form.var r 3
  let z := Form.var r 6
  let f (u v : Form r) := (((u.cross v).times z.2).plus ((z.1.1.plus z.1.2).times (x.2.times y.2))).times z.2
  Track.transfer ((x.sum z).cross (y.sum z)) ((y.sum z).cross (x.sum z)) (f x y) (f y x)
    (binary mul (binary add (binary mul h refl) refl) refl) refl refl
def Rat.prod_right c (h : Eqv a b) : Eqv (a.prod c) (b.prod c) :=
  let r := env a b c
  let x := Form.var r 0
  let y := Form.var r 3
  let z := Form.var r 6
  let f (u v : Form r) := (((u.cross v).times z.1.1).plus ((v.cross u).times z.1.2)).times z.2
  Track.transfer ((x.prod z).cross (y.prod z)) ((y.prod z).cross (x.prod z)) (f x y) (f y x)
    (binary mul (binary add (binary mul h refl) (binary mul (symm h) refl)) refl) refl refl
def Rat.sum_congr {a b c d} (h : Eqv a b) (k : Eqv c d) :=
  trans (sum_right c h) (trans (sum_comm _ _) (trans (sum_right b k) (sum_comm _ _)))
def Rat.prod_congr {a b c d} (h : Eqv a b) (k : Eqv c d) :=
  trans (prod_right c h) (trans (prod_comm _ _) (trans (prod_right b k) (prod_comm _ _)))
def Rat.neg_congr (h : Eqv a b) : Eqv a.neg b.neg :=
  chain (add_comm _ _) (chain (symm h) (add_comm _ _))

def Rat.NonNeg (x : Rat) := LE x.n x.p
def Rat.sum_nonneg (h : NonNeg x) (k : NonNeg y) : NonNeg (x.sum y) :=
  have f {a b} c (e : LE a b) := chain (rev (mul_dist_l e.1 a c)) (binary mul e.2 refl)
  ⟨add (mul h.1 y.d) (mul k.1 x.d), chain (add_assoc _ _ _) (chain (ap (add _) (add_swap _ _ _))
    (chain (rev (add_assoc _ _ _)) (binary add (f y.d h) (f x.d k))))⟩
def Rat.sq x y := add (mul x y) (mul y x)
def Rat.squareGap x y := LE (sq x y) (add (mul x x) (mul y y))
def Rat.square_nat a b (e : LE b a) : squareGap a b :=
  let r := assign e.1 (fun _ => b)
  let k := Track.var r 0
  let y := Track.var r 1
  let x := k.plus y
  e.2.2 ▸ (⟨mul e.1 e.1, Track.check ((k.times k).plus ((x.times y).plus (y.times x)))
    ((x.times x).plus (y.times y)) refl⟩ : squareGap (add e.1 b) b)
def Rat.square_nonneg (x : Rat) : NonNeg (x.prod x) :=
  have rev (h : LE x.p x.n) : NonNeg (x.prod x) :=
    let e := square_nat _ _ h
    ⟨e.1, chain (ap (add _) (add_comm _ _)) (chain e.2 (add_comm _ _))⟩
  (natCompare x.p x.n).fold (fun h => rev ⟨h.1.succ,h.2⟩) (fun h => rev ⟨0,h⟩)
    (fun h => square_nat _ _ ⟨h.1.succ,h.2⟩)

def Rat.plusChecked (x y : Rat) : Sigma Rat (fun z => Eqv z (x.sum y)) :=
  (nat_dec x.2 y.2).fold (fun h =>
    have scale a b := chain (rev (mul_assoc (add a b) x.d y.d)) (binary mul
      (chain (mul_dist_l a b x.d) (binary add (ap (mul a) (up h)) refl)) (rev (up h)))
    ⟨⟨⟨add x.p y.p, add x.n y.n⟩, x.2⟩, binary add (scale x.p y.p) (rev (scale x.n y.n))⟩)
    (fun _ => ⟨x.sum y, refl⟩)

def Rat.sum_zero x := trans (sum_comm x zero) (zero_sum x)
def Rat.prod_one x := trans (prod_comm x one) (one_prod x)
def Rat.zero_prod x : Eqv (prod zero x) zero := refl
def Rat.pair_prod a b c d :=
  let swap := trans (symm (prod_assoc b c d)) (trans (prod_right d (prod_comm b c)) (prod_assoc _ _ _))
  trans (prod_assoc a b _) (trans (prod_congr (same a) swap) (symm (prod_assoc _ _ _)))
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

-- Dropping a zero coefficient preserves every evaluation.
def Polynomial.push m (x : Rat) (t : Polynomial) : Sigma Polynomial fun p =>
    ∀ v, Equal (eval v p) ((x.prod (mono v m)).sum (eval v t)) :=
  (nat_dec x.p x.n).fold (fun h => ⟨t, fun _ => Rat.symm
    (via (addEq (via (mulEq (x.of_zero h) (Rat.same _)) (Rat.zero_prod _)) (Rat.same _)) (Rat.zero_sum _))⟩)
    (fun _ => ⟨.cons (m,x) t,fun _ => Rat.same _⟩)
def Polynomial.combine (x y : Prod Mono Rat) t := (push x.1 (x.2.plusChecked y.2).1 t).1
def Polynomial.add := sparseMerge (fun x y => monoSign x.1 y.1) combine

def Polynomial.add_sound v : ∀ a b, Equal (eval v (add a b)) ((eval v a).sum (eval v b)) :=
  sparseMerge_sound Equal Rat.same Rat.symm via Rat.sum addEq Rat.sum_assoc Rat.sum_comm Rat.zero Rat.zero_sum
    (term v) (fun x y => monoSign x.1 y.1) combine
    fun ⟨m,a⟩ ⟨n,b⟩ t h => match mono_eq m n h with
      | .refl _ => via ((push m (a.plusChecked b).1 t).2 v) (addEq
        (via (mulEq ((a.plusChecked b).2) (Rat.same _)) (Rat.sum_prod _ _ _)) (Rat.same _))

def Polynomial.extend := sparseEval (A := Prod Mono Rat) add .nil
def Polynomial.mul p q :=
  extend (fun x => extend (fun y => .cons (factors y.1 x.1, y.2.prod x.2) .nil) q) p
def Polynomial.mul_sound v p q : Equal (eval v (mul p q)) ((eval v p).prod (eval v q)) :=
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
def Term.num (q : Rat) : Term := ⟨(Polynomial.push .nil q .nil).1, fun _ => q, fun v =>
  via ((Polynomial.push .nil q .nil).2 v) (via (Rat.sum_zero _) (Rat.prod_one _))⟩
def Term.var (i : Nat) : Term := ⟨.cons (.cons i .nil, Rat.one) .nil, fun v => v i, fun _ =>
  via (Rat.sum_zero _) (via (Rat.one_prod _) (Rat.prod_one _))⟩
def Term.sum (a b : Term) : Term := ⟨Polynomial.add a.1 b.1, fun v => (a.2.1 v).sum (b.2.1 v),
  fun v => via (Polynomial.add_sound v _ _) (addEq (a.2.2 v) (b.2.2 v))⟩
def Term.prod (a b : Term) : Term := ⟨Polynomial.mul a.1 b.1, fun v => (a.2.1 v).prod (b.2.1 v),
  fun v => via (Polynomial.mul_sound v _ _) (mulEq (a.2.2 v) (b.2.2 v))⟩
def Term.neg (x : Term) : Term :=
  let t := prod (.num Rat.one.neg) x
  ⟨t.1, fun v => (x.2.1 v).neg, fun v =>
    let e {a} := binary mul (add_zero_r a) (rev (mul_one_l (x.2.1 v).d))
    via (t.2.2 v) (binary add e (rev e))⟩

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
    abort (lt_ne pos (chain h (add_comm _ _)))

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
def K4.law (p q : Q) (h : p.test q) x := Q.check (HQ.envA x) p q h
def K4.vertex_sum := law qa.total.neg (.mul .two phase.re) rfl
def K4.vertex_squares := law qa.normSq phase.normSq rfl
def K4.compass := law qa.lap phase.disc rfl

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

def K4.four (v : Val) (s : Equal (qa.total.scalar v) .zero) (t : Equal (qa.normSq.scalar v) .one) :
    Equal (qa.lap.scalar v) .four :=
  let n := Q.four.w
  have e := Term.check v qa.lap.w ((n.prod qa.normSq.w).sub (qa.total.w.prod qa.total.w)) rfl
  via e (via (addEq (mulEq (Rat.same _) t)
    (Rat.neg_congr (mulEq s s))) refl)

def k4_1plus3_prime_above_9_4 (v : Val) (β : Rat)
    (s : Equal (qa.total.scalar v) .zero) (n : Equal (qa.normSq.scalar v) .one)
    (h : Rat.Le .bound β) : Rat.Le .nine (β.prod (qa.lap.scalar v)) :=
  fun P f => h P fun p => f (Rat.k4 (K4.four v s n) p)

/-! ## Quaternion identities -/
def unary (a b : Q) (h : a.test b) x := Q.check (HQ.envA x) a b h
def pairLaw (a b : Q) (h : a.test b) x y := Q.check (HQ.envAB x y) a b h
def triple (a b : Q) (h : a.test b) x y z := Q.check (HQ.envABC x y z) a b h

def HQ.commutator := pairLaw (.comm qa qb) (.mul .two (.cross qa qb)) rfl
def HQ.cross_defect := pairLaw (.Δ qa qb) (.mul .four (.normSq (.cross qa qb))) rfl

def HQ.octonion_left := triple (.associator qa qb qc .τ) .zero rfl
def HQ.octonion_right := triple (.associator qa qb qc .π) (.mul qc (.comm qa qb)) rfl
def HQ.octonion_energy := triple (.add (.normSq (.associator qa qb qc .τ))
      (.normSq (.associator qa qb qc .π)))
    (.mul (.Δ qa qb) qc.normSq) rfl

def HQ.sedenion_defect := pairLaw (.sedenion qa qb) (.neg (.Δ qa qb)) rfl
def HQ.plaquette_defect := pairLaw (.sub (.mul qa.normSq qb.normSq) (.re (.plaquette qa qb)))
    (.scale 1 2 (.Δ qa qb)) rfl

def HQ.spin_commutator := pairLaw (.spin qa qb) (.add (.mul qa.normSq qb) (.mul (.comm qa qb) qa.conj)) rfl

def HQ.lyapunov_dot := pairLaw (.lyap qa qb) (.mul .two (.dot qa qb)) rfl
def HQ.lyapunov_product := pairLaw (.lyap qa (.mul qb qa)) (.mul .two (.mul qb.re qa.normSq)) rfl

def HQ.hopf_projection := unary (.scale 1 2 (.add qa (.spin .basisI qa))) qa.complex rfl
def HQ.phase_cubed := unary (.mul .phase (.mul .phase (.mul .phase qa))) qa rfl
def HQ.phase_rotation := unary (.spin Q.phase.conj qa) qa.rotate rfl

def HQ.phase_projection := unary (.compass .phase qa) qa.re rfl
def HQ.compass_formula := pairLaw (.compass qa qb) (.add (.mul qa.normSq qb.re) (.mul (.compassEig qa) qb.im)) rfl
def HQ.compass_imaginary := unary qa.disc (.mul .four qa.im.normSq) rfl
def HQ.compass_eigenvalue := unary qa.disc
    (.mul (.num 3 1) (.sub qa.normSq (.compassEig qa))) rfl

def HQ.swap_scalar := triple (.sub (.re (.mul (.mul qb qa) qc)) (.re (.mul (.mul qa qb) qc)))
    (.mul .two (.dot (.cross qa qb) qc)) rfl
def HQ.swap_compass := triple (.sub (.compassEig (.mul (.mul qb qa) qc)) (.compassEig (.mul (.mul qa qb) qc)))
    (.scale 8 3
      (.mul (.dot (.cross qa qb) qc) (.re (.mul (.add (.mul qa qb) (.mul qb qa)) qc)))) rfl

def HQ.mul_assoc := triple (.mul (.mul qa qb) qc) (.mul qa (.mul qb qc)) rfl
def HQ.spin_product := triple (.mul (.spin qa qb) (.spin qa qc)) (.mul qa.normSq (.spin qa (.mul qb qc))) rfl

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

def prime_norm_multiplicative := pairLaw (.normSq (.mul qa qb)) (.mul qa.normSq qb.normSq) rfl

def ascending_worm_beats_swapped_compass_by_16 :=
  let u := Term.num Rat.one
  let t := Q.two.w
  let a : Q := .mk u u u Q.zero.z
  let b : Q := .mk t u Q.zero.y Q.zero.z
  let c : Q := .mk t u u u
  let eig (x : Q) := (x.mul c).compassEig
  Q.check (fun _ => .zero) (.sub (eig (b.mul a)) (eig (a.mul b))) (.num 16 1) rfl

def pinch_16d_norm_explode :=
  HQ.sedenion_defect Q.basisI.rotate.rotate.const Q.basisI.rotate.const
def pinch_8d_assoc_explode := HQ.octonion_energy Q.basisI.const Q.basisI.rotate.const

def Q.pure : Q := .mk zero.w qb.w qb.x qb.y
def lyapunov_4d_exact_split := pairLaw (.lyap qa (.add (.mul (.neg (.sc qb.z)) qa) (.mul .pure qa)))
    (.mul (.mul (.neg .two) (.sc qb.z)) qa.normSq) rfl

def Q.nonneg (v : Val) (a q : Q) (n d : Nat) (h : test a (scale n d q.normSq)) :
    Rat.Le .zero (a.scalar v) :=
  let x := q.value v
  let sq := Rat.square_nonneg
  let e := Rat.sum_nonneg (Rat.sum_nonneg (sq x.w) (sq x.x)) (Rat.sum_nonneg (sq x.y) (sq x.z))
  Rat.positive (Rat.nonneg_of_eqv (liftEq (check v a _ h .w)) (Rat.weight (v := v) n d e))

def ftn2_compass_sos (q : HQ) := Q.nonneg q.envA qa.disc qa.im 4 1 rfl
def ftn2_s4_refolds := HQ.alt
def ftn2_hopf_s1_fiber := pairLaw (.spin (.mul qa qb.complex) .basisI)
  (.mul qb.complex.normSq (.spin qa .basisI)) rfl

def Q.sink := (lyap qa (.add (.mul (.neg (.num 4 3)) qa) (.mul .pure qa))).neg
def ftn2_lyap_sink_sos (q p : HQ) := Q.nonneg (q.envAB p) .sink qa 8 3 rfl
def ftn2_laver_self_dist := HQ.spin_dist

def atFive {P : Prop} : P → Staged (5 : Cycle).period P := Staged.mk

def polarized_dn_completeness (P : Type) : Not0 (Not0 (Sum P (Not0 P))) :=
  fun h => h (.inr (fun p => h (.inl p)))
def Staged.liftProof (p : Staged s P) : (PropLift P : Type) := .mk p.proof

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
def CD.atRow {A : Type} : (n : Nat) → ∀ f g : CD n → A,
    Same (table n f) (table n g) → ∀ x, Same (f x) (g x) :=
  ind (fun _ _ h => θ.cases (ap fst h) (ap (fun p : Prod _ _ => p.2) h))
    fun _ ih f g h x =>
      θ.cases (P := fun b => Same (f (b,x.2)) (g (b,x.2)))
        (ih _ _ (ap fst h) x.2) (ih _ _ (ap (fun p : Prod _ _ => p.2) h) x.2) x.1

def CD.grid {A : Type} (n : Nat) (f : CD n → CD n → A) := table n fun x => table n (f x)
def CD.cell {A : Type} (n : Nat) (f g : CD n → CD n → A) (h : Same (grid n f) (grid n g)) x :=
  atRow n (f x) (g x) (atRow n _ _ h x)
def CD.commutative n := cell n (mul n) (fun a b => mul n b a)
def CD.hamilton : Assoc 2 :=
  let m := mul 2
  let l a b c := m (m a b) c
  let r a b c := m a (m b c)
  fun a b => atRow 2 (l a b) (r a b)
    (cell 2 (fun x y => table 2 (l x y)) (fun x y => table 2 (r x y)) refl a b)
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
  let e := (cell 2 (cross .τ) (cross .π) refl x y).2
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
def Q.gridProduct : Q :=
  let q := qa.mul qb
  let d := (qa.cross qb).z
  let t := d.sub ((qa.y.prod qb.z).sum (qa.z.prod qb.x))
  let x := qa.x.prod qb.z
  let y := qa.z.prod qb.y
  .mk (q.w.sum t) ((q.x.sub x).sub d) ((q.y.sub y).sub d)
    ((q.z.sum t).sum ((x.sum y).sub (qa.z.prod qb.z)))

def Hurwitz.times (x y : Hurwitz) : Hurwitz :=
  fun i => (Q.gridProduct.value (x.grid.envAB y.grid) i).1
def Hurwitz.closed (x y : Hurwitz) : HQ.Eqv (x.times y).value (x.value.mul y.value) :=
  let h := pairLaw Q.gridProduct.hurwitz (qa.hurwitz.mul qb.hurwitz) rfl x.grid y.grid
  axes (h .w) (h .x) (h .y) (h .z)

def Rat.whole (n : Nat) : Rat := ⟨⟨n,0⟩,0⟩
def HQ.HasNorm (a : HQ) n := Equal a.norm_sq.w (Rat.whole n)
def Rat.balance (p n : Nat) (h : LE n p) : Eqv ⟨(p,n),0⟩ (whole h.1) :=
  chain (add_zero_r _) (chain (mul_one_r _) (chain (rev h.2) (rev (binary add (mul_one_r _) (mul_one_r _)))))
def Hurwitz.integral (x : Hurwitz) : Sigma Nat (HQ.HasNorm x.value) :=
  let n := qa.normSq.w.sum (qa.z.prod ((qa.x.sum qa.y).sub qa.w))
  let h := Term.check x.grid.envA n qa.hurwitz.normSq.w rfl
  let s := Rat.square_nonneg
  let a := x.value
  let nz := Rat.nonneg_of_eqv h (Rat.sum_nonneg (Rat.sum_nonneg (s a.w) (s a.x))
    (Rat.sum_nonneg (s a.y) (s a.z)))
  ⟨nz.1, via (Rat.symm h) (Rat.balance _ _ nz)⟩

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
  (h.2 y.norm ⟨x.norm,d⟩).fold Sum.inr fun e =>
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
def Hurwitz.turn_unit : E turn.norm 1 := refl
def Hurwitz.primeTwo : Prime 2 := (exists_prime_divisor 0).2.1

-- (1+i)(1+j) = 1+i+j+k, while reversing the factors changes the k sign.
def Hurwitz.order_matters :=
  let u : Hurwitz := .mk (1,0) (1,0) (0,0) (0,0)
  let v : Hurwitz := .mk (1,0) (0,0) (1,0) (0,0)
  let w : HQ := .mk .one .one .one .one
  let yes : HQ.Eqv (u.times v).value w := axes rfl rfl rfl rfl
  let no (h : HQ.Eqv (v.times u).value w) : Void := clash (h .z)
  ((primeTwo : Prime u.norm), (primeTwo : Prime v.norm), atZero yes, no)
def Hurwitz.factorNorm (x : Hurwitz) := factor_nonzero x.norm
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

def HQ.sc (x : Rat) : HQ := .mk x .zero .zero .zero
def HQ.shift_grid {R : HQ → HQ → Prop} {a : HQ} (g : Graph R) (l : Local R a) (q : Hurwitz) :
    Shift R a (q.value.plus q.value) :=
  let S := Shift R a
  have move {p q} (e : Eqv p q) (h : S p) : S q := fun x y r =>
    g.left (h x y r) (plus_congr x.self e) (plus_congr y.self (mul_congr a.self e))
  have assoc (x y z : HQ) : Eqv ((x.plus y).plus z) (x.plus (y.plus z)) :=
    fun i => (Rat.sum_assoc (x i) (y i) (z i)).2
  have combine {p q} (h : S p) (i : S q) : S (plus p q) := fun x y r =>
    g.left (i _ _ (h _ _ r)) (assoc x p q)
      (trans (assoc y _ _) (plus_congr y.self (symm (left_add a p q))))
  have sx {p} (h : S p) : S p.rx := fun _ y r =>
    let t {v w} (e : R v w) := (l _ _ e).right.left
    g.left (t (h _ _ (t (t (t r))))) (axes rfl rfl rfl rfl)
      (trans (b := y.plus (a.mul p).rx) (axes rfl rfl rfl rfl) (plus_congr y.self (left_rx a p)))
  have sy {p} (h : S p) : S p.ry := fun _ y r =>
    let t {v w} (e : R v w) := (l _ _ e).right.right
    g.left (t (h _ _ (t (t (t r))))) (axes rfl rfl rfl rfl)
      (trans (b := y.plus (a.mul p).ry) (axes rfl rfl rfl rfl) (plus_congr y.self (left_ry a p)))
  have one : S Q.unit.const := fun x y r => g.left (l x y r).left (self _)
    (plus_congr y.self (symm (left_one a)))
  have neg {p} (h : S p) : S p.opp :=
    move (show Eqv p.rx.rx p.opp from axes rfl rfl rfl rfl) (sx (sx h))
  have pos : ∀ n, S (sc (Rat.whole n)) :=
    ind (move (p := Q.unit.const.plus Q.unit.const.opp) (axes rfl rfl rfl rfl)
      (combine one (neg one))) fun n h =>
      have e : Eq (Rat.one.sum (Rat.whole n)) (Rat.whole n.succ) := congrArg Rat.whole (up (mul_one_r n)).2
      e ▸ move (p := Q.unit.const.plus (sc (Rat.whole n))) (axes rfl rfl rfl rfl) (combine one h)
  have axis (p n : Nat) : S (sc ⟨⟨p,n⟩,0⟩) :=
    have e : Eq ((Rat.whole p).sum (Rat.whole n).neg) (⟨⟨p,n⟩,0⟩ : Rat) :=
      congrArg2 (fun u v => (⟨⟨u,v⟩,0⟩ : Rat)) ((add_zero_r _).2.trans (mul_one_r p).2) (mul_one_r n).2
    e ▸ move (p := (sc (Rat.whole p)).plus (sc (Rat.whole n)).opp)
      (axes rfl rfl rfl rfl) (combine (pos p) (neg (pos n)))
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
  let carry {p} (s : S p) (e : Eqv p (q.value.plus q.value)) := move e s
  carry h (axes (e .w) (e .x) (e .y) (e .z))

-- Rotate twice and then shift by 2p, an integral vector even on the half-grid.
def HQ.action_forced {R : HQ → HQ → Prop} {a : HQ} (g : Graph R) (l : Local R a)
    (q : Hurwitz) (y : HQ) (r : R q.value y) : Eqv y (a.mul q.value) :=
  let p := q.value
  let z := a.mul p
  let t := (l _ _ (l _ _ r).right.left).right.left
  let s := shift_grid g l q _ _ t
  let u := unary (qa.rx.rx.add (qa.add qa)) qa rfl p
  let h := g.right r (g.left s (axes (u .w) (u .x) (u .y) (u .z)) (self _))
  let x := Term.var 0
  let half (t : Term) := Q.phase.z.prod (x.sum t)
  let k := trans h (plus_congr (show Eqv y.rx.rx y.opp from axes rfl rfl rfl rfl) (left_add a p p))
  fun i =>
    let t := Term.var 1
    let v := (y i).put ((z i).put (fun _ => .zero))
    (via (Rat.symm (Term.check v (half x) x rfl))
      (via (mulEq (Rat.same _) (addEq (Rat.same _) (liftEq (k i))))
        (Term.check v (half (x.neg.sum (t.sum t))) t rfl))).2

def HQ.action_exists (a : HQ) : And (Graph (fun x => Eqv (a.mul x))) (Local (fun x => Eqv (a.mul x)) a) :=
  ⟨⟨fun h e k => trans (symm (mul_congr a.self e)) (trans h k), fun h i => trans (symm h) i⟩,
    fun x _ h => ⟨trans (left_add a x _) (plus_congr h (left_one a)),
      trans (symm (left_rx a x)) (axes (Rat.neg_congr (liftEq (h .x))).2 (h .w) (h .z)
        (Rat.neg_congr (liftEq (h .y))).2),
      trans (symm (left_ry a x)) (axes (Rat.neg_congr (liftEq (h .y))).2
        (Rat.neg_congr (liftEq (h .z))).2 (h .w) (h .x))⟩⟩

/-! ## What forces the squared norm? -/
def Detector (F : HQ → Rat) :=
  Prod (∀ x y z : HQ, HQ.Eqv (x.mul y) z → Equal (F z) ((F x).prod (F y)))
    (∀ x y z : HQ, Equal (x.lit.dot y.lit).const.w .zero →
      HQ.Eqv (x.lit.add y.lit).const z → Equal (F z) ((F x).sum (F y)))

def Detector.sc (x : Rat) : HQ := .mk x .zero .zero .zero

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

def Detector.pack (x : HQ) : HQ := .mk x.w x.x x.y x.z
def Detector.value (q : Q) (v : Val) := pack (q.value v)
def Detector.change (h : Detector F) {x y : HQ} (e : x.Eqv y) : Equal (F x) (F y) :=
  let p := unary (.mul qa .unit) qa rfl x
  have a : (x.mul (sc .one)).Eqv x := axes (p .w) (p .x) (p .y) (p .z)
  via (h.1 _ _ _ a) (Rat.symm (h.1 _ _ _ (HQ.trans a e)))
def Detector.serial (h : Detector F) (v : Val) (a b c : Q) (e : (a.mul b).test c) :
    Equal (F (value c v)) ((F (value a v)).prod (F (value b v))) :=
  let p := Q.check v _ _ e
  h.1 _ _ _ (axes (p .w) (p .x) (p .y) (p .z))
def Detector.split (h : Detector F) (v : Val) (a b c : Q)
    (o : (a.dot b).test .zero) (e : (a.add b).test c) :
    Equal (F (value c v)) ((F (value a v)).sum (F (value b v))) :=
  let p := Q.check v _ _ e
  h.2 _ _ _ (liftEq (Q.check v _ _ o .w)) (axes (p .w) (p .x) (p .y) (p .z))
def Detector.unit := sc .one
def Detector.I := Q.basisI
def Detector.J := I.rotate
def Detector.K := J.rotate
def Detector.i := I.const
def Detector.j := J.const
def Detector.k := K.const
def Detector.basis (h : Detector F) (v : Val) (u : Equal (F unit) .one) :=
  let f := h.serial v
  let t := Q.phase
  let cyc (x y : Q) (a : (t.mul (x.mul t.conj)).test y) (b : ((x.mul t.conj).mul t).test x) :=
    via (f _ _ _ a) (via (Rat.prod_comm _ _) (Rat.symm (f _ _ _ b)))
  let l := cyc I K rfl rfl
  let r := cyc J I rfl rfl
  let u := via (f K.neg J I rfl)
    (via (mulEq (Rat.same _) (via (Rat.symm r) (Rat.symm l))) (via (Rat.symm (f K.neg K .unit rfl)) u))
  (u, via (Rat.symm r) u, via l u)

def Detector.num := Rat.whole
def Detector.correct (F : HQ → Rat) (x : Rat) := Equal (F (sc x)) (x.prod x)

def Detector.unsum {x y z : Rat} (h : Equal (x.sum y) (x.sum z)) : Equal y z :=
  let undo (a : Rat) := via (Rat.symm (Rat.sum_assoc x.neg x a))
    (via (addEq (via (Rat.sum_comm _ _) (Rat.sum_neg x)) (Rat.same _)) (Rat.zero_sum _))
  via (Rat.symm (undo y)) (via (addEq (Rat.same _) h) (undo z))

def Detector.onScalars (h : Detector F) {x y : Rat} (e : Equal x y) :
    Equal (F (sc x)) (F (sc y)) := h.change (axes e.2 rfl rfl rfl)

def Detector.natural (h : Detector F) (u : Equal (F unit) .one) (n : Nat) :
    correct F (num n) :=
  let P := correct F
  let zero := h.split (fun _ => .zero) .zero .zero .zero rfl rfl
  let z := unsum (via (Rat.symm zero) (Rat.symm (Rat.sum_zero _)))
  let grow (x : Rat) (p : P x) (q : P (Rat.one.sum x)) : P (Rat.one.sum (Rat.one.sum x)) :=
    -- (x + 1 + I)(1 + I) = x + (x + 2)I
    let a := Q.sc (Q.unit.w.sum qa.w)
    let b := a.add .basisI
    let c := Q.unit.add .basisI
    let d : Q := .mk Q.zero.w (Q.unit.w.sum a.w) Q.zero.y Q.zero.z
    let f := (sc x).envA
    let i1 := (h.basis f u).1
    let s := h.split f
    let r := via (h.serial f (.sc d.x) I d rfl) (via (mulEq (Rat.same _) i1) (Rat.prod_one _))
    let prod := via (Rat.symm (via (s qa.re d (.add qa.re d) rfl rfl) (addEq (Rat.same _) r)))
      (via (h.serial f b c (.add qa.re d) rfl)
        (mulEq (via (s a I b rfl rfl) (addEq q i1))
          (via (s .unit I c rfl rfl) (addEq u i1))))
    let w := qa.w
    let sq (t : Term) := t.prod t
    let law := Term.check f ((sq w).sum (sq d.x))
      (((sq a.w).sum Q.unit.w).prod (Q.unit.w.sum Q.unit.w)) rfl
    unsum (via prod (via (Rat.symm law) (addEq (Rat.symm p) (Rat.same _))))
  let pair (x : Rat) := Prod (P x) (P (Rat.one.sum x))
  (indAt (fun k => pair (num k)) n ⟨z,u⟩ fun k ih =>
    have e : Eq (Rat.one.sum (num k)) (num k.succ) := congrArg num (up (mul_one_r k)).2
    e ▸ (⟨ih.2,grow _ ih.1 ih.2⟩ : pair (Rat.one.sum (num k)))).1

def Detector.frac (n d : Nat) : Rat := ⟨⟨n,0⟩,d⟩
def Detector.clear (n d : Nat) : Equal ((frac n d).prod (num d.succ)) (num n) :=
  let b := mul_one_r d.succ
  let c := chain (add_zero_r (mul n d.succ)) (rev (binary mul (refl (a := n)) b))
  binary add (chain (mul_one_r _) c) (rev (chain (mul_one_r _) (chain (add_zero_r _) (mul_zero_r n))))

def Detector.reciprocal (d : Nat) := via (Rat.prod_comm _ _) (clear 1 d)

def Detector.cancel {x y z t : Rat} (e : Equal (z.prod t) .one)
    (h : Equal (x.prod z) (y.prod z)) : Equal x y :=
  let undo (a : Rat) := via (Rat.prod_assoc a z t) (via (mulEq (Rat.same _) e) (Rat.prod_one _))
  via (Rat.symm (undo x)) (via (Rat.prod_right t h) (undo y))

-- Clear the positive denominator, then cancel its square.
def Detector.positive (h : Detector F) (u : Equal (F unit) .one)
    (x : Rat) (n : Nat) (q : Equal (x.prod (num x.d)) (num n)) :=
  let y := num x.d
  let t := frac 1 x.2
  let inv := reciprocal x.2
  let m := h.serial ((sc x).envAB (sc y)) qa.re qb.re (.sc (qa.w.prod qb.w)) rfl
  cancel (via (Rat.pair_prod y y t t) (mulEq inv inv))
    (via (mulEq (Rat.same _) (Rat.symm (h.natural u x.d))) (via (Rat.symm m)
      (via (h.onScalars q) (via (h.natural u n) (Rat.symm (via (Rat.pair_prod x x y y) (mulEq q q)))))))

-- It suffices to treat nonnegative fractions and closure under negation.
def Detector.fractions (P : Rat → Type) (pos : ∀ (x : Rat) n, Equal (x.prod (num x.d)) (num n) → P x)
    (neg : ∀ x, P x.neg → P x) (x : Rat) : P x :=
  let go (a : Rat) (e : LE a.n a.p) :=
    have r : Equal a (frac e.1 a.2) :=
      chain (add_zero_r _) (chain (binary mul (rev e.2) refl) (mul_dist_l _ _ _))
    pos a e.1 (via (Rat.prod_right _ r) (clear _ _))
  (natCompare x.p x.n).fold (fun l => neg x (go x.neg ⟨l.1.succ,l.2⟩))
    (fun e => go x ⟨0,rev e⟩) (fun g => go x ⟨g.1.succ,g.2⟩)

def Detector.scalar (h : Detector F) (u : Equal (F unit) .one) :=
  fractions (correct F) (h.positive u) fun x p =>
      let f := (sc x).envA
      let o := (h.basis f u).1
      let a := via (h.serial f I I Q.unit.neg rfl) (mulEq o o)
      via (h.serial f qa.re.neg Q.unit.neg qa.re rfl)
        (via (mulEq p a) (via (Rat.prod_one _)
          (Term.check f (qa.w.neg.prod qa.w.neg) (qa.w.prod qa.w) rfl)))

def Detector.forced (h : Detector F) (u : Equal (F unit) .one) (p : HQ) :
    Equal (F p) p.norm_sq.w :=
  let square := h.scalar u
  let a := qa.re
  let b : Q := .mk Q.zero.w qa.x Q.zero.y Q.zero.z
  let c : Q := .mk Q.zero.w Q.zero.x qa.y Q.zero.z
  let d : Q := .mk Q.zero.w Q.zero.x Q.zero.y qa.z
  let v := p.envA
  let s := h.split v
  let r := h.basis v u
  let ax (t : Term) (q z : Q) (e : Equal (F (value q v)) .one) (m : ((Q.sc t).mul q).test z) :=
    via (h.serial v _ _ _ m) (via (mulEq (square _) e) (Rat.prod_one _))
  via (h.change (y := value qa v) (axes rfl rfl rfl rfl)) (via (s (.add a b) (.add c d) qa rfl rfl)
    (addEq (via (s a b (.add a b) rfl rfl) (addEq (square _) (ax qa.x I b r.1 rfl)))
      (via (s c d (.add c d) rfl rfl) (addEq (ax qa.y J c r.2.1 rfl) (ax qa.z K d r.2.2 rfl)))))

def Detector.inverse :=
  fractions (fun x => Refutation (Equal x .zero) → Sigma Rat fun t => Equal (x.prod t) .one)
    (fun x n e nz => match n with
      | .zero => abort (nz (cancel (reciprocal x.2) (via e (Rat.symm (Rat.zero_prod _)))))
      | .succ k =>
        let d := num x.d
        let t := frac 1 k
        ⟨d.prod t, via (Rat.symm (Rat.prod_assoc x d t))
          (via (Rat.prod_right t e)
            (reciprocal k))⟩)
    fun x p nz =>
      let ⟨y,e⟩ := p fun z => nz (Rat.neg_congr z)
      ⟨y.neg, via (Term.check ((sc x).envAB (sc y)) (qa.w.prod qb.w.neg) (qa.w.neg.prod qb.w) rfl) e⟩

def Detector.nonzero (h : Detector F) (p : HQ) (nz : Refutation (Equal (F p) .zero)) :
    Equal (F unit) .one :=
  let ⟨_t,e⟩ := inverse (F p) nz
  let a := unary (.mul .unit qa) qa rfl p
  cancel e (via (Rat.symm (h.1 unit p p (axes (a .w) (a .x) (a .y) (a .z)))) (Rat.symm (Rat.one_prod _)))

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
  let t := Q.phase
  let i := Q.basisI
  let lift (a b : Q) (e : (t.mul a).test (b.mul t)) :=
    atZero (trans (symm (Q.mul_eval t a)) (trans (Q.check (fun _ => .zero) _ _ e) (Q.mul_eval b t)))
  (lift i i.rotate.rotate rfl, lift i.rotate i rfl)

def Rat.unit_sign (g : Rat) (e : Eqv (g.prod g) one) :
    Sum (Eqv g one) (Eqv g.neg one) :=
  let a := Term.var 0
  let u := Q.unit.w
  let p := Term.check (fun _ => g) ((a.sub u).prod (a.sum u)) ((a.prod a).sub u) rfl
  (noZeroDivisors (via p (via (sum_right _ e) (sum_neg one)))).fold
    (fun h => .inl (cancel _ _ h)) (fun h => .inr (neg_congr (cancel g one.neg h)))

def Rat.square_lock (g : Rat) (nn : NonNeg g) (e : Eqv (g.prod g) one) : Eqv g one :=
  (unit_sign g e).fold id fun h =>
    let z := nonneg_of_eqv (symm (neg_congr h)) nn
    clash (chain (add_comm 1 z.1) z.2).2

def HQ.metric_rigidity (g : HQ) (u : Rat) (inv : Equal (g.w.prod u) .one)
    (nn : ∀ i, Rat.NonNeg (g i)) (sq : ∀ i, Equal ((g i).prod (g i)) g.w) :
    ∀ i, Equal (g i) .one :=
  let unit := Detector.cancel inv (via (sq .w) (Rat.symm (Rat.one_prod g.w)))
  fun i => Rat.square_lock (g i) (nn i) (via (sq i) unit)

def HQ.cycle_unique (q : HQ) (unit : Equal q.norm_sq.w .one)
    (hi : Eqv (q.mul Q.basisI.const) (Q.basisI.rotate.rotate.const.mul q))
    (hj : Eqv (q.mul Q.basisI.rotate.const) (Q.basisI.const.mul q)) :
    Sum (∀ i, Equal (q i) (Q.phase.const i)) (∀ i, Equal (q i) (Q.phase.neg.const i)) :=
  let v := q.envA
  let i := Q.basisI
  let j := i.rotate
  let k := j.rotate
  let derive (l r u w : Term) (a : Eq (l.sub u).1.1 0) (b : Eq (r.sub w).1.1 0)
      (e : Equal (l.2.1 v) (r.2.1 v)) :=
    via (Rat.symm (Term.check v l u a)) (via e (Term.check v r w b))
  let ey := derive (k.mul qa).x (qa.mul i).x qa.y.neg qa.w rfl rfl (liftEq (hi .x).symm)
  let ez := derive (i.mul qa).y (qa.mul j).y qa.z.neg qa.w rfl rfl (liftEq (hj .y).symm)
  let ex := derive (qa.mul j).z (i.mul qa).z qa.x qa.y rfl rfl (liftEq (hj .z))
  let t := qa.w.neg.sum qa.w.neg
  let r : Q := .mk qa.w qa.w.neg qa.w.neg qa.w.neg
  let y := Rat.neg_congr ey
  let z := Rat.neg_congr ez
  let x := via ex y
  let s {a b : Rat} (h : Equal a b) := mulEq h h
  let sq := via (Term.check v (t.prod t) r.normSq.w rfl)
    (via (Rat.symm (addEq (addEq (Rat.same (q.w.prod q.w)) (s x)) (addEq (s y) (s z)))) unit)
  let half := Q.phase.z
  let f := Rat.symm (Term.check v (half.prod t) qa.w.neg rfl)
  let choose {b : Rat} (h : Equal (t.2.1 v) b) := via f (mulEq (Rat.same _) h)
  (Rat.unit_sign _ sq).fold
    (fun h =>
      let a := choose h
      .inl (axes (Rat.neg_congr a) (via x a) (via y a) (via z a)))
    (fun h =>
      let a := choose (Rat.neg_congr h)
      .inr (axes (Rat.neg_congr a) (via x a) (via y a) (via z a)))

/-! ## The stage-four witnesses -/
def compass_pinch_witness :=
  (atZero prime_norm_multiplicative, atZero ascending_worm_beats_swapped_compass_by_16,
    atZero pinch_16d_norm_explode, atZero pinch_8d_assoc_explode, atZero lyapunov_4d_exact_split)

def ftn_theorem := (compass_pinch_witness, CD.unique_level, atZero CD.bridge, Detector.exact,
    HQ.definite, @HQ.noZeroDivisors, HQ.division,
    HQ.metric_rigidity, @K4.sharp, K4.damping, polarized_dn_completeness, (Type 3, Type 2, Type 1, Type))
def ftn_theorem_staged := atStage 4 ftn_theorem

/-! ## Polarity and duality -/
def Polar.pos (X : Polar) := X.1
def Polar.neg (X : Polar) := X.2.1

def top : Polar := ⟨Point, Void, fun _ => id⟩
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
def StageGuard s t := tensor (evidence (ULift (LT s t)))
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
def projectL X Y : Hom (tensor X Y) X := morphism fst .inl
def projectR X Y : Hom (tensor X Y) Y := morphism snd .inr
def pair (f : Hom Z X) (g : Hom Z Y) : Hom Z (tensor X Y) :=
  morphism (fun x => ⟨f.1 x, g.1 x⟩) (splitSum f.2.1 g.2.1)

def NPair_beta (f : Hom Z X) (g : Hom Z Y) :
    Prod (Parallel (compose (pair f g) (projectL X Y)) f) (Parallel (compose (pair f g) (projectR X Y)) g) :=
  ⟨.refl f, .refl g⟩

def NPair_unique (h : Hom Z (tensor X Y)) (f : Hom Z X) (g : Hom Z Y)
    (l : Parallel (compose h (projectL X Y)) f) (r : Parallel (compose h (projectR X Y)) g) :
    Parallel h (pair f g) := ⟨fun x => liftEq (congrArg2 Prod.mk (l.1 x).2 (r.1 x).2), splitSum l.2 r.2⟩

-- On dual objects projections are injections. Swapping both sides of
-- pointwise equality transports the two product laws to coproducts.
def NCopair_beta {Z X Y} (f : Hom X Z) (g : Hom Y Z) :=
  let ⟨l, r⟩ := NPair_beta (reverseMap f) (reverseMap g)
  (swap l, swap r)
def NCopair_unique {Z X Y} (h : Hom (plus X Y) Z) (f : Hom X Z) (g : Hom Y Z) l r :=
  swap (NPair_unique (reverseMap h) (reverseMap f) (reverseMap g) (swap l) (swap r))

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
def flipSign := @ap _ _ (Option.map ε)
def signLE_reverse : signLE s t → signLE (Option.map ε t) (Option.map ε s) :=
  splitSum (fun h => .inr (.inr (flipSign h)))
    (splitSum (fun h => .inr (.inl (rev (flipSign h))))
      (fun h => .inl (flipSign h)))

def ofPolarity (s : Option θ) : (Polar : Type (u+1)) :=
  let side (t : Option θ) : Type u := bySign t (ULift Void) (ULift Void) (ULift Point)
  let clash : ∀ t, side t → side (Option.map ε t) → Void :=
    θ.phases (fun p _ => p.2) (fun _ r => r.2) (fun p _ => p.2)
  ⟨side s, side (Option.map ε s), clash s⟩
def Truth := ofPolarity (some .τ)
def ZeroObj := dual Truth
def PointMap s t := Hom (ofPolarity s) (ofPolarity t)
def pointUnit := ULift.up tick
def absurdPoint {A} (e : ULift Void) : A := abort e.2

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
  eq_ind θ .τ (fun s _ => s.choose Point Void) tick _ h
def epsilon_no_fix : ∀ s : θ, Refutation (Same s (ε s)) := θ.cases tau_ne_pi (fun h => tau_ne_pi (rev h))
def two := plus top top
def left : two.pos := .inl tick
def right : two.pos := .inr tick
def exchange : Hom two two := morphism (fun p => (ε p.1).choose left right) id
def points_distinct (h : Same left right) := tau_ne_pi (ap fst h)

def generators :=
  let moved : Refutation (Same (exchange.1 left) left) := fun h => points_distinct (rev h)
  let twice : Same ((compose exchange exchange).1 left) left := .refl
  let separated (h : IsSubSing (Lift top)) : Void :=
    let a : (Lift top).pos := ⟨Point, tick⟩
    eq_ind _ a (fun p _ => p.1) tick _ (h.1 a ⟨Void, tick⟩)
  let guarded s :=
    let X := StageGuard s s.succ top
    let p : X.pos := ⟨⟨.unit, 0, .refl⟩, tick⟩
    ((fun h : IsEmptyObj X => h.1 p), fun m : Hom X (StageGuard s s top) => StageGuard_irreflexive s (m.1 p).1.2)
  ((fun h : IsEmptyObj top => h.1 tick), (fun h : IsPosOnly bottom => h tick),
    (fun h : IsSubSing two => points_distinct (h.1 left right)),
    (moved, twice), separated, guarded)

def dualLift X : Prod (Same (Lift (dual X)).pos (dual (Lift X)).pos)
    (Same (Lift (dual X)).neg (dual (Lift X)).neg) := ⟨.refl, .refl⟩

/-! ## Universal maps and polarized interaction -/
def Hom.build (f : Hom X Y) (stable : DN Y.pos → Y.pos) (p : DN X.pos) :=
  stable (fun k => p (fun x => k (f.1 x)))
def Hom.kill (f : Hom X Y) (p : DN X.pos) : IsPosOnly Y :=
  fun r => p (fun x => Y.2.2 (f.1 x) r)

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

def Parallel.diff {f g h : Hom X Y} (p : Parallel f h) (q : Parallel g h) : Parallel f g :=
  ⟨fun x => chain (p.1 x) (rev (q.1 x)), fun r => chain (p.2 r) (rev (q.2 r))⟩

def Cone (a : Hom P X) (b : Hom P Y) :=
  ∀ {W} (f : Hom W X) (g : Hom W Y), Sigma (Hom W P) fun h =>
    Prod (Parallel (compose h a) f) (Prod (Parallel (compose h b) g)
      (∀ k, Parallel (compose k a) f → Parallel (compose k b) g → Parallel k h))

def tensor_cone X Y : Cone (projectL X Y) (projectR X Y) := fun f g =>
  ⟨pair f g, .refl _, .refl _, fun k => NPair_unique k f g⟩

def tensor_rigid (a : Hom P X) (b : Hom P Y) (h : Cone a b) :
    Sigma (Hom (tensor X Y) P) fun k =>
      Prod (Parallel (compose k (pair a b)) (identity _))
        (Parallel (compose (pair a b) k) (identity _)) :=
  let ⟨k,l,r,_⟩ := h (projectL X Y) (projectR X Y)
  let z := pair a b
  let uniq := (h a b).2.2.2
  ⟨k, ⟨fun x => PropLift.mk (congrArg2 Prod.mk (l.1 x).2 (r.1 x).2), splitSum l.2 r.2⟩,
    (uniq (compose z k)
      ⟨fun x => l.1 (z.1 x), fun y => ap z.2.1 (l.2 y)⟩
      ⟨fun x => r.1 (z.1 x), fun y => ap z.2.1 (r.2 y)⟩).diff (uniq (identity P) (.refl a) (.refl b))⟩

def chu_laws := (@Hom.build, @Hom.kill, @curry_beta, @curry_eta, tensor_cone, @tensor_rigid)

def top_subsingleton : IsSubSing top :=
  ⟨Cycle.single (Cycle.single .refl), fun r => abort r⟩

def noProductHom (W : Polar)
    (pack : Hom (tensor bottom bottom) bottom → Hom bottom W)
    (faithful : ∀ f g, Parallel (pack f) (pack g) → Parallel f g) : Void :=
  let f := projectL bottom bottom
  let g := projectR bottom bottom
  points_distinct ((faithful f g ⟨fun x => abort x, fun _ => top_subsingleton.1 _ _⟩).2 tick)

def IsEmptyObj.lift (h : IsEmptyObj X) : IsEmptyObj (Lift X) :=
  ⟨fun p => h.1 p.2, fun r => h.2 r.2⟩
def IsPosOnly.lift (h : IsPosOnly X) : IsPosOnly (Lift X) := fun r => h r.2
def top_positive : IsPosOnly top := id

def Composition (H : O → O → Type v) := ∀ {x y z}, H x y → H y z → H x z

def yoneda {O : Type u} {H : O → O → Type v} (a : O) (unit : H a a)
    (comp : Composition H)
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

def yoneda_full_faithful {H : O → O → Type v} (a b : O) (e : H a a) (comp : Composition H)
    (l : ∀ x (h : H a x), Same (comp e h) h)
    (r : ∀ p : H b a, Same (comp p e) p)
    (assoc : ∀ x y (h : H a x) (g : H x y) (p : H b a),
      Same (comp p (comp h g)) (comp (comp p h) g)) :=
  yoneda a e comp l (H b) (fun h p => comp p h) r assoc

-- Naturality at both identities identifies the same composite, so it suffices alone.
def polar_yoneda (A B : Polar) (α : ∀ X, Hom A X → Hom B X)
    (natural : ∀ X Y f (h : Hom X Y), Parallel (α Y (compose f h)) (compose (α X f) h)) :
    let represents (u : Hom B A) := ∀ X f, Parallel (α X f) (compose u f)
    Sigma (Hom B A) fun u => Prod (represents u) (∀ v, represents v → Parallel v u) :=
  ⟨α A (identity A), fun X f =>
    let l := natural X X f (identity X)
    let r := natural A X (identity A) f
    ⟨fun x => chain (rev (l.1 x)) (r.1 x), fun y => chain (rev (l.2 y)) (r.2 y)⟩,
   fun v hv => (NComp_unit_right v).diff (hv A (identity A))⟩

def Extends (q p : Option θ) := Sum (Same p none) (Same q p)
def ForcesNot (G : Option θ → Type) (p : Option θ) := ∀ q, Extends q p → Refutation (G q)

def split_forcing (s : θ) :
    let G := fun p => Same p (some s)
    let deny := ForcesNot G
    Prod (Prod (Refutation (G none)) (Refutation (deny none)))
      (Prod (Prod (G (some s)) (deny (some (ε s))))
        (∀ p, Sigma (Option θ) fun q => Prod (Extends q p) (Sum (G q) (deny q)))) :=
  let pick (t : θ) := Option.rec (motive := fun _ => θ) t id
  let neutral (h : Same none (some s)) := epsilon_no_fix s (ap (pick (ε s)) (rev h))
  let deny : ForcesNot (fun p => Same p (some s)) (some (ε s)) := fun _ e h =>
    epsilon_no_fix s (e.fold (fun k => ap (pick s) (rev k)) (fun k => ap (pick s) (chain (rev h) k)))
  let sides := @θ.cases (fun x => ∀ t, Sum (Same t x) (Same t (ε x)))
    (θ.cases (.inl refl) (.inr refl)) (θ.cases (.inr refl) (.inl refl)) s
  ⟨⟨neutral, fun h => h _ (.inl refl) refl⟩, ⟨refl, deny⟩,
   Option.rec ⟨some s, .inl refl, .inl refl⟩ fun t =>
    ⟨some t, .inr refl, (sides t).fold (fun h => .inl (ap some h)) (fun h => .inr (h.2 ▸ deny))⟩⟩

def universal_laws := (CountNat, @counting_rigidity, @nno_unique, @yoneda,
  @yoneda_full_faithful, polar_yoneda, split_forcing)

def Lifts (P : B → Type v) :=
  ∀ (X : Type) (b : X → B) (_ : ∀ x, P (b x)),
    Sigma (X → Sigma B P) fun m => Prod (∀ x, Same (m x).1 (b x))
      (∀ n : X → Sigma B P, (∀ x, Same (n x).1 (b x)) → ∀ x, Same (n x) (m x))

def unique_lifts (P : B → Type v) :
    Equivalent (Lifts P) (∀ b, Unique (P b)) :=
  ⟨fun lifts b p q =>
    let ⟨_, _, all⟩ := lifts Point (fun _ => b) (fun _ => p)
    let same (x : P b) := all (fun _ => ⟨b,x⟩) (fun _ => refl) tick
    let inj : ∀ t : Sigma B P, Same ⟨b,p⟩ t →
        ∀ h : Eq t.1 b, Same p (Eq.rec (motive := fun y _ => P y) t.2 h)
      | _, ⟨_, .refl _⟩, _ => .refl
    inj _ (chain (same p) (rev (same q))) rfl,
   fun thin _ b h =>
    let lift (t : Sigma B P) : ∀ x, Same t.1 x → ∀ p : P x, Same t ⟨x,p⟩
      | _, ⟨_, .refl _⟩, q => ap (Sigma.mk t.1) (thin _ t.2 q)
    ⟨fun x => ⟨b x,h x⟩, fun _ => refl, fun n r x => lift (n x) _ (r x) (h x)⟩⟩

def pullback {A B D : Type} (f : A → D) (g : B → D) :
    Lifts (fun z : Prod A B => Same (f z.1) (g z.2)) :=
  (unique_lifts _).2 fun _ ⟨.unit, _⟩ ⟨.unit, _⟩ => refl

def terminal_iso (H : O → O → Type v) (unit : ∀ a, H a a)
    (comp : Composition H) (a b : O)
    (toA : ∀ x, H x a) (ua : ∀ x, Unique (H x a))
    (toB : ∀ x, H x b) (ub : ∀ x, Unique (H x b)) :
    Sigma (H a b) fun f => Sigma (H b a) fun g =>
      Prod (Same (comp f g) (unit a)) (Prod (Same (comp g f) (unit b))
        (Prod (∀ k, Same k f) (∀ h, Same h g))) :=
  ⟨toB a, toA b, ua a _ _, ub b _ _, fun k => ub a k _, fun h => ua b h _⟩

def lifting_laws := (@unique_lifts, @pullback, @terminal_iso)

/-! ## Inference by identity and substitution -/

def Consequence (A : Type u) := (A → Type u) → A → Type u
def Consequence.Rules (C : Consequence A) :=
  Prod (∀ Γ a, Γ a → C Γ a)
    (∀ Γ Δ, (∀ a, Γ a → C Δ a) → ∀ b, C Γ b → C Δ b)

def Consequence.Models {A : Type u} (C : Consequence A) :=
  Sigma (A → Type u) fun M => ∀ a, C M a → M a

def Consequence.Satisfies {A : Type u} (M : A → (Polar : Type (u+1))) (Γ : A → Type u) :=
  ∀ a, Hom (evidence (Γ a)) (M a)

def Consequence.Represents {A : Type u} {I : Type (u+1)} (C : Consequence A)
    (view : I → A → (Polar : Type (u+1))) :=
  ∀ Γ a, Equivalent (C Γ a) (∀ i, Satisfies (view i) Γ → (view i a).pos)

def Consequence.canonical (C : Consequence A) (i : Models C) (a : A) := evidence (i.1 a)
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

-- Identity transport tests implication on every closed context.
def Consequence.inclusion {C D : Consequence A} (h : Rules C) (k : Rules D) :
    Equivalent (∀ Γ a, C Γ a → D Γ a) (∀ M : Models D, ∀ a, C M.1 a → M.1 a) :=
  let t := transport h k id
  ⟨fun e => t.1 fun Γ Δ p b x => k.2 Γ Δ p b (e Γ b x),
   fun e Γ => t.2 e Γ Γ (k.1 Γ)⟩

/-! ## Recognizing finite constructions by the relations they preserve -/
def Formula (C B : Type u) (I : Type) : Nat → Type u :=
  ind (Sum C I) fun _ X => Sum X (Prod B (Prod X X))

def Formula.run (c : C → A) (b : B → A → A → A) :
    ∀ n, Formula C B I n → (I → A) → A :=
  ind (splitSum (fun k _ => c k) (fun i x => x i)) fun _ go =>
    splitSum go (fun p x => b p.1 (go p.2.1 x) (go p.2.2 x))

def Formula.Tree (C B : Type u) (I : Type) := Sigma Nat (Formula C B I)
def Formula.read (c : C → A) (b : B → A → A → A) (x : I → A) (p : Tree C B I) :=
  run c b p.1 p.2 x

-- Pad both trees to a common depth without changing evaluation.
def Formula.combine {B : Type u} (k : B) (p q : Tree C B I) :=
  let Ext (t : Tree C B I) n := Sigma (Formula C B I n) fun r =>
      ∀ (A : Type u) c b (x : I → A), Same (run c b _ r x) (read c b x t)
  let pad (t) : ∀ m, Ext t (add m t.1) :=
    ind ⟨t.2,fun _ _ _ _ => refl⟩ fun _ r => ⟨.inl r.1,r.2⟩
  let a := pad p q.1
  let z : Ext q (add q.1 p.1) :=
    (add_comm p.1 q.1).2 ▸ pad q p.1
  let t : Tree C B I := ⟨(add q.1 p.1).succ,.inr (k,a.1,z.1)⟩
  (t, fun (A : Type u) (c : C → A) (b : B → A → A → A) (x : I → A) =>
    (⟨.unit,congrArg2 (b k) (a.2 A c b x).2 (z.2 A c b x).2⟩ : Same _ _))

def Formula.node (k : B) (p q : Tree C B I) := (combine k p q).1

def Formula.Writes (c : C → A) (b : B → A → A → A) (f : (I → A) → A) :=
  Sigma (Tree C B I) fun p => ∀ x, Same (read c b x p) (f x)

def Formula.Closed {C B J A : Type u} (c : C → A) (b : B → A → A → A) (R : (J → A) → Type u) :=
  Prod (∀ v w, R v → (∀ j, Same (v j) (w j)) → R w)
    (Prod (∀ k, R (fun _ => c k)) (∀ k v w, R v → R w → R (fun j => b k (v j) (w j))))

-- For the converse, take the relation of all expressible functions.
def Formula.recognize {C B : Type u} {I : Type} {A : Type u} (c : C → A) (b : B → A → A → A) (f : (I → A) → A) :
    Equivalent (Writes c b f) (∀ (J : Type u) (R : (J → A) → Type u), Closed c b R →
      ∀ x : J → I → A, (∀ i, R (fun j => x j i)) → R (fun j => f (x j))) :=
  ⟨fun ⟨⟨n,e⟩,h⟩ _ R ⟨transport,seed,step⟩ x cols =>
    let holds : ∀ k (p : Formula C B I k), R (fun j => run c b k p (x j)) :=
      ind (splitSum seed cols) fun _ ih => splitSum ih (fun p => step p.1 _ _ (ih p.2.1) (ih p.2.2))
    transport _ _ (holds n e) (fun j => h (x j)),
   fun preserve => preserve _ (Writes c b)
     ⟨fun _ _ ⟨p,h⟩ k => ⟨p,fun x => chain (h x) (k x)⟩,
      fun k => ⟨⟨0,.inl k⟩,fun _ => refl⟩,fun k _ _ ⟨p,g⟩ ⟨q,h⟩ =>
        ⟨(combine k p q).1,fun x => chain ((combine k p q).2 A c b x)
          (PropLift.mk (congrArg2 (b k) (g x).2 (h x).2))⟩⟩
     id (fun i => ⟨⟨0,.inr i⟩,fun _ => refl⟩)⟩

def Formula.simulates {C B E D A : Type u} (c : C → A) (b : B → A → A → A)
    (e : E → A) (d : D → A → A → A) :
    Equivalent (∀ (I : Type) (f : (I → A) → A), Writes e d f → Writes c b f)
      (∀ (J : Type u) (R : (J → A) → Type u), Closed c b R → Closed e d R) :=
  ⟨fun convert J R h =>
    let constant k := convert Void (fun _ => e k) ⟨⟨0,.inl k⟩,fun _ => refl⟩
    let op k := convert θ (fun x => d k (x .τ) (x .π))
      ⟨⟨1,.inr (k,Sum.inr θ.τ,Sum.inr θ.π)⟩,fun _ => refl⟩
    ⟨h.1, fun k => (recognize c b _).1 (constant k) J R h (fun _ => abort) (fun i => abort i),
      fun k v w u t => (recognize c b _).1 (op k) J R h
        (fun j s => s.choose (v j) (w j)) (θ.cases u t)⟩,
   fun transfer _ f g => (recognize c b f).2 fun J R h =>
     (recognize e d f).1 g J R (transfer J R h)⟩

/-! ## Uniform actions on arbitrary interpretations -/
def Formula.Action (C B : Type u) (I : Type) :=
  ∀ A : Type u, (C → A) → (B → A → A → A) → (I → A) → A
def Formula.Natural {C : Type u} (F : Action C B I) :=
  ∀ (A D : Type u) c b e d
    (h : A → D), (∀ k, Same (h (c k)) (e k)) → (∀ k s t, Same (h (b k s t)) (d k (h s) (h t))) →
    ∀ x y, (∀ i, Same (h (x i)) (y i)) → Same (h (F A c b x)) (F D e d y)

def Formula.test (F : Action C B I) : Tree C B I :=
  F _ (fun k => ⟨0,.inl k⟩) node (fun i => ⟨0,.inr i⟩)

-- Evaluate once in the free algebra.
def Formula.uniform (F : Action C B I) :
    Equivalent (Natural F) (Sigma (Tree C B I) fun p =>
      ∀ A c b x, Same (read c b x p) (F A c b x)) :=
  ⟨fun h =>
    ⟨test F,fun A c b x =>
      h (Tree C B I) A (fun k => ⟨0,.inl k⟩) node c b (read c b x)
        (fun _ => refl) (fun k p q => (combine k p q).2 A c b x) (fun i => ⟨0,.inr i⟩) x (fun _ => refl)⟩,
   fun ⟨p,w⟩ A D c b e d h constants operations x y inputs =>
    let eval : ∀ n (t : Formula C B I n), Same (h (run c b n t x)) (run e d n t y) :=
      ind (splitSum constants inputs) fun _ ih => splitSum ih fun q =>
        chain (operations q.1 _ _) (PropLift.mk (congrArg2 (d q.1) (ih q.2.1).2 (ih q.2.2).2))
    chain (rev (ap h (w A c b x))) (chain (eval p.1 p.2) (w D e d y))⟩

def Formula.determine (F G : Action C B I) (f : Natural F) (g : Natural G) :
    Equivalent (Same (test F) (test G))
      (∀ A c b x, Same (F A c b x) (G A c b x)) :=
  ⟨fun eq A c b x => chain (rev (((uniform F).1 f).2 A c b x))
      (chain (ap (read c b x) eq) (((uniform G).1 g).2 A c b x)),
    fun h => h _ _ _ _⟩

def step_action (F : ∀ X : Type, (X → X) → X → X) :=
  ∀ (X Y : Type) (s : X → X) (t : Y → Y) (h : X → Y),
    (∀ x, Same (h (s x)) (t (h x))) → ∀ x, Same (h (F X s x)) (F Y t (h x))
def step_count (F : ∀ X : Type, (X → X) → X → X) :
    let agrees := fun i => ∀ X s x, Same (F X s x) (nno_rec X x s i)
    Equivalent (step_action F)
      (Sigma Nat fun n => Prod (agrees n) (∀ m, agrees m → E m n)) :=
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

def Formula.independence (C B : θ → Type)
    (num : ∀ s, Arith C B (fun _ => digit s))
    (ops : ∀ s, Arith C B (fun x => op s (x .τ) (x .π))) :
    Prod (∀ s, C s) (∀ s, B s) :=
  -- On the diagonal at one, zero needs a zero and growth needs addition.
  let probe (R : Nat → Type) (a) (r : R a) (seed : ∀ s, C s → R (digit s))
      (step : ∀ s, B s → ∀ x y, R x → R y → R (op s x y))
      {f} (w : Arith C B f) : R (f (fun _ => a)) :=
    (recognize _ _ f).1 w Nat (fun x => R (x a))
      ⟨fun _ y p e => ((e a).2 ▸ p : R (y a)), fun k => seed k.1 k.2,
       fun k x y => step k.1 k.2 (x a) (y a)⟩ (fun n _ => n) (fun _ => r)
  let ok := tick
  let S : Nat → Type := ind (C .π) fun n _ => ind (motive := fun _ => Type) Point (fun _ _ => B .τ) n
  let sum : B .τ → ∀ x y, S x → S y → S (add x y)
    | _,0,_,_,q => q
    | _,.succ n,0,p,_ => (add_zero_r n.succ).2.symm ▸ p
    | k,.succ i,.succ j,_,_ => (add_succ_r i.succ j).2.symm ▸ k
  let prod : ∀ x y, S x → S y → S (mul x y)
    | 0,_,p,_ => p
    | .succ i,0,_,q => (mul_zero_r i.succ).2.symm ▸ q
    | 1,j,_,q => (mul_one_l j).2.symm ▸ q
    | .succ (.succ i),1,p,_ => (mul_one_r i.succ.succ).2.symm ▸ p
    | .succ (.succ _),.succ (.succ _),p,_ => p
  let observe := @probe S 1 ok (θ.cases (fun _ => ok) id) (θ.cases sum (fun _ => prod))
  let T : Nat → Type := ind Point fun _ _ => C .τ
  let present {n} (p : C .τ) : T n := ind (motive := T) ok (fun _ _ => p) n
  let closed : ∀ s, B s → ∀ x y, T x → T y → T (op s x y)
    | s,_,0,0,_,_ => θ.cases (P := fun s => T (op s 0 0)) ok ok s
    | _,_,.succ _,_,p,_ => present p
    | _,_,0,.succ _,_,q => present q
  let one := probe T 0 ok (θ.cases id (fun _ => ok)) closed (num .τ)
  let affine (v : Nat → Nat) := E (add (v 0) (v 2)) (add (v 1) (v 1))
  let shuffle a b c d := chain (add_assoc a b (add c d)) (chain (ap (add a) (add_swap b c d))
    (rev (add_assoc a c (add b d))))
  let R (x) := Sum (B .π) (affine x)
  let times := (recognize _ _ _).1 (ops .π) Nat R
    ⟨fun _ _ p h => p.fold .inl fun l =>
       .inr (chain (rev (binary add (h 0) (h 2))) (chain l (binary add (h 1) (h 1)))),
     fun _ => .inr refl, fun k => θ.cases (P := fun s => B s → ∀ x y, R x → R y → R (fun j => op s (x j) (y j)))
       (fun _ _ _ p q => p.fold .inl fun u => q.fold .inl fun v =>
         .inr (chain (shuffle _ _ _ _) (chain (binary add u v) (shuffle _ _ _ _))))
       (fun b _ _ _ _ => .inl b) k.1 k.2⟩ (fun n _ => n) (fun _ => .inr refl)
  ⟨θ.cases one (observe (num .π)),θ.cases (observe (ops .τ))
    (times.fold id fun e => clash (ap pred_nat (ap pred_nat e)).2)⟩

/-! ## Reflection -/
def tau_of_not_pi : ∀ b : θ, Refutation (Same b .π) → Same b .τ :=
  θ.cases (fun _ => .refl) (fun deny => abort (deny .refl))
def verified (check : Nat → θ) R
    (refute : Sigma Nat (fun n => Same (check n) .π) → R) (deny : Refutation R) n :=
  tau_of_not_pi (check n) (fun h => deny (refute ⟨n, h⟩))
def Staged.reflect (_ : StageLT s t) (p : Staged s P) : Staged t P := mk p.proof

def asLater : StageLT s t → LE s.succ t
  | ⟨g, h⟩ => ⟨g, chain (add_succ_r g s) h⟩
def Binding t (p : Staged s P) :=
  Sigma (StageLT s t) fun later => Same (Staged.reflect later p).proof p.proof

def binding_exact t (p : Staged s P) :
    Equivalent (Binding t p) (StageLT s t) := ⟨fst, fun gap => ⟨gap, .refl⟩⟩

def Staged.next (p : Staged s P) : Staged s.succ P := reflect ⟨0, .refl⟩ p

def reflectHQ (p : P) := (atFive p).next.liftProof
def ftn1_root := ftn_theorem_staged.next.next.proof

def hq_compass := reflectHQ ftn2_compass_sos
def hq_s4 := reflectHQ ftn2_s4_refolds
def hq_laver := reflectHQ ftn2_laver_self_dist
def hq_hopf := reflectHQ ftn2_hopf_s1_fiber
def hq_sink := reflectHQ ftn2_lyap_sink_sos

def ftn_v2_stage6_core :=
  (ftn1_root, (atZero k4_1plus3_prime_above_9_4,
    hq_compass, hq_s4, hq_laver, hq_hopf, hq_sink, hurwitz_laws,
    atZero HQ.action_exists, atZero @HQ.action_forced), evidence Type)
def ref_stage6 := (atStage 6 ftn_v2_stage6_core).next.proof

def polarClosure (X : Polar) (p : X.pos) :=
  ((fun m : Hom X (dual X) => X.2.2 p (m.1 p)), (morphism (fun _ => p) (fun _ => p) : Hom (dual X) X))

def ftn_v2_theorem := (ref_stage6, polarClosure top tick)
def ftn_v2_explosion := ftn_v2_theorem.2.2
def closure := (atStage 7 ftn_v2_theorem).next.proof
def fromSix (p : P) := (atStage 6 p).next.next.proof
def irreducible := fromSix generators
def elevator := fromSix dualLift
def pi01 := fromSix verified
def scaffold_witnesses := (irreducible, closure, elevator, pi01)

def lift_witnesses (X : Polar) := (@Prod.mk _ X.pos X.pos, @Prod.mk _ X.neg X.pos)
def downward_refutation_collapse X (deny : IsPosOnly (Lift X)) : IsPosOnly X :=
  fun r => deny (X.pos, r)
def downward_pi01_collapse b (h : DN (ULift (Same b θ.τ))) :=
  tau_of_not_pi b (fun e => h (fun p => tau_ne_pi (chain (rev p.2) e)))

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
    lt_then_le ⟨hi.1,up hi.2⟩ (asLater (grow n))
  let bound : ∀ n, LE n (size n) := ind ⟨size 0, add_zero_r _⟩ (fun _ h => asLater (next h))
  let read i n := bits (walk n) i
  let later i n (h : LT i (size n)) : ∀ d, Prod (LT i (size (add d n))) (Same (read i (add d n)) (read i n)) :=
    ind ⟨h, refl⟩ fun _ r =>
      ⟨next ⟨r.1.1.succ, r.1.2⟩, chain (keep _ i r.1) r.2⟩
  let hit i := next (bound i)
  ⟨fun i => read i i.succ, hit, fun n i h =>
    chain (rev (later i i.succ (hit i) n).2) ((add_comm i.succ n).2 ▸ (later i n h i.succ).2)⟩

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
  let trace (choose : Nat → P → θ) : Nat → P := ind root fun n p => step n p (choose n p)
  let realize (choose : Nat → P → θ) :
      Sigma Branch fun y => Prod (Through length bits D y) (∀ n, Same (y (length (trace choose n))) (choose n (trace choose n))) :=
    let w := trace choose
    let adv n := fork n (w n) (choose n (w n))
    let ⟨y, bound, keep⟩ := fusion length bits w (fun n => (adv n).1) (fun n => (adv n).2.1)
    ⟨y, (fun n => ⟨w n.succ, (adv n).2.2.2, bound n, keep n.succ⟩),
      fun n => chain (keep n.succ _ (adv n).1) (adv n).2.2.1⟩
  let decode (y : Branch) n := y (length (trace (fun _ p => y (length p)) n))
  ⟨decode, fun x =>
    let ⟨y, meets, read⟩ := realize (fun n _ => x n)
    let recover p := y (length p)
    let sync : ∀ n, Same (trace (fun _ => recover) n) (trace (fun k _ => x k) n) :=
      ind refl fun n ih => chain (ap (fun p => step n p (recover p)) ih) (ap (step n _) (read n))
    ⟨y, meets, fun n => chain (ap recover (sync n)) (read n)⟩,
   fun e =>
    let take n p := ε (e n (length p))
    let ⟨y, meets, read⟩ := realize take
    ⟨y, meets, fun n => ⟨length (trace take n), fun eq => epsilon_no_fix _ (chain eq (read n))⟩⟩⟩

def Prefix := Prod Nat Branch
def selectBit (d : Sum P (Refutation P)) (a b : θ) :
    Sigma θ fun c => Prod (P → Same c a) (Refutation P → Same c b) :=
  d.fold (fun h => ⟨a, fun _ => refl, fun f => abort (f h)⟩)
    (fun f => ⟨b, fun h => abort (f h), fun _ => refl⟩)
def Prefix.set (p : Prefix) b i := selectBit (nat_dec i p.1) b (p.2 i)
def Prefix.push (p : Prefix) (b : θ) : Prefix := (p.1.succ, fun i => (p.set b i).1)
def Prefix.hit (p : Prefix) b := (p.set b p.1).2.1 refl
def Prefix.keep (p : Prefix) b i (l : LT i p.1) := (p.set b i).2.2 (lt_ne l)

-- A specified extension for each dense requirement leaves enough room for every binary code.
def denseFrontier (D : Nat → Prefix → Type)
    (dense : ∀ n p, Sigma Prefix fun q => Prod (LE p.1 q.1)
      (Prod (Follows (fun r : Prefix => r.1) (fun r => r.2) q.2 p) (D n q))) :=
  let step n p b := dense n (Prefix.push p b)
  splitFrontier (fun p : Prefix => p.1) (fun p => p.2) D (0, fun _ => θ.τ) (fun n p b => (step n p b).1)
    fun n p b =>
      let ⟨le, keep, ok⟩ := (step n p b).2
      ⟨lt_then_le ⟨0,refl⟩ le,
       fun i l => chain (keep i ⟨l.1.succ,up l.2⟩) (p.keep b i l),
       chain (keep p.1 ⟨0,refl⟩) (p.hit b), ok⟩

-- Removing any listed family leaves a pointwise copy of the whole binary space.
def cohenEscape (e : Nat → Branch) :
    SplitFamily (fun y => ∀ n, Sigma Nat fun i => Not0 (Same (e n i) (y i))) :=
  let D n (q : Prefix) := Sigma Nat fun i => Prod (LT i q.1) (Not0 (Same (e n i) (q.2 i)))
  let ⟨decode, encode, avoid⟩ := denseFrontier D fun n p =>
    let b := ε (e n p.1)
    ⟨Prefix.push p b, ⟨1,refl⟩, p.keep b,
      p.1, ⟨0,refl⟩, fun h => epsilon_no_fix _ (chain h (p.hit b))⟩
  let off {y} (h : Through (fun p : Prefix => p.1) (fun p => p.2) D y) n :
      Sigma Nat fun i => Not0 (Same (e n i) (y i)) :=
    let ⟨_, ⟨i, l, ne⟩, _, keep⟩ := h n
    ⟨i, fun k => ne (chain k (keep i l))⟩
  ⟨decode, (fun x => let ⟨y,h,q⟩ := encode x; ⟨y,off h,q⟩),
    fun f => let ⟨y,h,q⟩ := avoid f; ⟨y,off h,q⟩⟩

-- An observer confined to a set of rows misses a fresh bit in one step.
def supportEscape (J : I → Type v) (i : I) (fresh : Refutation (J i))
    (dec : ∀ j, Sum (Same j i) (Refutation (Same j i)))
    (read : (I → Branch) → θ)
    (support : ∀ x y, (∀ j, J j → ∀ k, Same (x j k) (y j k)) → Same (read x) (read y))
    (n : Nat) (p : I → Branch) :
    Sigma (I → Branch) fun q => Prod (∀ j k, LT k n → Same (q j k) (p j k))
      (Not0 (Same (read q) (q i n))) :=
  let bit j k := selectBit (dec j) ((Prefix.push (n,p j) (ε (read p))).2 k) (p j k)
  let q j k := (bit j k).1
  let fixed j (hj : J j) k := rev ((bit j k).2.2 fun e => fresh (e.2 ▸ hj))
  let hit := chain ((bit i n).2.1 refl) (Prefix.hit (n,p i) _)
  ⟨q, fun j k l => (dec j).fold
    (fun h => chain ((bit j k).2.1 h) (Prefix.keep (n,p j) _ k l)) ((bit j k).2.2),
    fun h => epsilon_no_fix _ (chain (support p q fixed) (chain h hit))⟩

/-! ## Capacity of a universe lift -/
def Carries (A : Type u) (B : Type v) :=
  Sigma (B → Option A) fun read => ∀ a, Sigma B fun b => Same (read b) (some a)
def Carries.identity (A : Type u) : Carries A A := ⟨some, fun a => ⟨a,refl⟩⟩
def Carries.compose (f : Carries A B) (g : Carries B C) : Carries A C :=
  let run := Option.rec (motive := fun _ => Option A) none f.1
  ⟨fun c => run (g.1 c), fun a =>
    let ⟨b,h⟩ := f.2 a
    let ⟨c,k⟩ := g.2 b
    ⟨c, chain (ap run k) h⟩⟩
def Carries.allData (A B : Type u) :
    Equivalent (Carries A B) (∀ T : Type u, Carries T A → Carries T B) :=
  ⟨fun h _ g => compose g h, fun h => h A (identity A)⟩

-- No small family contains a copy of the predicates on its total space.
def Carries.noSmallFamily (A : Type u) (F : A → Type u) :
    Sigma (Type u) fun X => ∀ a, (i : X → F a) → (∀ x y, Eq (i x) (i y) → Eq x y) → Void :=
  let S := Sigma A F
  ⟨S → Prop, fun a i inj =>
    let d (s : S) := ∀ (e : Eq s.1 a) p, Eq (i p) (cast (congrArg F e) s.2) → Not (p s)
    let n : Not (d ⟨a,i d⟩) := fun h => h rfl d rfl h
    False.elim (n fun _ p e h => n (inj p d e ▸ h))⟩

def Carries.noSmallUniverse (A : Type u) : Refutation (Carries (Type u) A) :=
  fun h =>
    let unpack := Option.rec (motive := fun _ => Type u) A id
    let ⟨X,miss⟩ := noSmallFamily A (fun a => unpack (h.1 a))
    let ⟨a,hit⟩ := h.2 X
    let eq : Eq (unpack (h.1 a)) X := congrArg unpack hit.2
    (eq ▸ miss a) id (fun _ _ e => e)

def Carries.tagged (A : Type u) :=
  let B := Prod (Type u) A
  let tag : Carries A B := ⟨fun p => some p.2, fun a => ⟨⟨A,a⟩,refl⟩⟩
  let exposes : Equivalent (Carries (Type u) B) A :=
    ⟨fun h => (h.2 A).1.2, fun a => ⟨fun p => some p.1, fun X => ⟨⟨X,a⟩,refl⟩⟩⟩
  let back : Equivalent (Carries B A) (Refutation A) :=
    ⟨fun h a => noSmallUniverse A (compose (exposes.2 a) h), fun n => ⟨fun _ => none, fun p => abort (n p.2)⟩⟩
  (tag, exposes, back)

def Carries.diagonal (A : Type u) (h : Carries (A → Prop) A) : Void :=
  let row := Option.rec (motive := fun _ => A → Prop) (fun _ => False) id
  let ⟨x, e⟩ := h.2 (fun a => Not (row (h.1 a) a))
  let opposite := congrArg (fun o => row o x) e.2
  let n := fun p : row (h.1 x) x => cast opposite p p
  False.elim (n (cast opposite.symm n))

def Carries.noLast (A : Type u) :
    Sigma (Type u) fun B => Prod (Carries A B) (Prod (Refutation (Carries B A))
      (Prod (Carries (A → Prop) B) (Refutation (Carries (A → Prop) A)))) :=
  let B := Sum A (A → Prop)
  let old : Carries A B := ⟨fun b => b.fold some (fun _ => none), fun a => ⟨.inl a,refl⟩⟩
  let new : Carries (A → Prop) B := ⟨fun b => b.fold (fun _ => none) some, fun p => ⟨.inr p,refl⟩⟩
  ⟨B, old, fun back => diagonal A (compose new back), new, diagonal A⟩

def Carries.wrapper (A : Type u) :
    let B := (ULift A : Type (max u v))
    Prod (Carries A B) (Carries B A) :=
  ⟨⟨fun x => some x.2, fun a => ⟨⟨.unit,a⟩,refl⟩⟩,
    ⟨fun a => some ⟨.unit,a⟩, fun ⟨.unit,a⟩ => ⟨a,refl⟩⟩⟩

def liftCapacity (X : Polar) :=
  (Carries.tagged X.pos, Carries.tagged X.neg)

def pi01_collapse :=
  let Laws := Type _
  let U : Laws := Type _
  let collapse (check : Nat → θ) (h : DN (ULift (∀ n, Same (check n) .τ) : U)) n :=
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

def pillars := atStage 8 ftn_v2_4pillar_theorem
def laterPillars t (gap : StageLT 8 t) := (gap, Staged.reflect gap pillars)
def recoverPillars t (gap : StageLT 8 t) :
    Eq (laterPillars t gap).2.proof ftn_v2_4pillar_theorem := Eq.refl _

/-! ## Stage laws -/
def Stages.Judgment (A : Type) := Nat → Sum A Nat → Type
def Stages.Safe (H : A → Type) (D : Judgment A) s := ∀ a, Not0 (H a) → Not0 (D s (.inl a))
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

def Stages.Fresh (D : Judgment A) s t c := Prod (D t c) (Not0 (D s c))
def Stages.Grows (D : Judgment A) := ∀ s : Nat, Sigma _ (Fresh D s s.succ)
def Stages.Requirements H (D : Judgment A) :=
  Prod (Admissible H D) (Prod (Complete H D) (Prod (Stable D) (Grows D)))
def Stages.safe (h : Sound H D) s : Safe H D s := fun a f p => f (h s (.inl a) p)

def Stages.gap (p : Persistent D) (h : Fresh D s t c) : LT s t :=
  let deny l : LT s t := abort (h.2 (p t s l c h.1))
  (natCompare t s).fold (fun l => deny ⟨l.1.succ,l.2⟩) (fun e => deny ⟨0,e⟩) id

def Stages.upperBound (h : Admissible H D) : Included D (Derives H) :=
  fun t => splitSum (fun a => h.1 t (.inl a)) (fun s d => gap h.2.1 ⟨d,h.2.2 s⟩)

-- Stability excludes atoms. Every earlier certificate has already appeared.
def Stages.first {D : Judgment A} (p : Persistent D) (n : NoSelf D) (b : Stable D) (g : Grows D) :=
  strong_ind (fun k => ∀ c, Fresh D k k.succ c → N.Same c (.inr k)) fun k ih =>
    splitSum (fun a h => abort (h.2 (b _ k a h.1))) fun r h =>
      (split_le r k (lt_succ_le r k (gap p ⟨h.1,n r⟩))).fold (ap Sum.inr) fun l =>
        let ⟨c,d⟩ := g r
        abort (h.2 (p _ k (asLater l) _ ((ih r l c d).2 ▸ d.1)))

def Stages.clock (p : Persistent D) (n : NoSelf D) (b : Stable D) (g : Grows D)
    s t : Equivalent (D t (.inr s)) (LT s t) :=
  let ⟨c,h⟩ := g s
  ⟨fun d => gap p ⟨d,n s⟩, fun l => p _ t (asLater l) _ ((first p n b g s c h).2 ▸ h.1)⟩

def Stages.characterize (h : Requirements H D) : Same D (Derives H) :=
  let ⟨adm, complete, stable, grows⟩ := h
  ⟨upperBound adm, fun t => splitSum
    (fun a d => stable _ t a (complete (.inl a) d).2)
    (fun s => (clock adm.2.1 adm.2.2 stable grows s t).2)⟩

def Stages.meets {H} {D : Judgment A} (h : Same D (Derives H)) : Requirements H D :=
  let ⟨read, write⟩ := h
  let atom t a := read t (.inl a)
  let stable : Stable D := fun s t a d => write t _ (atom s a d)
  let persist : Persistent D := fun s t e => splitSum (stable s t) fun r d =>
    write t (.inr r) (lt_then_le (read s (.inr r) d) e)
  let deny : NoSelf D := fun s d => StageGuard_irreflexive s (read s (.inr s) d)
  let next (s : Nat) := write s.succ (.inr s) ⟨0, .refl⟩
  ⟨⟨fun t => splitSum (atom t) (fun s _ a f d => f (atom s a d)), persist, deny⟩,
    splitSum (fun a e => ⟨0, write 0 (.inl a) e⟩) (fun s _ => ⟨Nat.succ s, next s⟩),
    stable, fun s => ⟨.inr s, next s, deny s⟩⟩

def Stages.realized (H : A → Type) : Requirements H (Derives H) := meets ⟨fun _ _ => id, fun _ _ => id⟩

def Stages.exact (m : Maximal H D) : Same D (Derives H) :=
  ⟨upperBound m.1, m.2 _ (realized H).1 (upperBound m.1)⟩

def Stages.maximalIff : Equivalent (Maximal H D) (Requirements H D) :=
  ⟨fun m => meets (exact m),
   fun h => ⟨h.1, fun _ a _ t c d => (characterize h).2 t c (upperBound a t c d)⟩⟩

def Stages.agreement (d : Maximal H D) (v : Maximal H V) : Same D V :=
  ⟨fun t c p => (exact v).2 t c ((exact d).1 t c p), fun t c p => (exact d).2 t c ((exact v).1 t c p)⟩

def Stages.unavoidable t (c : Sum A Nat) :
    Equivalent (∀ H (D : Judgment A), Maximal H D → D t c) (Derives (fun _ => Void) t c) :=
  let raise (H : A → Type) : Included (Derives (fun _ => Void)) (Derives H) :=
    fun _ => splitSum (fun _ => abort) (fun _ => id)
  ⟨fun h => h _ _ (maximalIff.2 (realized _)), fun e H _ m => (exact m).2 t c (raise H t c e)⟩

def Stages.Previous (D : Judgment A) (a : A) : Nat → Type := ind Void (fun k _ => D k (.inl a))
def Stages.Step (H : A → Type) (D : Judgment A) : Judgment A := fun t =>
  splitSum (fun a => Sum (H a) (Previous D a t)) (fun s => Prod (LT s t) (Safe H D s))

def Stages.reference (H : A → Type) : Same (Derives H) (Step H (Derives H)) :=
  ⟨fun _ => splitSum (fun _ => .inl) (fun _ l => ⟨l, fun _ f => f⟩),
   fun t => splitSum (fun a d => d.fold id
     (indAt (fun k => Previous (Derives H) a k → H a) t abort (fun _ _ => id))) (fun _ q => q.1)⟩

def Stages.verifier {H} {D V : Judgment A} (rule : Same D (Step H D)) (publicProof : Same V D) : Same V (Derives H) :=
  let read a : ∀ t, D t (.inl a) → H a := ind
    (fun d => (rule.1 0 (.inl a) d).fold id abort)
    (fun k ih d => (rule.1 k.succ (.inl a) d).fold id ih)
  let ⟨proof, publish⟩ := publicProof
  let write t c d := publish t c (rule.2 t c d)
  ⟨fun t => splitSum (fun a d => read a t (proof t (.inl a) d)) (fun s d => (rule.1 t _ (proof t (.inr s) d)).1),
   fun t => splitSum (fun a d => write t (.inl a) (.inl d))
     (fun s d => write t (.inr s) ⟨d, fun a f p => f (read a s p)⟩)⟩

def Stages.recoverOrder (p : Persistent D) (g : Grows D) s t :
    Equivalent (LT s t) (Sigma _ (Fresh D s t)) :=
  ⟨fun l => let ⟨c,h,f⟩ := g s
            ⟨c,p _ t (asLater l) c h,f⟩,
   fun h => gap p h.2⟩

def Stages.openAtEveryStage (a : Sound H D) (n : NoSelf D) s :
    Sigma _ fun c => Prod (Truth H D c) (Not0 (D s c)) := ⟨.inr s,safe a s,n s⟩

def Stages.sameEventually (a : Sound H D) (b : Complete H D) (u : Sound H V) (v : Complete H V) :
    ∀ c, Equivalent (Sigma Nat fun t => D t c) (Sigma Nat fun t => V t c) :=
  splitSum (fun x => ⟨fun h => v _ (a _ (.inl x) h.2), fun h => b _ (u _ (.inl x) h.2)⟩)
    (fun s => ⟨fun _ => v (.inr s) (safe u s), fun _ => b (.inr s) (safe a s)⟩)

def Stages.oneNewClaim (m : Maximal H D) (s : Nat) c :
    Equivalent (Fresh D s s.succ c) (N.Same c (.inr s)) :=
  let ⟨⟨_,p,n⟩,_,b,g⟩ := maximalIff.1 m
  ⟨first p n b g s c, fun e => e.2.symm ▸ (Prod.mk ((exact m).2 s.succ (.inr s) ⟨0,refl⟩) (n s))⟩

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
def Stages.Atom (K : B → Type) P (x : Sum B Nat) :=
  Sigma B fun b => Prod (N.Same x (.inl b)) (Equivalent P (K b))
def Stages.Translation (H : A → Type) (K : B → Type) (f : Sum A Nat → Sum B Nat) :=
  Prod (∀ a, Atom K (H a) (f (.inl a))) (∀ s, N.Same (f (.inr s)) (.inr s))

-- Compare both histories through their canonical presentations.
def Stages.change (d : Same D X) (v : Same V Y) (h : Agrees D V r f) : Agrees X Y r f :=
  fun t c => ⟨fun p => v.1 _ _ ((h t c).1 (d.2 t c p)),fun p => d.1 t c ((h t c).2 (v.2 _ _ p))⟩

def Stages.rigidity {H : A → Type} {K : B → Type} (d : Maximal H D) (v : Maximal K V)
    (r : Nat → Nat) (onto : ∀ t, Sigma Nat fun s => E (r s) t) f :
    Equivalent (Agrees D V r f) (Prod (∀ t, E (r t) t) (Translation H K f)) :=
  ⟨fun h =>
    let w := change (exact d) (exact v) h
    let fixed := clockRigid r onto fun s t l =>
      gap v.1.2.1 (c := f (.inr s)) ⟨(h t _).1 ((exact d).2 t (.inr s) l),
        fun x => d.1.2.2 s ((h s _).2 x)⟩
    let same t c := cast (congrArg (fun u => Equivalent (Derives H t c) (Derives K u (f c)))
      (fixed t).2) (w t c)
    let atom a : ∀ x, (∀ t, Equivalent (H a) (Derives K t x)) → Atom K (H a) x :=
      splitSum (fun b e => ⟨b,refl,e 0⟩)
        (fun s e => abort (lt_ne ((e s).1 ((e s.succ).2 ⟨0,refl⟩)) refl))
    let ref := maximalIff.2 (realized K)
    ⟨fixed, fun a => atom a _ (fun t => same t (.inl a)), fun s =>
      (oneNewClaim ref s _).1 ⟨(same s.succ (.inr s)).1 ⟨0,refl⟩,
        fun x => lt_ne ((same s (.inr s)).2 x) refl⟩⟩,
   fun ⟨fixed,atoms,cert⟩ => change (swap (exact d)) (swap (exact v)) fun t c =>
    let same : ∀ x, Equivalent (Derives H t x) (Derives K t (f x)) :=
      splitSum (fun a => (atoms a).2.1.2.symm ▸ (atoms a).2.2)
        (fun s => (cert s).2.symm ▸ (Prod.mk (id (alpha := LT s t)) id))
    (fixed t).2.symm ▸ same c⟩

/-! ## Arithmetic proofs at each stage -/
def Omega.Claim := Sigma Nat fun n => Prod (Form n) (Nat → Nat)
def Omega.interpret (x : Claim) := Holds x.1 x.2.1 x.2.2
def Omega.atTime (D : Stages.Judgment Claim) (t : Nat) : Judgment := fun n a r => D t (.inl ⟨n,a,r⟩)

def Omega.stageIff (D : Stages.Judgment Claim) :
    Equivalent (Stages.Maximal interpret D)
      (Prod (Stages.Admissible interpret D) (Prod (Stages.Grows D) (∀ t, Closed (atTime D t)))) :=
  ⟨fun m =>
    let ⟨read,write⟩ := Stages.exact m
    ⟨m.1,(Stages.maximalIff.1 m).2.2.2,fun t => rulesOfExact
      (fun n a r => read t (.inl ⟨n,a,r⟩))
      (fun n a r => write t (.inl ⟨n,a,r⟩))⟩,
   fun ⟨adm,g,rules⟩ =>
    let read := Stages.upperBound adm
    let write t (x : Claim) := complete (rules t) x.1 x.2.1 x.2.2
    let stable : Stages.Stable D := fun s t x d => write t x (read s (.inl x) d)
    Stages.maximalIff.2 (Stages.meets ⟨read, fun t => splitSum (write t)
      (fun s => (Stages.clock adm.2.1 adm.2.2 stable g s t).2)⟩)⟩

/-! ## Exactly which stage laws force the judgment?

τ selects a law, π omits it. -/
def Stages.On (s : θ) := N.Same s .τ
def Stages.Basis a b p n g k z :=
  Prod (On a) (Prod (On p) (Prod (On n) (Sum (On z) (Prod (On b) (Prod (On g) (On k))))))

def Stages.Determines (H : A → Type) a b p n g k l e z :=
  ∀ D : Judgment A, (On a → Sound H D) → (On b → Complete H D) →
    (On p → Persistent D) → (On n → NoSelf D) → (On g → Grows D) → (On k → Stable D) →
    (On l → ∀ s, Sigma Nat fun t => Prod (LT s t) (D t (.inr s))) →
    (On e → ∀ s, Sigma Nat fun t => Prod (LT s t) (Sigma _ (Fresh D s t))) →
    (On z → ∀ E, Admissible H E → Included E D) → Same D (Derives H)

def Stages.sufficient : Basis a b p n g k z → Determines H a b p n g k l e z :=
  fun ⟨u,v,w,r⟩ _ sound complete persist noSelf grow stable _ _ sat =>
    let adm := Prod.mk (sound u) (persist v,noSelf w)
    r.fold (fun s => ⟨upperBound adm,sat s _ (realized H).1⟩)
      (fun ⟨c,d,f⟩ => characterize ⟨adm,complete c,stable f,grow d⟩)

def Stages.table (P : Nat → A → Type) (R : Nat → Nat → Type) : Judgment A :=
  fun t => splitSum (P t) (fun s => R s t)

def Stages.selected : ∀ s, Dec (On s) :=
  θ.cases (.inl refl) (.inr (fun h => tau_ne_pi (rev h)))
def Stages.demand s (h : Not0 (On s) → Void) := (selected s).fold id (fun f => abort (h f))

def Stages.necessary {H : A → Type} {x y : A} (yes : H x) (no : Not0 (H y))
    (det : Determines H a b p n g k l e z) : Basis a b p n g k z :=
  let gap (s : Nat) : LT s s.succ := ⟨0,refl⟩
  -- Both atom bounds and either early certificate rule can be tested together.
  let P x := On a → Prod (Sum (On b) (On z)) (H x)
  let test (R : Nat → Nat → Type) (inc : ∀ s t, LT s t → R s t)
      (persist : On p → ∀ s t, LE s t → ∀ r, R r s → R r t)
      (self : On n → ∀ s, Not0 (R s s)) (grow : Grows (table (fun _ => P) R)) :=
    det (table (fun _ => P) R)
      (fun u _ => splitSum (fun _ v => (v u).2) (fun _ _ _ f v => f (v u).2))
      (fun u => splitSum (fun _ v => ⟨0,fun _ => ⟨.inl u,v⟩⟩) (fun s _ => ⟨_,inc _ _ (gap s)⟩))
      (fun q s t r => splitSum (fun _ => id) (persist q s t r)) self (fun _ => grow)
      (fun _ _ _ _ => id) (fun _ s => ⟨_,gap s,inc _ _ (gap s)⟩) (fun _ s => ⟨_,gap s,grow s⟩)
      (fun u _ h t => splitSum (fun x v _ => ⟨.inr u,h.1 t (.inl x) v⟩) (fun s v => inc _ _ (upperBound h t (.inr s) v)))
  let admit {s t} (d : LT s t) := Prod.mk (lt_ne d) (fun _ : On p => d)
  let read := test (fun s t => Prod (Not0 (E s t)) (On p → LT s t)) (fun _ _ => admit)
    (fun u _ _ r _ v => admit (lt_then_le (v.2 u) r))
    (fun _ _ v => v.1 refl) (fun s => ⟨.inr s,admit (gap s),fun v => v.1 refl⟩)
  let sound := demand a fun f => no (read.1 0 (.inl y) (fun u => abort (f u)))
  let persist := demand p fun off =>
    clash (read.1 0 (.inr 1) ⟨fun q => clash q.2,fun u => abort (off u)⟩).2.2
  let self := demand n fun off =>
    let h := test (fun s t => LT s t.succ) (fun _ _ d => lt_then_le d ⟨1,refl⟩)
      (fun _ _ _ r _ d => lt_then_le d ⟨r.1,chain (add_succ_r _ _) (up r.2)⟩)
      (fun u => abort (off u)) (fun s => ⟨.inr s.succ,gap _,StageGuard_irreflexive _⟩)
    StageGuard_irreflexive 0 (h.1 0 (.inr 0) (gap 0))
  -- Delay all certificates one step. If growth is required, admit the
  -- first true atom at stage one to fill the gap.
  let rest (off : Not0 (On z)) :=
    let complete : On b := (read.2 0 (.inl x) yes sound).1.fold id (fun u => abort (off u))
    let delay (bad : On k → Not0 (On g)) :=
      let D := table (fun t x => Prod (On g → LT 0 t) (H x)) (fun s => LT s.succ)
      let fresh (s : Nat) : Not0 (LT s.succ s) := fun v => StageGuard_irreflexive s.succ (lt_then_le v ⟨1,refl⟩)
      let grow (u : On g) : Grows D :=
        ind ⟨.inl x,⟨fun _ => gap 0,yes⟩,fun d => StageGuard_irreflexive 0 (d.1 u)⟩
          (fun s _ => ⟨.inr s,gap _,StageGuard_irreflexive _⟩)
      let h := det D (fun _ _ => splitSum (fun _ => snd) (fun _ _ _ f d => f d.2))
        (fun _ => splitSum (fun _ v => ⟨1,fun _ => gap 0,v⟩) (fun s _ => ⟨_,gap s.succ⟩))
        (fun _ _ _ r => splitSum (fun _ d => ⟨fun u => lt_then_le (d.1 u) r,d.2⟩) (fun _ v => lt_then_le v r))
        (fun _ => fresh) grow (fun v _ _ _ d => ⟨fun u => abort (bad v u),d.2⟩)
        (fun _ s => ⟨_,⟨1,refl⟩,gap s.succ⟩) (fun _ s => ⟨_,⟨1,refl⟩,.inr s,gap s.succ,fresh s⟩)
        (fun u => abort (off u))
      StageGuard_irreflexive 1 (h.2 1 (.inr 0) (gap 0))
    (complete,demand g (fun f => delay (fun _ => f)),demand k (fun f => delay (fun v _ => f v)))
  ⟨sound,persist,self,(selected z).fold .inl (fun f => .inr (rest f))⟩

def Stages.exactBasis {H : A → Type} {x y : A} (yes : H x) (no : Not0 (H y))
    (a b p n g k l e z : θ) : Equivalent (Determines H a b p n g k l e z) (Basis a b p n g k z) :=
  ⟨necessary yes no, sufficient⟩

def Stages.uniformBasis (a b p n g k l e z : θ) :
    Equivalent (∀ {A : Type} (H : A → Type), Determines H a b p n g k l e z) (Basis a b p n g k z) :=
  let H (s : θ) := s.choose Point Void
  ⟨fun all => necessary (H := H) (x := .τ) (y := .π) tick id (all H), fun h _ _ => sufficient h⟩

/-! ## Recovering primitive moves from persistent observations -/
def Transport.Graph (X : Type u) := X → X → Type u
def Transport.Paths (R : Graph X) (x : X) : Nat → X → Type u :=
  ind (Same x) fun _ prev z => Sigma _ fun y => Prod (prev y) (R y z)
def Transport.Reach (R : Graph X) x y := Sigma Nat fun n => Paths R x n y
def Transport.here : Reach R x x := ⟨0, .refl⟩
def Transport.step (p : Reach R x y) (e : R y z) : Reach R x z := ⟨p.1.succ, y, p.2, e⟩
def Transport.walk {R : Graph X} {x} (P : X → Type v) (start : P x)
    (next : ∀ a b, Reach R x a → R a b → P a → P b) {y} (p : Reach R x y) : P y :=
  indAt (fun n => ∀ z, Paths R x n z → P z) p.1 (fun _ e => e.2 ▸ start)
    (fun n ih z ⟨a, path, r⟩ => next a z ⟨n, path⟩ r (ih a path)) y p.2
def Transport.join (p : Reach R x y) : Reach R y z → Reach R x z :=
  walk (Reach R x) p (fun _ _ _ e h => step h e)

-- Only soundness and persistence are required of rival observers.
def Transport.Observer (X : Type u) := (X → Type u) → X → Type u
def Transport.Valid (R : Graph X) (D : Observer X) :=
  Prod (∀ P x, D P x → P x) (∀ P x y, R x y → D P x → D P y)
def Transport.Includes (D E : Observer X) := ∀ P x, E P x → D P x
def Transport.Maximal R (D : Observer X) :=
  Prod (Valid R D) (∀ E, Valid R E → Includes E D → Includes D E)
def Transport.guarantee (R : Graph X) : Observer X := fun P x => ∀ y, Reach R x y → P y
def Transport.bound (h : Valid R D) : Includes (guarantee R) D := fun P _ d y p =>
  h.1 P y (walk (D P) d (fun a b _ => h.2 P a b) p)
def Transport.realized (R : Graph X) : Maximal R (guarantee R) :=
  ⟨⟨fun _ x h => h x here, fun _ _ _ e h z p => h z (join (step here e) p)⟩,
   fun _ v _ => bound v⟩
def Transport.characterize (h : Maximal R D) P x : Equivalent (D P x) (guarantee R P x) :=
  ⟨bound h.1 P x, h.2 _ (realized R).1 (bound h.1) P x⟩
def Transport.Below (D : Observer X) x y := ∀ P, D P x → D P y
def Transport.principal (h : Maximal R D) x : D (Reach R x) x :=
  (characterize h _ x).2 fun _ => id
def Transport.recover (h : Maximal R D) x y : Equivalent (Below D x y) (Reach R x y) :=
  ⟨fun le => h.1.1 _ y (le (Reach R x) (principal h x)),
   fun p P d => walk (D P) d (fun a b _ => h.1.2 P a b) p⟩
def Transport.fresh (h : Maximal R D) x y :
    Equivalent (Sigma _ fun P => Prod (D P y) (Refutation (D P x))) (Refutation (Reach R y x)) :=
  ⟨fun ⟨P,d,n⟩ p => n ((recover h y x).2 p P d),
   fun deny => ⟨Reach R y, principal h y, fun d => deny (h.1.1 _ x d)⟩⟩

-- A direct move is compulsory precisely when there is no intermediate state.
def Transport.Agree (R S : Graph X) := ∀ x y, Equivalent (R x y) (S x y)
def Transport.Presents (R S : Graph X) := Agree (Reach R) (Reach S)
def Transport.sameGuarantees {R S : Graph X} (d : Maximal R D) (e : Maximal S F) :
    Equivalent (Prod (Includes D F) (Includes F D)) (Presents R S) :=
  let path {R S} {D F : Observer X} (a : Maximal R D) (b : Maximal S F) (i : Includes D F) x y :=
    bound a.1 _ x (i _ x (principal b x)) y
  ⟨fun h x y => ⟨path d e h.1 x y, path e d h.2 x y⟩, fun p =>
    ⟨fun P x h => (characterize d P x).2 fun y r => bound e.1 P x h y ((p x y).1 r),
     fun P x h => (characterize e P x).2 fun y r => bound d.1 P x h y ((p x y).2 r)⟩⟩

def Transport.Cover (R : Graph X) x y := Prod (Reach R x y) (Prod (Refutation (Same x y))
  (∀ z, Reach R x z → Reach R z y → Sum (Same z x) (Same z y)))
def Transport.forced (c : Cover R x y) (same : Presents R S) : S x y :=
  walk (fun z => Same z y → S x y) (fun e => abort (c.2.1 e))
    (fun a _ p e ih t =>
      let q : Reach S a y := t.2 ▸ step here e
      (c.2.2 a ((same x a).2 p) ((same a y).2 q)).fold (fun l => l.2 ▸ t.2 ▸ e) ih)
    ((same x y).1 c.1) .refl
def Transport.replace (edges : ∀ a b, R a b → Reach S a b) : Reach R x y → Reach S x y :=
  walk (Reach S x) here (fun a b _ e h => join h (edges a b e))
def Transport.forcedIff (R : Graph X)
    (dec : ∀ a b : X, Sum (Same a b) (Refutation (Same a b))) x y :
    Equivalent (∀ S, Presents R S → S x y) (Cover R x y) :=
  let drop a b := Prod (Reach R a b) (Same a x → Same b y → Void)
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
def Transport.Tick (a : Nat) b := E a.succ b
def Transport.ticks : Agree (Reach Tick) LE := fun x _ =>
  ⟨walk (LE x) ⟨0, .refl⟩ (fun _ _ _ e h => ⟨h.1.succ, chain (up h.2) e⟩),
   fun ⟨k, e⟩ => e.2 ▸ indAt (fun n => Reach Tick x (add n x)) k here
     (fun _ p => step p .refl)⟩
def Transport.single (x : Nat) : Cover Tick x x.succ :=
  ⟨step here .refl, fun e => finite_no_self_succ x (rev e), fun z p q =>
    (split_le x z ((ticks _ _).1 p)).fold (fun e => .inl (rev e)) fun l =>
      (split_le z x.succ ((ticks _ _).1 q)).fold .inr fun r =>
        abort (lt_ne (lt_then_le l (lt_succ_le _ _ r)) .refl)⟩
def Transport.Minimal (R : Graph X) :=
  ∀ S, Presents R S → (∀ x y, S x y → R x y) → ∀ x y, R x y → S x y
def Transport.via (f : Equivalent A B) (g : Equivalent B C) : Equivalent A C :=
  ⟨fun x => g.1 (f.1 x), fun x => f.2 (g.2 x)⟩
def Transport.clock (R : Graph Nat) (order : Agree (Reach R) LE) :
    Equivalent (Minimal R) (Agree R Tick) :=
  let same : Presents Tick R := fun x y => via (ticks x y) (swap (order x y))
  let need {S} (p : Presents Tick S) x y (e : Tick x y) : S x y :=
    e.2 ▸ forced (single x) p
  ⟨fun m x y => ⟨m Tick (fun a b => swap (same a b)) (need same) x y, need same x y⟩,
   fun h _ p _ x y r => need (fun a b => via (same a b) (p a b)) x y ((h x y).1 r)⟩

def Transport.FiniteLaws (R : Graph Nat) :=
  Prod (∀ n, Reach R n n.succ) (Prod
    (∀ (c a b : Nat), Equivalent (Reach R a b) (Reach R (mul a c.succ) (mul b c.succ)))
    (Sigma Nat fun u => Sigma Nat fun v => Not0 (Reach R u.succ v.succ)))

def Transport.compare a b : Sum (LE a b) (LT b a) :=
  (natCompare a b).fold (fun l => .inl ⟨l.1.succ,l.2⟩) (fun e => .inl ⟨0,e⟩) .inr
-- A backward tick at k lets every n descend to k.
def Transport.finiteOrder (h : FiniteLaws R) : Agree (Reach R) LE := fun a b =>
  let ⟨expand, scale, _, v, deny⟩ := h
  let mono {x y} (l : LE x y) := replace (R := Tick)
    (fun i _ e => e.2 ▸ expand i) ((ticks x y).2 l)
  let collapse (k : Nat) (back : Reach R k.succ k) : Void :=
    let all : ∀ n, Reach R n k :=
      ind (mono ⟨k, add_zero_r k⟩) fun n ih => (compare k n).fold (fun l =>
        let q : Reach R (mul n.succ k.succ) (mul n.succ k) :=
          (mul_comm k n.succ).2 ▸ (mul_comm k.succ n.succ).2 ▸ (scale n _ _).1 back
        let gap : LE (mul n.succ k) (mul n k.succ) :=
          ⟨l.1, chain (rev (add_assoc _ _ _)) (chain (ap (fun z => add z (mul n k)) l.2)
            (rev (mul_succ_r n k)))⟩
        join ((scale k _ _).2 (join q (mono gap))) ih) (fun l => mono (asLater l))
    deny ((scale k _ _).2 (join (all _) (mono ⟨(mul v k.succ).succ, up (add_comm _ _)⟩)))
  ⟨fun p => (compare a b).fold id fun l => abort (collapse b (join (mono (asLater l)) p)), mono⟩
def Transport.forcedTicks (h : FiniteLaws R) := clock R (finiteOrder h)

def Transport.finiteIff (R : Graph Nat) :
    Equivalent (FiniteLaws R) (Agree (Reach R) LE) :=
  let scale c {d x y} (e : E (add d x) y) :=
    chain (rev (mul_dist_l d x c)) (ap (fun z => mul z c) e)
  ⟨finiteOrder, fun h => ⟨fun n => (h n _).2 ⟨1, .refl⟩,
    fun c a b => via (h a b) (via ⟨fun l => ⟨mul l.1 c.succ, scale _ l.2⟩,
      fun p => (compare a b).fold id fun l => abort (lt_ne
        (lt_then_le ⟨add c (mul l.1 c.succ), scale c.succ (d := l.1.succ) (x := b) l.2⟩ p) .refl)⟩
      (swap (h _ _))),
    1, 0, fun p => lt_ne (lt_then_le ⟨0,.refl⟩ ((h _ _).1 p)) .refl⟩⟩

def Carries.move (A B : Type u) := Prod (Cycle.State 1 : Type (u+1)) (Carries A B)

def Carries.test (m : Transport.Maximal move D) T A :
    Equivalent (D (move T) A) (Carries T A) :=
  ⟨fun p => (m.1.1 _ _ p).2, fun h => (Transport.characterize m _ _).2 fun _ =>
    Transport.walk (move T) ⟨.unit,h⟩ (fun _ _ _ k p => ⟨.unit,compose p.2 k.2⟩)⟩

def Carries.observe (m : Transport.Maximal move D) A B :
    Equivalent (Transport.Below D A B) (Carries A B) :=
  ⟨fun h => (test m _ _).1 (h _ ((test m _ _).2 (identity A))),
   fun p P => m.1.2 P _ _ ⟨.unit,p⟩⟩

def strictOfNotLE (deny : Refutation (LE t s)) : LT s t :=
  (natCompare s t).fold id (fun e => abort (deny ⟨0,rev e⟩)) (fun l => abort (deny ⟨l.1.succ,l.2⟩))

def Carries.tower (A : Type u) := nno_rec _ A (fun X => (noLast X).1)
def Carries.predicateClock (m : Transport.Maximal move D) A s t :
    Equivalent (D (move (tower A s → Prop)) (tower A t)) (LT s t) :=
  let F := tower A
  let keep i j (le : LE i j) : Transport.Below D (F i) (F j) :=
    le.2.2 ▸ indAt (fun n => Transport.Below D (F i) (F (add n i))) le.1 (fun _ => id)
      (fun k ih P h => m.1.2 P _ _ ⟨.unit,(noLast (F (add k i))).2.1⟩ (ih P h))
  ⟨fun d => strictOfNotLE fun e => diagonal _ ((test m _ _).1 (keep t s e _ d)),
   fun l => keep s.succ t (asLater l) _ ((test m _ _).2 (noLast (F s)).2.2.2.1)⟩

def Stages.atTime (h : Requirements H D) (a : Equivalent P (LT s t)) :
    Equivalent P (D t (.inr s)) :=
  let b := characterize h
  ⟨fun p => b.2 t _ (a.1 p), fun q => a.2 (b.1 t (.inr s) q)⟩

def Carries.timing {D : Transport.Observer (Type u)} (m : Transport.Maximal move D)
    {E : Stages.Judgment B} (h : Stages.Maximal H E) A s t :
    Equivalent (D (move (tower A s → Prop)) (tower A t)) (E t (.inr s)) :=
  Stages.atTime (Stages.maximalIff.1 h) (predicateClock m A s t)

def advance (step : A → A) x := nno_rec A x step
def durationFaithful (step : A → A) (height : A → Nat)
    (tickLaw : ∀ x, E (height (step x)) (height x).succ) x a b :
    Equivalent (Same (advance step x a) (advance step x b)) (E a b) :=
  let elapsed n := chain ((nno_universal Nat (height x) Nat.succ).2.2.2
    (fun i => height (advance step x i)) refl (fun _ => tickLaw _) n) (add_comm n (height x))
  ⟨fun eq => add_cancel_l (height x) a b (chain (rev (elapsed a)) (chain (ap height eq) (elapsed b))),
   ap (advance step x)⟩

def PrimeDate (hit : Nat → Type u) := Sigma Factors fun xs =>
  Prod (hit (product xs)) (∀ ys, hit (product ys) → SameMultiset xs ys)

def primeDuration (step : A → A) (height : A → Nat)
    (tickLaw : ∀ x, E (height (step x)) (height x).succ) x k (pos : nonzero k) :
    PrimeDate (fun n => Same (advance step x n) (advance step x k)) :=
  let ⟨xs,h⟩ := factor_nonzero k pos
  ⟨xs, ap (advance step x) h, fun ys e => fta_uniqueness xs ys
    (chain h (rev ((durationFaithful step height tickLaw x _ k).1 e)))⟩
def polynomialTime (step : A → A) x i j (e : Expr i) (f : Expr j)
    (h : Same (norm i e) (norm j f)) rho :=
  ap (advance step x) (semiring_reflection i j e f h rho)

def countFaithful := durationFaithful Nat.succ id (fun _ => refl)

def durationUnique : Unique (LT s t)
  | ⟨a,.unit,h⟩, ⟨b,.unit,k⟩ =>
    let e := (countFaithful s a b).1 (ap pred_nat ⟨.unit,h.trans k.symm⟩)
    match b, e.2 with | _, .refl _ => refl

def PolarIso X Y := Sigma (Hom X Y) fun f => Sigma (Hom Y X) fun g =>
  Prod (Parallel (compose f g) (identity X)) (Parallel (compose g f) (identity Y))

def dualGate {G : Type u} (single : Unique G) (p : G) (X : (Polar : Type (u+1))) :
    PolarIso (dual (tensor (evidence G) X)) (tensor (evidence G) (dual X)) :=
  let iso (A : Type u) : Iso (Sum (Refutation G) A) (Prod G A) :=
    ⟨splitSum (fun n => abort (n p)) (fun a => (p,a)), fun q => .inr q.2,
     splitSum (fun n => abort (n p)) (fun _ => refl),
     fun q => ap (fun g => (g,q.2)) (single p q.1)⟩
  let a := iso X.neg
  let b := iso X.pos
  ⟨morphism a.1 b.1, morphism a.2.1 b.2.1, ⟨a.2.2.1,b.2.2.2⟩, ⟨a.2.2.2,b.2.2.1⟩⟩

def liftedUnique : Unique (ULift (LT s t) : Type u)
  | ⟨.unit,h⟩, ⟨.unit,k⟩ => ap ULift.up (durationUnique h k)

def dualLaterIff s t X :
    Equivalent (PolarIso (dual (StageGuard s t X)) (StageGuard s t (dual X))) (StageLT s t) :=
  ⟨fun i => strictOfNotLE fun e =>
    let deny (l : LT s t) := lt_ne (lt_then_le l e) refl
    deny (i.1.1 (.inl (fun p => deny p.2))).1.2,
   fun p => dualGate liftedUnique (ULift.up p) X⟩

def Stages.guardedDuality (h : Requirements H D) s t X :
    Equivalent (PolarIso (dual (StageGuard s t X)) (StageGuard s t (dual X))) (D t (.inr s)) :=
  atTime h (dualLaterIff s t X)

def Stages.primeEdge (h : Requirements H D) s t :
    Equivalent (D t (.inr s)) (PrimeDate (fun n => E (add s n) t)) :=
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
  let unique : Unique (tensor top top).pos := fun ⟨.unit,.unit⟩ ⟨.unit,.unit⟩ => refl
  let back := i.2.2.2.2
  points_distinct (chain (rev (back left)) (chain (ap i.2.1.2.1 (unique _ _)) (back right)))

def time_laws := (@durationFaithful, @primeDuration, @polynomialTime, dualLaterIff,
  @Stages.guardedDuality, @Stages.primeEdge, dualTensorObstruction)

def advance.chain (s : A → A) x : ∀ m n,
    Same (advance s x (add m n)) (advance s (advance s x n) m) :=
  ind (fun _ => refl) (fun _ ih n => ap s (ih n))

def advance.blocks (s : A → A) x : ∀ m n,
    Same (advance s x (mul m n)) (advance (fun a => advance s a n) x m) :=
  ind (fun _ => refl) fun j ih n =>
    N.chain (advance.chain s x n (mul j n)) (ap (fun a => advance s a n) (ih n))

def Hurwitz.act (q : Hurwitz) {A} (s : A → A) x := advance s x q.norm
def Hurwitz.action_product (p q : Hurwitz) {A} (s : A → A) x :
    Same ((p.times q).act s x) (p.act (q.act s) x) :=
  chain (ap (advance s x) (norm_product p q)) (advance.blocks s x p.norm q.norm)

def Hurwitz.duration (p : Hurwitz) n :
    Equivalent (∀ F, Detector F → (Sigma HQ fun q => Refutation (Equal (F q) .zero)) →
        Equal (F p.value) (Rat.whole n))
      (∀ (A : Type) (s : A → A) (x : A), Same (p.act s x) (advance s x n)) :=
  let norm := (Detector.exact Detector.norm).2 (fun _ => Rat.same _)
  ⟨fun h _ s x => ap (advance s x) (HQ.norm_unique
      (fun _ => rfl) p.integral.2 (h _ norm.1 norm.2)),
   fun h F laws nz =>
    let eq := (countFaithful 0 p.norm n).1 (h Nat Nat.succ 0)
    via ((Detector.exact F).1 ⟨laws,nz⟩ p.value)
      (eq.2 ▸ p.integral.2)⟩

/-! ## A unique history from rules at zero and induction at every stage -/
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
    let ⟨adm,g,rules⟩ := (stageIff D).1 (Stages.maximalIff.2 (Stages.meets h))
    ⟨rules 0,
     fun _ rules t i a r d => complete rules i a r (h.1 t (.inl ⟨i,a,r⟩) d),
     adm.2.1,adm.2.2,g⟩⟩

def Omega.Universal V := ∀ D, Equivalent (Presentation D) (Stages.Same D V)
def Omega.existsUnique : Sigma _ fun V => Prod (Presentation V) (Universal V) :=
  ⟨reference,(characterize reference).2 ⟨fun _ _ => id,fun _ _ => id⟩,characterize⟩

def Omega.maximalHistory {D} (h : Presentation D) : Stages.Maximal interpret D :=
  Stages.maximalIff.2 (Stages.meets ((characterize D).1 h))

def Omega.recover {D} (h : Presentation D) (A : Type u) (s t : Nat) :=
  let event := Sum.inr (A := Claim) s
  let order := Stages.recoverOrder h.2.2.1 h.2.2.2.2 s t
  let law := (characterize D).1 h
  let judge := Transport.realized Carries.move
  let compare := Carries.test judge (Carries.tower A s → Prop) (Carries.tower A t)
  let timing := Carries.timing judge (maximalHistory h) A s t
  ((fun d => order.1 (law.1 t event d), fun e => law.2 t event (order.2 e)),
   (fun d => compare.1 (timing.2 d), fun k => timing.1 (compare.2 k)))

def Omega.certification {D} (h : Presentation D) (s : Nat) :=
  let m := maximalHistory h
  (Stages.safe m.1.1 s,m.1.2.2 s,((characterize D).1 h).2 s.succ (.inr s) ⟨0,refl⟩)

def Omega.Foundation (D : Stages.Judgment Claim) :=
  Prod (Presentation D)
    (Prod (Universal D)
      (Prod (∀ t n a r, Equivalent (atTime D t n a r) (Proof n a r))
        (∀ (A : Type) s t, Equivalent (D t (.inr s))
          (Carries (Carries.tower A s → Prop) (Carries.tower A t)))))

def Omega.foundation : Sigma (Stages.Judgment Claim) Foundation :=
  let h := existsUnique.2.1
  ⟨reference,h,characterize,fun _ n a r =>
    let e := exact n a r
    ⟨e.2,e.1⟩,fun A s t => (recover h A s t).2⟩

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
def FTN_staged := atStage 8 FTN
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
