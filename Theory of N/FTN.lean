prelude
import Composites.«2».ε
import Composites.«2».ρ
import Composites.«2».Adᵢ
import Composites.«2».Adⱼ
import Composites.«2».Adₖ
import Composites.«3».κ
import Primes.Memory.«2»
import Primes.Time.«2»
import Primes.Time.«1»
import Primes.Time.«3»
import Primes.Time.i
import Primes.Memory.i
import Primes.Time.«5»
import Primes.Time.«7»

-- Choose a position among successive ticks or simultaneous labels.
-- With several positions, none selects the first and some selects from the rest.
def Position {A : Type} : List A → Type u
  | .nil => PProd (PUnit : Type u) False
  | .cons _ rest => rest.recOn (motive := fun _ => Type u) PUnit (fun _ _ => Option)

def Cycle.State (c : Cycle) : Type u := Position c

def θ : Type := Cycle.State 2
def θ.τ : θ := none
def θ.π : θ := some PUnit.unit

-- A cycle of one tick has a unique state. The second state of 2 carries that tick.
def Cycle.single {P : (Cycle.State 1 : Type u) → Sort v} (a : P PUnit.unit) : (t : Cycle.State 1) → P t :=
  PUnit.rec a

def θ.cases {P : θ → Sort u} (a : P .τ) (b : P .π) : (s : θ) → P s := Option.rec a (Cycle.single b)
def θ.casesOn (s : θ) {P : θ → Sort u} (a : P .τ) (b : P .π) : P s := θ.cases (P := P) a b s

-- A neutral tick followed by the two phases exchanged by ε.
def θ.phases {P : Option θ → Sort u} (neutral : P none) (a : P (some .τ)) (b : P (some .π)) :
    (s : Cycle.State 3) → P s :=
  Option.rec neutral (θ.cases a b)

def θ.choose {A : Sort u} (s : θ) (τ π : A) : A := s.casesOn (P := fun _ => A) τ π
def θ.label (s : θ) : Char := s.choose 2 3
def ε (s : θ) : θ := cond ((Composites.«2».ε s.label).beq 2) .τ .π

-- The two columns of ε fix the neutral label and exchange the other two.
theorem ε_diagram :
    let label : Option θ → Char := fun | none => 1 | some s => s.label
    let phases : List (Cycle.State 3) := .cons none (.cons (some θ.τ) (.cons (some θ.π) .nil))
    Eq (phases.map (fun s => Composites.«2».ε (label s))) (phases.map (Function.comp label (Option.map ε))) := rfl

def congrArg2 {alpha : Sort u} {beta : Sort v} {gamma : Sort w} {a1 a2 : alpha} {b1 b2 : beta}
    (f : alpha -> beta -> gamma) (ha : Eq a1 a2) (hb : Eq b1 b2) : Eq (f a1 b1) (f a2 b2) :=
  congr (congrArg f ha) hb

-- A sequence of length n is n successive pairs ending at the one-tick state.
-- Words, sparse polynomials and canonical polynomials share this construction.
def Seq (A : Type u) : Nat → Type u := Nat.rec (motive := fun _ => Type u) (Cycle.State 1) (fun _ => Prod A)

def List (A : Type u) := Sigma Nat (Seq A)
def List.nil {A : Type u} : List A := ⟨Nat.zero, PUnit.unit⟩
def List.cons {A : Type u} (x : A) (xs : List A) : List A := ⟨xs.1.succ, x, xs.2⟩

def List.rec {A : Type u} {motive : List A → Sort v} (z : motive .nil)
    (step : (x : A) → (xs : List A) → motive xs → motive (.cons x xs)) : (l : List A) → motive l
  | ⟨n, xs⟩ =>
    Nat.rec (motive := fun k => (v : Seq A k) → motive ⟨k, v⟩)
      (PUnit.rec z) (fun k ih v => step v.1 ⟨k, v.2⟩ (ih v.2)) n xs

def List.fold {A : Type u} {B : Sort v} (z : B) (step : A → List A → B → B) : List A → B := List.rec z step
def List.cases {A : Type u} {motive : List A → Sort v} (z : motive .nil)
    (step : (x : A) → (xs : List A) → motive (.cons x xs)) : (l : List A) → motive l
  | ⟨.zero, .unit⟩ => z
  | ⟨.succ k, ⟨x, t⟩⟩ => step x ⟨k, t⟩

-- A word over 1 records a count. A word over 2 records binary digits.
def Cycle.Word (c : Cycle) : Type := List (Cycle.State c)

def PNat := Cycle.Word 1
def PNat.zero : PNat := .nil
def PNat.succ (n : PNat) : PNat := .cons PUnit.unit n

def PNat.rec {motive : PNat → Sort u} (z : motive .zero)
    (s : (n : PNat) → motive n → motive (.succ n)) : (n : PNat) → motive n :=
  List.rec z (Cycle.single s)

def PNat.cases {motive : PNat → Sort u} (z : motive .zero)
    (s : (k : PNat) → motive (.succ k)) : (n : PNat) → motive n :=
  List.cases z (Cycle.single s)
def PNat.fold {A : Sort u} (z : A) (step : A → A) : PNat → A := List.fold z (fun _ _ => step)
def PNat.ticks : Nat → PNat := Nat.rec PNat.zero (fun _ n => n.succ)
def List.length {A : Type u} (xs : List A) : PNat := PNat.ticks xs.1

/-! ## Counting and binary words -/
def boolAnd (a b : Bool) := cond a b false
def bool_false_ne_true (h : Eq Bool.false Bool.true) : False :=
  @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
def false_true_elim {P : Prop} (h : Eq false true) : P := False.elim (bool_false_ne_true h)
def bool_and_left {a b : Bool} : Eq (boolAnd a b) true → Eq a true :=
  Bool.rec (motive := fun x => Eq (boolAnd x b) true → Eq x true) id (fun _ => rfl) a
def bool_and_right {a b : Bool} : Eq (boolAnd a b) true → Eq b true :=
  Bool.rec (motive := fun x => Eq (boolAnd x b) true → Eq b true) false_true_elim id a

def PNat.add (a : PNat) := PNat.fold a PNat.succ
def PNat.mul (a : PNat) := PNat.fold PNat.zero (fun n => PNat.add n a)
def bySign {A : Type u} (s : Option θ) (n z p : A) : A := θ.phases (P := fun _ => A) z p n s

def PNat.cmp : PNat → PNat → Option θ :=
  PNat.fold (PNat.cases none (fun _ => some θ.π))
    (fun next => PNat.cases (some θ.τ) next)

def isNeutral (p : Option θ) := p.isNone
def PNat.beq (a b : PNat) := isNeutral (a.cmp b)
def nat_zero_ne_succ {n : PNat} (h : Eq PNat.zero (PNat.succ n)) : False :=
  bool_false_ne_true (congrArg (PNat.cases false (fun _ => true)) h)
def phase_ne_neutral {s : θ} (h : Eq (some s) none) := bool_false_ne_true (congrArg isNeutral h)

def nat_cmp_eq : (a b : PNat) → Eq (PNat.cmp a b) none → Eq a b :=
  PNat.rec (PNat.cases (fun _ => rfl) (fun _ h => False.elim (phase_ne_neutral h)))
    (fun _ ih => PNat.cases (fun h => False.elim (phase_ne_neutral h))
      (fun k h => congrArg PNat.succ (ih k h)))

def neutral_of_true {A : Type} : (p : Option A) → Eq p.isNone true → Eq p none
  | none, _ => Eq.refl _
  | some _, h => False.elim (bool_false_ne_true h)

def nat_zero_add : ∀ n : PNat, Eq (PNat.add .zero n) n := PNat.rec rfl (fun _ ih => congrArg PNat.succ ih)
def nat_succ_add (m : PNat) : ∀ n : PNat, Eq (m.succ.add n) (m.add n).succ :=
  PNat.rec rfl (fun _ ih => congrArg PNat.succ ih)
def nat_add_comm (m : PNat) : ∀ n : PNat, Eq (m.add n) (n.add m) :=
  PNat.rec (nat_zero_add m).symm
    (fun n ih => Eq.trans (congrArg PNat.succ ih) (nat_succ_add n m).symm)
def nat_add_assoc (a b : PNat) : ∀ c : PNat, Eq ((a.add b).add c) (a.add (b.add c)) :=
  PNat.rec rfl (fun _ ih => congrArg PNat.succ ih)

def nat_add_right_cancel {k a b : PNat} : Eq (PNat.add a k) (PNat.add b k) → Eq a b :=
  PNat.rec (motive := fun n => Eq (a.add n) (b.add n) → Eq a b) id
    (fun _ ih h => ih (congrArg (PNat.cases .zero id) h)) k

-- Read the four terms in memory order after applying a permutation.
-- ε swaps the middle two terms. ρ cycles the last three.
def combine4 {A : Type} (op : A → A → A) (turn : Char → Char) (a b c d : A) : A :=
  let term (k : Char) := cond (k.beq 1) a (cond (k.beq 2) b (cond (k.beq 3) c d))
  op (op (term (turn 1)) (term (turn 2))) (op (term (turn 3)) (term (turn 'i')))

theorem exchange4 {A : Type} (op : A → A → A)
    (assoc : ∀ a b c, Eq (op (op a b) c) (op a (op b c)))
    (comm : ∀ a b, Eq (op a b) (op b a)) (a b c d : A) :
    Eq (combine4 op id a b c d) (combine4 op Composites.«2».ε.step a b c d) :=
  have middle := Eq.trans (assoc b c d).symm
    (Eq.trans (congrArg (fun x => op x d) (comm b c)) (assoc c b d))
  Eq.trans (assoc a b (op c d)) (Eq.trans (congrArg (op a) middle) (assoc a c (op b d)).symm)

def nat_add_rearr4 := exchange4 PNat.add nat_add_assoc nat_add_comm

theorem PNat.rotate_sum (a b c d : PNat) :
    Eq (combine4 add id a b c d) (combine4 add ρ.step a b c d) :=
  Eq.trans (nat_add_rearr4 a b c d) (congrArg (add (add a c)) (nat_add_comm b d))

def nat_zero_mul : ∀ n : PNat, Eq (PNat.mul .zero n) .zero := PNat.rec rfl (fun _ ih => ih)
def nat_succ_mul (m : PNat) : ∀ n : PNat, Eq (m.succ.mul n) ((m.mul n).add n) :=
  PNat.rec rfl (fun n ih => congrArg PNat.succ
    (Eq.trans (congrArg (fun t => PNat.add t m) ih) (nat_add_rearr4 (m.mul n) n m .zero)))

def nat_mul_comm (m : PNat) : ∀ n : PNat, Eq (m.mul n) (n.mul m) :=
  PNat.rec (nat_zero_mul m).symm
    (fun n ih => Eq.trans (congrArg (fun x => PNat.add x m) ih) (nat_succ_mul n m).symm)

def nat_left_distrib (a b : PNat) : ∀ c : PNat, Eq (a.mul (b.add c)) ((a.mul b).add (a.mul c)) :=
  PNat.rec rfl (fun c ih => Eq.trans (congrArg (fun x => PNat.add x a) ih)
    (nat_add_assoc (a.mul b) (a.mul c) a))

def nat_right_distrib (a b c : PNat) : Eq ((a.add b).mul c) ((a.mul c).add (b.mul c)) :=
  Eq.trans (nat_mul_comm (a.add b) c) (Eq.trans (nat_left_distrib c a b)
    (congrArg2 PNat.add (nat_mul_comm c a) (nat_mul_comm c b)))

def nat_mul_assoc (a b : PNat) : ∀ c : PNat, Eq ((a.mul b).mul c) (a.mul (b.mul c)) :=
  PNat.rec rfl (fun c ih => Eq.trans (congrArg (fun x => PNat.add x (a.mul b)) ih)
    (nat_left_distrib a (b.mul c) b).symm)
def nat_double_succ (a : PNat) := congrArg PNat.succ (nat_succ_add a a)
def nat_add_zero_right (a : PNat) : (b : PNat) → Eq (PNat.add a b) PNat.zero → Eq b PNat.zero :=
  PNat.cases (fun _ => rfl) (fun _ h => False.elim (nat_zero_ne_succ h.symm))

/-! ## Binary arithmetic -/
-- Binary digits follow the implicit leading 1, least significant first.
def Pos := Cycle.Word 2
def Pos.xH : Pos := .nil
def Pos.xO (p : Pos) : Pos := .cons θ.τ p
def Pos.xI (p : Pos) : Pos := .cons θ.π p

def Pos.rec {motive : Pos → Sort u} (one : motive .xH)
    (even : (p : Pos) → motive p → motive (.xO p))
    (odd : (p : Pos) → motive p → motive (.xI p)) : (p : Pos) → motive p :=
  List.rec one (θ.cases even odd)

def Pos.cases {motive : Pos → Sort u} (one : motive .xH)
    (even : (q : Pos) → motive (.xO q)) (odd : (q : Pos) → motive (.xI q)) : (p : Pos) → motive p :=
  List.cases one (θ.cases even odd)

-- Prime 2 flips the low bit. Only a wrap propagates a carry.
def Pos.succ : Pos → Pos := List.fold (.xO .xH) fun bit p carry =>
    cond ((2 (θ.choose bit 1 2)).beq 1) (.xO carry) (.xI p)

def Pos.add : Pos → Pos → Pos :=
  rec succ
    (fun p add => cases (.xI p) (fun r => .xO (add r)) (fun r => .xI (add r)))
    (fun p add => cases (.xO p.succ) (fun r => .xI (add r)) (fun r => .xO (add r).succ))
def Pos.mul : Pos → Pos → Pos := rec id (fun _ f y => .xO (f y)) (fun _ f y => add y (.xO (f y)))
def Pos.predDouble : Pos → Pos := rec .xH (fun _ q => .xI q) (fun q _ => .xI (.xO q))

def Pos.beq : Pos → Pos → Bool :=
  rec (cases true (fun _ => false) (fun _ => false))
    (fun _ eq => cases false eq (fun _ => false))
    (fun _ eq => cases false (fun _ => false) eq)

def Pos.beq_eq : (x y : Pos) → Eq (beq x y) true → Eq x y :=
  rec (cases (fun _ => rfl) (fun _ => false_true_elim) (fun _ => false_true_elim))
    (fun _ ih => cases false_true_elim (fun r h => congrArg xO (ih r h)) (fun _ => false_true_elim))
    (fun _ ih => cases false_true_elim (fun _ => false_true_elim) (fun r h => congrArg xI (ih r h)))

-- The arithmetic proofs compare positive binary words by their unary values.
def Pos.toNat : Pos → PNat := rec (.succ .zero) (fun _ n => n.add n) (fun _ n => (n.add n).succ)

-- Counting back in binary recovers every positive word.
def Pos.advance : Option Pos → Option Pos := Option.rec (some xH) (fun p => some p.succ)
def Pos.count := PNat.fold none advance

def Pos.count_double : ∀ n : PNat, Eq (count (n.add n)) (Option.map xO (count n)) := PNat.rec rfl (fun n ih =>
    Eq.trans (congrArg count (nat_double_succ n))
      (Eq.trans (congrArg (Function.comp advance advance) ih)
        (Option.rec (motive := fun p => Eq (advance (advance (Option.map xO p)))
          (Option.map xO (advance p))) rfl (fun _ => rfl) (count n))))

def Pos.count_toNat : ∀ p : Pos, Eq (count p.toNat) (some p) :=
  let even (q : Pos) (ih : Eq (count q.toNat) (some q)) :=
    Eq.trans (count_double q.toNat) (congrArg (Option.map xO) ih)
  rec rfl even (fun q ih => congrArg advance (even q ih))
def Pos.toNat_ne_zero (p : Pos) (h : Eq p.toNat PNat.zero) : False :=
  bool_false_ne_true (congrArg Option.isNone (Eq.trans (count_toNat p).symm (congrArg count h)))
def Pos.toNat_inj (p q : Pos) (h : Eq p.toNat q.toNat) : Eq p q :=
  congrArg (Option.rec (motive := fun _ => Pos) xH id)
    (Eq.trans (count_toNat p).symm (Eq.trans (congrArg count h) (count_toNat q)))

def Pos.toNat_succ : ∀ p : Pos, Eq p.succ.toNat p.toNat.succ :=
  rec rfl (fun _ _ => rfl) (fun q ih => Eq.trans (congrArg2 PNat.add ih ih) (nat_double_succ q.toNat))
def Pos.toNat_predDouble : ∀ p : Pos, Eq p.predDouble.toNat.succ (p.toNat.add p.toNat) :=
  rec rfl
    (fun q ih => Eq.trans (nat_double_succ q.predDouble.toNat).symm (congrArg2 PNat.add ih ih))
    (fun q _ => (nat_double_succ (PNat.add q.toNat q.toNat)).symm)

-- Both low bits reuse the doubled sum. Two odd inputs carry into the tail.
def Pos.toNat_add : ∀ x y : Pos, Eq (toNat (add x y)) (PNat.add x.toNat y.toNat) :=
  let even {s x y : PNat} (h : Eq s (PNat.add x y)) :=
    Eq.trans (congrArg2 PNat.add h h) (nat_add_rearr4 x y x y)
  let odd {s x y : PNat} (h : Eq s (PNat.add x y)) :=
    Eq.trans (congrArg PNat.succ (even h)) (nat_succ_add (PNat.add x x) (PNat.add y y)).symm
  rec
    (fun y => Eq.trans (toNat_succ y) (nat_add_comm (.succ .zero) y.toNat).symm)
    (fun x ih => cases (toNat_succ (.xO x))
      (fun y => even (ih y)) (fun y => congrArg PNat.succ (even (ih y))))
    (fun x ih => cases (toNat_succ (.xI x))
      (fun y => odd (ih y))
      (fun y => Eq.trans (toNat_succ (.xI (x.add y))) (congrArg PNat.succ (odd (ih y)))))

def Pos.toNat_mul : ∀ x y : Pos, Eq (x.mul y).toNat (x.toNat.mul y.toNat) :=
  let even (x : Pos) (ih : ∀ y : Pos, Eq (x.mul y).toNat (x.toNat.mul y.toNat)) (y : Pos) :=
    Eq.trans (congrArg2 PNat.add (ih y) (ih y)) (nat_right_distrib x.toNat x.toNat y.toNat).symm
  rec (fun y => (Eq.trans (nat_mul_comm (.succ .zero) y.toNat) (nat_zero_add y.toNat)).symm)
    even (fun x ih y => Eq.trans (toNat_add y (.xO (x.mul y)))
      (Eq.trans (nat_add_comm _ _) (Eq.trans (congrArg (fun n => PNat.add n y.toNat) (even x ih y))
        (nat_succ_mul _ _).symm)))

-- A missing magnitude is zero. Otherwise the first component is its sign.

def ZInt := Option (Prod θ Pos)
def ZInt.zero : ZInt := none
def ZInt.signed (s : θ) (p : Pos) : ZInt := some (s, p)
def ZInt.pos := signed .τ
def ZInt.neg := signed .π

-- A nonzero magnitude carries one of the two phases. ε exchanges them.
def ZInt.byMagnitude {P : ZInt → Sort u} (z : P zero)
    (f : (s : θ) → (p : Pos) → P (signed s p)) : (a : ZInt) → P a :=
  Option.rec z (fun v => f v.1 v.2)

def ZInt.cases {P : ZInt → Sort u} (z : P zero)
    (plus : (p : Pos) → P (pos p)) (minus : (p : Pos) → P (neg p)) : (a : ZInt) → P a :=
  byMagnitude z (θ.cases plus minus)

-- Phase multiplication acts on the first phase by the second.
def θ.product (s t : θ) := t.choose s (ε s)
def ZInt.negOp : ZInt → ZInt := byMagnitude zero (fun s => signed (ε s))
def ZInt.double : ZInt → ZInt := byMagnitude zero (fun s p => signed s p.xO)
def ZInt.doublePred : ZInt → ZInt := cases (.neg .xH) (fun p => .pos p.predDouble) (fun p => .neg p.xI)
def ZInt.doubleSucc (z : ZInt) : ZInt := negOp (doublePred (negOp z))

def ZInt.subPos : Pos → Pos → ZInt :=
  Pos.rec
    (Pos.cases .zero (fun b => .neg b.predDouble) (fun b => .neg (.xO b)))
    (fun a sub => Pos.cases (.pos a.predDouble)
      (fun b => double (sub b)) (fun b => doublePred (sub b)))
    (fun a sub => Pos.cases (.pos (.xO a))
      (fun b => doubleSucc (sub b)) (fun b => double (sub b)))

def ZInt.add : ZInt → ZInt → ZInt :=
  cases id
    (fun p => cases (.pos p) (fun q => .pos (Pos.add p q)) (subPos p))
    (fun p => cases (.neg p) (fun q => subPos q p) (fun q => .neg (Pos.add p q)))
def ZInt.sub (a b : ZInt) : ZInt := add a (negOp b)
def ZInt.mul : ZInt → ZInt → ZInt :=
  byMagnitude (fun _ => zero) fun s p =>
    byMagnitude zero fun t q => signed (s.product t) (Pos.mul p q)
def ZInt.beq (a b : ZInt) := (sub a b).isNone
def ZInt.sign : ZInt → Option θ := Option.map (fun v => v.1)
def ZInt.isPosBool (z : ZInt) := bySign (sign z) false false true
def ZInt.isNonNegBool (z : ZInt) := bySign (sign z) false true true
def ZInt.NonNeg (z : ZInt) : Prop := Ne (sign z) (.some .π)
def ZInt.IsPos (z : ZInt) : Prop := Eq (sign z) (.some .τ)
def ZInt.IsPos.pos (p : Pos) : IsPos (ZInt.pos p) := Eq.refl _
def ZInt.NonNeg.pos (p : Pos) : NonNeg (ZInt.pos p) :=
  fun h => bool_false_ne_true (congrArg (fun t => bySign t true false false) h)
def ZInt.NonNeg.zero : NonNeg ZInt.zero := fun h => phase_ne_neutral h.symm
def ZInt.le (a b : ZInt) : Prop := NonNeg (sub b a)
def ZInt.lt (a b : ZInt) : Prop := IsPos (sub b a)
def ZInt.isPos_of_bool : (z : ZInt) → Eq (isPosBool z) true → IsPos z :=
  cases (fun h => False.elim (bool_false_ne_true h)) (fun p _ => IsPos.pos p)
    (fun _ h => False.elim (bool_false_ne_true h))
def ZInt.isNonNeg_of_bool : (z : ZInt) → Eq (isNonNegBool z) true → NonNeg z :=
  cases (fun _ => NonNeg.zero) (fun p _ => NonNeg.pos p) (fun _ h => False.elim (bool_false_ne_true h))

-- The two coordinates count positive and negative units.
def ZInt.toPair : ZInt → Prod PNat PNat :=
  cases (.zero, .zero) (fun p => (p.toNat, .zero)) (fun p => (.zero, p.toNat))
def ZInt.pairEq (a b : Prod PNat PNat) := Eq (PNat.add a.1 b.2) (PNat.add b.1 a.2)

def ZInt.eq_of_pairEq : (a b : ZInt) → pairEq (toPair a) (toPair b) → Eq a b :=
  cases
    (cases (fun _ => rfl)
      (fun q h => False.elim (Pos.toNat_ne_zero q h.symm))
      (fun q h => False.elim (Pos.toNat_ne_zero q (Eq.trans (nat_zero_add q.toNat).symm h))))
    (fun p => cases (fun h => False.elim (Pos.toNat_ne_zero p h))
      (fun q h => congrArg pos (Pos.toNat_inj p q h))
      (fun q h => False.elim (Pos.toNat_ne_zero q (nat_add_zero_right p.toNat q.toNat h))))
    (fun p => cases
      (fun h => False.elim (Pos.toNat_ne_zero p (Eq.trans (nat_zero_add p.toNat).symm h.symm)))
      (fun q h => False.elim (Pos.toNat_ne_zero p (nat_add_zero_right q.toNat p.toNat h.symm)))
      (fun q h => congrArg neg (Pos.toNat_inj p q
        (Eq.trans (nat_zero_add p.toNat).symm (Eq.trans h.symm (nat_zero_add q.toNat))))))

def ZInt.pairEq_add {a b c d : Prod PNat PNat} (h : pairEq a b) (k : pairEq c d) :
    pairEq (a.1.add c.1, a.2.add c.2) (b.1.add d.1, b.2.add d.2) :=
  (nat_add_rearr4 a.1 c.1 b.2 d.2).trans
    ((congrArg2 PNat.add h k).trans (nat_add_rearr4 b.1 d.1 a.2 c.2).symm)
def ZInt.Rep (z : ZInt) (p q : PNat) := pairEq (toPair z) (p, q)
def ZInt.Rep.double {p q : PNat} : ∀ {z : ZInt}, Rep z p q →
    Rep z.double (PNat.add p p) (PNat.add q q) :=
  @cases _ (fun h => pairEq_add h h) (fun _ h => pairEq_add h h) (fun _ h => pairEq_add h h)

def ZInt.doublePred_pair {p q : PNat} : (z : ZInt) → Rep z p q →
    Rep z.doublePred (PNat.add p p) (PNat.succ (PNat.add q q)) :=
  cases (fun h => congrArg PNat.succ h.double)
    (fun r h => Eq.trans (nat_succ_add r.predDouble.toNat (PNat.add q q)).symm
      (Eq.trans (congrArg (fun t => PNat.add t (PNat.add q q)) (Pos.toNat_predDouble r)) h.double))
    (fun _ h => congrArg PNat.succ h.double)

def ZInt.pairEq_swap {a b : Prod PNat PNat} (h : pairEq a b) : pairEq (a.2, a.1) (b.2, b.1) :=
  (nat_add_comm a.2 b.1).trans (h.symm.trans (nat_add_comm a.1 b.2))
def ZInt.flip {p q : PNat} : (z : ZInt) → Rep z p q → Rep z.negOp q p :=
  cases (fun h => pairEq_swap h) (fun _ h => pairEq_swap h) (fun _ h => pairEq_swap h)

def ZInt.subPos_pair : (p q : Pos) → Rep (subPos p q) p.toNat q.toNat :=
  Pos.rec
    (Pos.cases rfl
      (fun q => flip (pos q.predDouble) (Pos.toNat_predDouble q))
      (fun q => flip (pos (.xO q)) rfl))
    (fun p ih => Pos.cases (Pos.toNat_predDouble p)
      (fun q => (ih q).double) (fun q => doublePred_pair _ (ih q)))
    (fun _ ih => Pos.cases rfl
      (fun q => flip _ (doublePred_pair _ (flip _ (ih q))))
      (fun q => Eq.trans (congrArg PNat.succ (ih q).double) (nat_succ_add _ _).symm))

def ZInt.add_pair : (a b : ZInt) → Rep (add a b)
    (PNat.add (toPair a).1 (toPair b).1) (PNat.add (toPair a).2 (toPair b).2) :=
  cases
    (fun b => congrArg2 PNat.add (nat_zero_add (toPair b).1).symm (nat_zero_add (toPair b).2))
    (fun p => cases rfl (Pos.toNat_add p)
      (fun q => Eq.trans (congrArg (PNat.add _) (nat_zero_add q.toNat)) (subPos_pair p q)))
    (fun p => cases rfl
      (fun q => Eq.trans (subPos_pair q p)
        (congrArg (fun t => PNat.add t _) (nat_zero_add q.toNat).symm))
      (fun q => flip (pos (Pos.add p q)) (Pos.toNat_add p q)))

def ZInt.pairEq_trans {a b c : Prod PNat PNat} (h1 : pairEq a b) (h2 : pairEq b c) : pairEq a c :=
  -- Add the two coordinates of b. The rotation exposes both hypotheses at once.
  nat_add_right_cancel (k := PNat.add b.2 b.1)
    (Eq.trans (PNat.rotate_sum a.1 c.2 b.2 b.1)
      (Eq.trans (congrArg2 PNat.add h1 h2)
        (Eq.trans (nat_add_comm _ _) (PNat.rotate_sum c.1 a.2 b.2 b.1).symm)))

/-! ### `ZInt` ring laws -/
def ZInt.one : ZInt := pos Pos.xH
def ZInt.negOne : ZInt := neg Pos.xH
def ZInt.rep (x : ZInt) : Rep x (toPair x).1 (toPair x).2 := rfl
def ZInt.Rep.plus {a b : ZInt} {x y u v : PNat} (ha : Rep a x y) (hb : Rep b u v) :
    Rep (add a b) (PNat.add x u) (PNat.add y v) :=
  pairEq_trans (add_pair a b) (pairEq_add ha hb)

def ZInt.identify {a b : ZInt} {x y u v : PNat} (ha : Rep a x y) (hb : Rep b u v)
    (hx : Eq x u) (hy : Eq y v) : Eq a b :=
  eq_of_pairEq _ _ (pairEq_trans ha
    (pairEq_trans (b := (u,v)) (congrArg2 PNat.add hx hy.symm) (Eq.symm hb)))
def ZInt.zero_add (a : ZInt) : Eq (add zero a) a := Eq.refl a
def ZInt.add_zero : ∀ a : ZInt, Eq (add a zero) a := cases rfl (fun _ => rfl) (fun _ => rfl)
def ZInt.add_comm (a b : ZInt) : Eq (add a b) (add b a) :=
  identify (add_pair a b) (add_pair b a) (nat_add_comm _ _) (nat_add_comm _ _)

def ZInt.add_assoc (a b c : ZInt) : Eq (add (add a b) c) (add a (add b c)) :=
  identify ((add_pair a b).plus (rep c)) ((rep a).plus (add_pair b c))
    (nat_add_assoc _ _ _) (nat_add_assoc _ _ _)
def ZInt.neg_neg : ∀ a : ZInt, Eq (negOp (negOp a)) a := cases rfl (fun _ => rfl) (fun _ => rfl)
def ZInt.neg_add (a b : ZInt) : Eq (negOp (add a b)) (add (negOp a) (negOp b)) :=
  identify (flip _ (add_pair a b)) ((flip _ (rep a)).plus (flip _ (rep b))) rfl rfl
def ZInt.sub_self (a : ZInt) : Eq (sub a a) zero :=
  eq_of_pairEq _ _ (pairEq_trans ((rep a).plus (flip _ (rep a)))
    (Eq.trans (nat_add_comm (toPair a).1 (toPair a).2) (nat_zero_add _).symm))
def ZInt.zero_mul (a : ZInt) : Eq (mul zero a) zero := Eq.refl zero
def ZInt.mul_zero : ∀ a : ZInt, Eq (mul a zero) zero := byMagnitude rfl (fun _ _ => rfl)
def ZInt.one_mul : ∀ a : ZInt, Eq (mul one a) a := cases rfl (fun _ => rfl) (fun _ => rfl)

def ZInt.mul_comm : (a b : ZInt) → Eq (mul a b) (mul b a) :=
  have comm : ∀ s t, Eq (θ.product s t) (θ.product t s) :=
    θ.cases (θ.cases rfl rfl) (θ.cases rfl rfl)
  byMagnitude (fun b => (mul_zero b).symm) fun s p =>
    byMagnitude rfl fun t q => congrArg2 signed (comm s t)
      (Pos.toNat_inj _ _ (Eq.trans (Pos.toNat_mul p q)
        (Eq.trans (nat_mul_comm _ _) (Pos.toNat_mul q p).symm)))
def ZInt.mul_one (a : ZInt) := (mul_comm a one).trans (one_mul a)
def ZInt.neg_mul : (a b : ZInt) → Eq (mul (negOp a) b) (negOp (mul a b)) :=
  byMagnitude (fun _ => rfl) fun _ _ => cases rfl (fun _ => rfl) (fun _ => rfl)
def ZInt.mul_neg (a b : ZInt) :=
  (mul_comm a (negOp b)).trans ((neg_mul b a).trans (congrArg negOp (mul_comm b a)))
def ZInt.neg_one_mul (a : ZInt) := (neg_mul one a).trans (congrArg negOp (one_mul a))

def ZInt.Rep.scale (p : Pos) {a : ZInt} {x y : PNat} (h : Rep a x y) :
    Rep (mul (pos p) a) (PNat.mul p.toNat x) (PNat.mul p.toNat y) :=
  have scaled : (b : ZInt) → Rep (mul (pos p) b)
      (PNat.mul p.toNat (toPair b).1) (PNat.mul p.toNat (toPair b).2) :=
    cases rfl (Pos.toNat_mul p) (fun q => flip (pos (Pos.mul p q)) (Pos.toNat_mul p q))
  pairEq_trans (scaled a) (Eq.trans (nat_left_distrib p.toNat (toPair a).1 y).symm
    (Eq.trans (congrArg (PNat.mul p.toNat) h) (nat_left_distrib _ _ _)))

def ZInt.mul_add (a b c : ZInt) : Eq (mul a (add b c)) (add (mul a b) (mul a c)) :=
  have dist (p : Pos) := identify ((add_pair b c).scale p)
    (((rep b).scale p).plus ((rep c).scale p)) (nat_left_distrib _ _ _) (nat_left_distrib _ _ _)
  cases (P := fun x => Eq (mul x (add b c)) (add (mul x b) (mul x c))) rfl dist
    (fun p => Eq.trans (neg_mul (pos p) _)
      (Eq.trans (congrArg negOp (dist p)) (Eq.trans (neg_add _ _)
        (congrArg2 add (neg_mul (pos p) b).symm (neg_mul (pos p) c).symm)))) a

def ZInt.add_mul (a b c : ZInt) : Eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  Eq.trans (mul_comm (add a b) c)
    (Eq.trans (mul_add c a b) (congrArg2 add (mul_comm c a) (mul_comm c b)))
def ZInt.mul_sub (a b c : ZInt) := (mul_add a b (negOp c)).trans (congrArg (add (mul a b)) (mul_neg a c))
def ZInt.sub_mul (a b c : ZInt) := (add_mul a (negOp b) c).trans (congrArg (add (mul a c)) (neg_mul b c))

def ZInt.mul_assoc : (a b c : ZInt) → Eq (mul (mul a b) c) (mul a (mul b c)) :=
  have assoc : ∀ s t u, Eq (θ.product (θ.product s t) u) (θ.product s (θ.product t u)) :=
    θ.cases (θ.cases (θ.cases rfl rfl) (θ.cases rfl rfl)) (θ.cases (θ.cases rfl rfl) (θ.cases rfl rfl))
  byMagnitude (fun _ _ => rfl) fun s p =>
    byMagnitude (fun _ => rfl) fun t q =>
      byMagnitude rfl fun u r => congrArg2 signed (assoc s t u)
        (Pos.toNat_inj _ _ (Eq.trans (Pos.toNat_mul _ _)
          (Eq.trans (congrArg (fun n => PNat.mul n r.toNat) (Pos.toNat_mul p q))
            (Eq.trans (nat_mul_assoc _ _ _) (Eq.trans (congrArg (PNat.mul _) (Pos.toNat_mul q r).symm)
              (Pos.toNat_mul _ _).symm)))))

def ZInt.mul_right_comm (a b c : ZInt) :=
  (mul_assoc a b c).trans ((congrArg (mul a) (mul_comm b c)).trans (mul_assoc a c b).symm)
def ZInt.mul_left_comm (a b c : ZInt) :=
  (mul_assoc a b c).symm.trans ((congrArg (fun t => mul t c) (mul_comm a b)).trans (mul_assoc b a c))
def ZInt.mul_mul_mul_comm := exchange4 mul mul_assoc mul_comm

/-! ### Order and cancellation -/
def ZInt.zero_ne_pos {p : Pos} (h : Eq zero (pos p)) := phase_ne_neutral (congrArg sign h).symm
def ZInt.zero_ne_neg {p : Pos} (h : Eq zero (neg p)) := phase_ne_neutral (congrArg sign h).symm
def ZInt.nonneg_neg_false {p : Pos} (h : NonNeg (neg p)) := h rfl
def ZInt.sub_eq_zero_of_eq {a b : ZInt} (h : Eq a b) : Eq (sub a b) zero :=
  Eq.trans (congrArg (fun t => sub t b) h) (sub_self b)

def ZInt.eq_of_sub_eq_zero {a b : ZInt} (h : Eq (sub a b) zero) : Eq a b :=
  have balance := (rep a).plus (flip _ (rep b))
  have e := Eq.subst (motive := fun z => Rep z _ _) h balance
  eq_of_pairEq _ _ (Eq.trans (Eq.symm e)
    (Eq.trans (nat_zero_add _) (nat_add_comm _ _)))
def ZInt.beq_eq (x y : ZInt) (h : Eq (beq x y) true) : Eq x y := eq_of_sub_eq_zero (neutral_of_true _ h)
def ZInt.mul_eq_zero : ∀ {a b : ZInt}, Eq (mul a b) zero → Or (Eq a zero) (Eq b zero) :=
  @byMagnitude _ (fun {_} _ => .inl rfl) fun _ _ =>
    @byMagnitude _ (fun _ => .inr rfl) fun _ _ h =>
      False.elim (bool_false_ne_true (congrArg Option.isNone h))

def ZInt.eq_of_mul_eq_mul_right {a b c : ZInt} (hc : Ne c zero) (h : Eq (mul a c) (mul b c)) : Eq a b :=
  match mul_eq_zero (Eq.trans (sub_mul a b c) (sub_eq_zero_of_eq h)) with
  | .inl hab => eq_of_sub_eq_zero hab
  | .inr hcz => False.elim (hc hcz)
def ZInt.le_refl (a : ZInt) := Eq.subst (motive := NonNeg) (Eq.symm (sub_self a)) NonNeg.zero
def ZInt.nonneg_of_zero_le {a : ZInt} (h : le zero a) := Eq.subst (motive := NonNeg) (add_zero a) h
def ZInt.zero_le_of_nonneg {a : ZInt} (h : NonNeg a) := Eq.subst (motive := NonNeg) (add_zero a).symm h

def ZInt.NonNeg.cases {P : ZInt → Prop} (z : P ZInt.zero) (p : (n : Pos) → P (ZInt.pos n)) :
    (a : ZInt) → NonNeg a → P a :=
  ZInt.cases (fun _ => z) (fun n _ => p n) (fun _ h => False.elim (nonneg_neg_false h))

def ZInt.add_nonneg {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b) : NonNeg (add a b) :=
  NonNeg.cases (P := fun x => NonNeg (add x b)) hb
    (fun p => NonNeg.cases (P := fun y => NonNeg (add (pos p) y))
      (NonNeg.pos p) (fun q => NonNeg.pos (Pos.add p q)) b hb) a ha

def ZInt.sign_mul_pos : ∀ {a : ZInt}, IsPos a → (b : ZInt) → Eq (sign (mul a b)) (sign b) :=
  @cases _ (fun h => False.elim (phase_ne_neutral h.symm))
    (fun _ _ => cases rfl (fun _ => rfl) (fun _ => rfl))
    (fun _ h => False.elim (NonNeg.pos Pos.xH h.symm))

def ZInt.mul_nonneg {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b) : NonNeg (mul a b) :=
  NonNeg.cases (P := fun x => NonNeg (mul x b)) NonNeg.zero
    (fun p e => hb (Eq.trans (sign_mul_pos (IsPos.pos p) b).symm e)) a ha
def ZInt.mul_pos {a b : ZInt} (ha : IsPos a) (hb : IsPos b) := Eq.trans (sign_mul_pos ha b) hb
def ZInt.nonneg_of_isPos {a : ZInt} (h : IsPos a) : NonNeg a := fun e => NonNeg.pos .xH (h.symm.trans e)
def ZInt.ne_zero_of_isPos {a : ZInt} (h : IsPos a) : Ne a zero :=
  fun e => phase_ne_neutral (Eq.trans (Eq.symm h) (congrArg sign e))
def ZInt.mul_le_mul_of_nonneg_right {a b c : ZInt} (h : le a b) (hc : NonNeg c) : le (mul a c) (mul b c) :=
  Eq.subst (motive := NonNeg) (sub_mul b a c) (mul_nonneg h hc)

def ZInt.nonneg_of_mul_nonneg_right {a b : ZInt} (hab : NonNeg (mul a b)) (ha : IsPos a) : NonNeg b :=
  fun e => hab (Eq.trans (sign_mul_pos ha b) e)
def ZInt.sq_nonneg : (a : ZInt) → NonNeg (mul a a) :=
  cases NonNeg.zero (fun p => NonNeg.pos (Pos.mul p p)) (fun p => NonNeg.pos (Pos.mul p p))

def ZInt.eq_zero_of_nonneg_add_eq_zero {a b : ZInt} (ha : NonNeg a) (hb : NonNeg b) :
    Eq (add a b) zero → And (Eq a zero) (Eq b zero) :=
  NonNeg.cases (P := fun x => Eq (add x b) zero → And (Eq x zero) (Eq b zero)) (fun h => ⟨rfl, h⟩)
    (fun p => NonNeg.cases (P := fun y => Eq (add (pos p) y) zero → And (Eq (pos p) zero) (Eq y zero))
      (fun h => ⟨h, rfl⟩) (fun _ h => False.elim (zero_ne_pos h.symm)) b hb) a ha

def ZInt.sq_eq_zero_of_mul {a : ZInt} (h : Eq (mul a a) zero) : Eq a zero :=
  match mul_eq_zero h with
  | .inl e | .inr e => e

/-! ## Rationals with positive denominators -/
-- Memory 2 holds the numerator and positive denominator.
def Fraction (A : Type) : Type :=
  let (n, d) := (Primes.Memory.«2».tick 0).pair.get rfl
  let field (k : Char) := cond (k.beq 1) A Pos
  Prod (field n) (field d)

def Fraction.mk {A : Type} (num : A) (den : Pos) : Fraction A := (num, den)
def Fraction.num {A : Type} (x : Fraction A) : A := x.1
def Fraction.den {A : Type} (x : Fraction A) : Pos := x.2

-- Time 2 exchanges the two inputs, selecting the opposite denominator.
def Fraction.cross {A B : Type} (scale : A → ZInt → A) (combine : A → A → B)
    (a b : Fraction A) : B :=
  let input (k : Char) := cond (k.beq 1) a b
  let product (k : Char) := scale (input k).num (ZInt.pos (input (2 k)).den)
  combine (product 1) (product 2)

def QRat := Fraction ZInt
def QRat.cross {B : Type} (f : ZInt → ZInt → B) := Fraction.cross ZInt.mul f
def QRat.denZ (a : QRat) : ZInt := ZInt.pos a.den
def QRat.den_ne_zero (a : QRat) : Ne a.denZ ZInt.zero := ZInt.ne_zero_of_isPos (ZInt.IsPos.pos a.den)
def QRat.ofZInt (n : ZInt) : QRat := .mk n Pos.xH
def QRat.zero : QRat := ofZInt ZInt.zero
def QRat.one : QRat := ofZInt ZInt.one
def QRat.rat (n : ZInt) (d : Pos) : QRat := .mk n d
def QRat.neg (a : QRat) : QRat := .mk (ZInt.negOp a.num) a.den
def QRat.add (a b : QRat) : QRat := .mk (cross ZInt.add a b) (Pos.mul a.den b.den)
def QRat.sub (a b : QRat) : QRat := add a (neg b)
def QRat.mul (a b : QRat) : QRat := .mk (ZInt.mul a.num b.num) (Pos.mul a.den b.den)
def QRat.divPos (a : QRat) (d : Pos) : QRat := .mk a.num (Pos.mul a.den d)
def QRat.scaleRat (n : ZInt) (d : Pos) (a : QRat) : QRat := mul (rat n d) a
def QRat.pow (a : QRat) : PNat -> QRat := PNat.fold one (mul a)
def QRat.Eqv (a b : QRat) : Prop := cross Eq a b
def QRat.Le (a b : QRat) : Prop := cross ZInt.le a b
def QRat.eqv_refl (a : QRat) : Eqv a a := Eq.refl _
def QRat.eqv_symm {a b : QRat} (h : Eqv a b) : Eqv b a := Eq.symm h

def QRat.eqv_trans {a b c : QRat} (hab : Eqv a b) (hbc : Eqv b c) : Eqv a c :=
  ZInt.eq_of_mul_eq_mul_right (den_ne_zero b)
    ((ZInt.mul_right_comm a.num c.denZ b.denZ).trans ((congrArg (fun n => ZInt.mul n c.denZ) hab).trans
      ((ZInt.mul_right_comm _ _ _).trans ((congrArg (fun n => ZInt.mul n a.denZ) hbc).trans
        (ZInt.mul_right_comm _ _ _)))))
def QRat.num_zero_of_eqv_zero {a : QRat} (h : Eqv a zero) : Eq a.num ZInt.zero := (ZInt.mul_one a.num).symm.trans h
def QRat.eqv_zero_of_num_zero {a : QRat} (h : Eq a.num ZInt.zero) : Eqv a zero := (ZInt.mul_one a.num).trans h
def QRat.neg_congr {a b : QRat} (h : Eqv a b) : Eqv (neg a) (neg b) :=
  (ZInt.neg_mul a.num b.denZ).trans ((congrArg ZInt.negOp h).trans (ZInt.neg_mul _ _).symm)
def QRat.mul_congr {a1 a2 b1 b2 : QRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (mul a1 b1) (mul a2 b2) :=
  (ZInt.mul_mul_mul_comm a1.num b1.num a2.denZ b2.denZ).trans
    ((congrArg2 ZInt.mul ha hb).trans (ZInt.mul_mul_mul_comm _ _ _ _).symm)

-- The second factor is a fraction representing one in two ways.
theorem QRat.cross_congr {a b c d : QRat} (ha : Eqv a c) (hb : Eqv b d) (f : ZInt → ZInt → ZInt)
    (dist : ∀ x y z, Eq (ZInt.mul (f x y) z) (f (ZInt.mul x z) (ZInt.mul y z))) :
    Eq (ZInt.mul (cross f a b) (ZInt.mul c.denZ d.denZ)) (ZInt.mul (cross f c d) (ZInt.mul a.denZ b.denZ)) :=
  have unit (x y : QRat) : Eqv (rat x.denZ x.den) (rat y.denZ y.den) := ZInt.mul_comm _ _
  have swap (x y z w : QRat) := congrArg (ZInt.mul (ZInt.mul x.num y.denZ)) (ZInt.mul_comm z.denZ w.denZ)
  have second := (swap b a c d).trans ((mul_congr hb (unit a c)).trans (swap d c b a))
  Eq.trans (dist _ _ _) (Eq.trans (congrArg2 f (mul_congr ha (unit b d)) second) (dist _ _ _).symm)

def QRat.add_congr {a1 a2 b1 b2 : QRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (add a1 b1) (add a2 b2) :=
  cross_congr ha hb ZInt.add ZInt.add_mul
def QRat.sub_congr {a1 a2 b1 b2 : QRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) := add_congr ha (neg_congr hb)

def QRat.divPos_congr {a b : QRat} (d : Pos) (h : Eqv a b) : Eqv (divPos a d) (divPos b d) :=
  (ZInt.mul_assoc a.num b.denZ (ZInt.pos d)).symm.trans
    ((congrArg (fun t => ZInt.mul t (ZInt.pos d)) h).trans (ZInt.mul_assoc _ _ _))

def QRat.le_congr {a1 a2 b1 b2 : QRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) (h : Le a1 b1) : Le a2 b2 :=
  have e := cross_congr ha hb (fun x y => ZInt.sub y x) (fun x y => ZInt.sub_mul y x)
  ZInt.nonneg_of_mul_nonneg_right (Eq.subst (motive := ZInt.NonNeg) (e.trans (ZInt.mul_comm _ _))
    (ZInt.mul_nonneg h (ZInt.NonNeg.pos (mul a2 b2).den))) (ZInt.IsPos.pos (mul a1 b1).den)
def QRat.add_comm (a b : QRat) : Eqv (add a b) (add b a) :=
  congrArg2 ZInt.mul (ZInt.add_comm _ _) (ZInt.mul_comm b.denZ a.denZ)

def QRat.add_assoc (a b c : QRat) : Eqv (add (add a b) c) (add a (add b c)) :=
  have expand := congrArg (fun x => ZInt.add x (ZInt.mul c.num (add a b).denZ))
    (ZInt.add_mul (ZInt.mul a.num b.denZ) (ZInt.mul b.num a.denZ) c.denZ)
  have factor := (congrArg2 ZInt.add (ZInt.mul_right_comm b.num a.denZ c.denZ)
    ((ZInt.mul_assoc c.num a.denZ b.denZ).symm.trans (ZInt.mul_right_comm _ _ _))).trans
    (ZInt.add_mul _ _ _).symm
  congrArg2 ZInt.mul (expand.trans ((ZInt.add_assoc _ _ _).trans
    (congrArg2 ZInt.add (ZInt.mul_assoc _ _ _) factor))) (ZInt.mul_assoc a.denZ b.denZ c.denZ).symm
def QRat.zero_add (a : QRat) : Eqv (add zero a) a := congrArg (ZInt.mul · a.denZ) (ZInt.mul_one a.num)
def QRat.add_zero (a : QRat) : Eqv (add a zero) a := eqv_trans (add_comm a zero) (zero_add a)
def QRat.mul_comm (a b : QRat) : Eqv (mul a b) (mul b a) :=
  congrArg2 ZInt.mul (ZInt.mul_comm a.num b.num) (ZInt.mul_comm b.denZ a.denZ)
def QRat.mul_assoc (a b c : QRat) : Eqv (mul (mul a b) c) (mul a (mul b c)) :=
  congrArg2 ZInt.mul (ZInt.mul_assoc _ _ _) (ZInt.mul_assoc a.denZ b.denZ c.denZ).symm
def QRat.one_mul (a : QRat) : Eqv (mul one a) a := congrArg (ZInt.mul · a.denZ) (ZInt.one_mul a.num)
def QRat.mul_one (a : QRat) : Eqv (mul a one) a := eqv_trans (mul_comm a one) (one_mul a)
def QRat.zero_mul (a : QRat) : Eqv (mul zero a) zero := Eq.refl ZInt.zero
def QRat.mul_zero (a : QRat) : Eqv (mul a zero) zero := eqv_trans (mul_comm a zero) (zero_mul a)

-- In the two cross products, a common scale can pass from one
-- fraction's denominator to its numerator.
def QRat.rescale (a b : QRat) (k : ZInt)
    (hn : Eq b.num (ZInt.mul k a.num)) (hd : Eq b.denZ (ZInt.mul k a.denZ)) : Eqv a b :=
  (congrArg (ZInt.mul a.num) hd).trans ((ZInt.mul_left_comm _ _ _).trans
    ((ZInt.mul_assoc _ _ _).symm.trans (congrArg (fun n => ZInt.mul n a.denZ) hn.symm)))

def QRat.mul_add (a b c : QRat) : Eqv (mul a (add b c)) (add (mul a b) (mul a c)) :=
  have factor (x y z : ZInt) := (ZInt.mul_left_comm (ZInt.mul x y) a.denZ z).trans
    (congrArg (ZInt.mul a.denZ) (ZInt.mul_assoc x y z))
  rescale _ _ a.denZ
    (Eq.trans (congrArg2 ZInt.add (factor a.num b.num c.denZ) (factor a.num c.num b.denZ))
      (Eq.trans (ZInt.mul_add a.denZ _ _).symm (congrArg (ZInt.mul a.denZ) (ZInt.mul_add a.num _ _).symm)))
    (factor a.denZ b.denZ c.denZ)

def QRat.add_mul (a b c : QRat) : Eqv (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eqv_trans (mul_comm _ _) (eqv_trans (mul_add _ _ _) (add_congr (mul_comm _ _) (mul_comm _ _)))
def QRat.neg_add_distrib (a b : QRat) : Eqv (neg (add a b)) (add (neg a) (neg b)) :=
  congrArg (fun t => ZInt.mul t (add a b).denZ) ((ZInt.neg_add _ _).trans
    (congrArg2 ZInt.add (ZInt.neg_mul _ _).symm (ZInt.neg_mul _ _).symm))
def QRat.ofZInt_add (m n : ZInt) : Eqv (ofZInt (ZInt.add m n)) (add (ofZInt m) (ofZInt n)) :=
  congrArg (fun t => ZInt.mul t ZInt.one) ((ZInt.mul_one _).symm.trans (ZInt.add_mul m n _))
def QRat.ofZInt_mul (m n : ZInt) : Eqv (ofZInt (ZInt.mul m n)) (mul (ofZInt m) (ofZInt n)) := Eq.refl _

def QRat.pow_add (x : QRat) : ∀ a b, Eqv (pow x (PNat.add a b)) (mul (pow x a) (pow x b)) :=
  fun a => PNat.rec (eqv_symm (mul_one _)) fun b ih =>
    eqv_trans (mul_congr rfl ih) (eqv_trans (eqv_symm (mul_assoc x (pow x a) (pow x b)))
      (eqv_trans (mul_congr (mul_comm _ _) rfl) (mul_assoc _ _ _)))

def QRat.divPos_add_same (a b : QRat) (d : Pos) : Eqv (divPos (add a b) d) (add (divPos a d) (divPos b d)) :=
  have divide (x : QRat) : Eqv (mul x (rat ZInt.one d)) (divPos x d) :=
    congrArg (fun n => ZInt.mul n (divPos x d).denZ) (ZInt.mul_one x.num)
  eqv_trans (eqv_symm (divide _)) (eqv_trans (add_mul _ _ _) (add_congr (divide _) (divide _)))

-- Either tick can supply the scale, so the shared denominator may be
-- written in either order.
def QRat.divPos_scale (a : QRat) (d k dk : Pos)
    (h : Eq (ZInt.pos dk) (ZInt.mul (ZInt.pos k) (ZInt.pos d))) :
    Eqv (divPos (mul (ofZInt (ZInt.pos k)) a) dk) (divPos a d) :=
  eqv_symm (rescale _ _ (ZInt.pos k) rfl ((congrArg (ZInt.mul a.denZ) h).trans (ZInt.mul_left_comm _ _ _)))

def QRat.divPos_add_gen (a b : QRat) (dp dq : Pos) :
    Eqv (divPos (add (mul (ofZInt (ZInt.pos dq)) a) (mul (ofZInt (ZInt.pos dp)) b)) (Pos.mul dp dq))
        (add (divPos a dp) (divPos b dq)) :=
  eqv_trans (divPos_add_same _ _ (Pos.mul dp dq))
    (add_congr (divPos_scale a dp dq _ (ZInt.mul_comm (ZInt.pos dp) (ZInt.pos dq)))
      (divPos_scale b dq dp _ rfl))

def QRat.divPos_mul (a b : QRat) (dp dq : Pos) :
    Eqv (divPos (mul a b) (Pos.mul dp dq)) (mul (divPos a dp) (divPos b dq)) :=
  congrArg (ZInt.mul (mul a b).num) (ZInt.mul_mul_mul_comm a.denZ (ZInt.pos dp) b.denZ (ZInt.pos dq))
def QRat.divPos_divPos (a : QRat) (dp dq : Pos) : Eqv (divPos a (Pos.mul dp dq)) (divPos (divPos a dp) dq) :=
  congrArg (ZInt.mul a.num) (ZInt.mul_assoc a.denZ (ZInt.pos dp) (ZInt.pos dq))

def QRat.sub_num (a b : QRat) : Eq (sub a b).num (cross ZInt.sub a b) :=
  congrArg (ZInt.add (ZInt.mul a.num b.denZ)) (ZInt.neg_mul b.num a.denZ)
def QRat.eqv_of_sub_eqv_zero {a b : QRat} (h : Eqv (sub a b) zero) : Eqv a b :=
  ZInt.eq_of_sub_eq_zero ((sub_num a b).symm.trans (num_zero_of_eqv_zero h))
def QRat.sub_eqv_zero_of_eqv {a b : QRat} (h : Eqv a b) : Eqv (sub a b) zero :=
  eqv_zero_of_num_zero ((sub_num a b).trans (ZInt.sub_eq_zero_of_eq h))

def QRat.num_nonneg_of_nonneg {a : QRat} (h : Le zero a) : ZInt.NonNeg a.num :=
  Eq.subst (motive := ZInt.NonNeg) (ZInt.mul_one a.num) (ZInt.nonneg_of_zero_le h)
def QRat.nonneg_of_num_nonneg {a : QRat} (h : ZInt.NonNeg a.num) : Le zero a :=
  ZInt.zero_le_of_nonneg (Eq.subst (motive := ZInt.NonNeg) (ZInt.mul_one a.num).symm h)
def QRat.le_of_sub_nonneg {a b : QRat} (h : Le zero (sub a b)) : Le b a :=
  Eq.subst (motive := ZInt.NonNeg) (sub_num a b) (num_nonneg_of_nonneg h)
def QRat.sub_nonneg_of_le {a b : QRat} (h : Le b a) : Le zero (sub a b) :=
  nonneg_of_num_nonneg (Eq.subst (motive := ZInt.NonNeg) (sub_num a b).symm h)

def QRat.cross_nonneg {a : QRat} (h : Le zero a) (b : QRat) : ZInt.NonNeg (ZInt.mul a.num b.denZ) :=
  ZInt.mul_nonneg (num_nonneg_of_nonneg h) (ZInt.NonNeg.pos b.den)
def QRat.add_nonneg {a b : QRat} (ha : Le zero a) (hb : Le zero b) : Le zero (add a b) :=
  nonneg_of_num_nonneg (ZInt.add_nonneg (cross_nonneg ha b) (cross_nonneg hb a))
def QRat.mul_nonneg {a b : QRat} (ha : Le zero a) (hb : Le zero b) : Le zero (mul a b) :=
  nonneg_of_num_nonneg (ZInt.mul_nonneg (num_nonneg_of_nonneg ha) (num_nonneg_of_nonneg hb))
def QRat.sq_nonneg (a : QRat) : Le zero (mul a a) := nonneg_of_num_nonneg (ZInt.sq_nonneg a.num)
def QRat.rat_nonneg {n : ZInt} (d : Pos) (hn : ZInt.NonNeg n) : Le zero (rat n d) := nonneg_of_num_nonneg hn

def QRat.artin_cancel {d g : QRat} (hd : ZInt.IsPos d.num) (hdg : Le zero (mul d g)) : Le zero g :=
  nonneg_of_num_nonneg (ZInt.nonneg_of_mul_nonneg_right (num_nonneg_of_nonneg hdg) hd)

def QRat.add_nonneg_eq_zero {a b : QRat} (ha : Le zero a) (hb : Le zero b)
    (hab : Eqv (add a b) zero) : And (Eqv a zero) (Eqv b zero) :=
  have pair := ZInt.eq_zero_of_nonneg_add_eq_zero (cross_nonneg ha b) (cross_nonneg hb a)
    (num_zero_of_eqv_zero hab)
  have cancel (x y : QRat) (h : Eq (ZInt.mul x.num y.denZ) ZInt.zero) : Eqv x zero :=
    eqv_zero_of_num_zero (ZInt.eq_of_mul_eq_mul_right (den_ne_zero y) h)
  And.intro (cancel a b pair.left) (cancel b a pair.right)

def QRat.pos_mul_sq_eq_zero {w s : QRat} (hw : ZInt.IsPos w.num)
    (h : Eqv (mul w (mul s s)) zero) : Eqv s zero :=
  eqv_zero_of_num_zero (ZInt.sq_eq_zero_of_mul (ZInt.eq_of_mul_eq_mul_right
    (ZInt.ne_zero_of_isPos hw) ((ZInt.mul_comm _ w.num).trans (num_zero_of_eqv_zero h))))

/-! ## Witnesses and stages -/
def N1.Empty : Type := Cycle.State []
def N1.Unit : Type := Cycle.State 1
def N1.Unit.tt : N1.Unit := PUnit.unit

-- A proof picks out the sole tick of 1 exactly when P holds.
def N1.PropLift (P : Prop) : Type u := PProd (Cycle.State 1) P
def N1.PropLift.mk {P : Prop} (proof : P) : N1.PropLift P := ⟨PUnit.unit, proof⟩
def N1.PropLift.eq {A : Sort u} (a b : A) : Type v := N1.PropLift (Eq a b)

def N1.Pair (A : Type u) (B : Type v) := Prod A B

-- A lift carries one copy of A, indexed by the unique tick of 1.
def N1.ULift (A : Type u) : Type (max u v) := Prod ((Cycle.State 1 : Type v)) A
def N1.ULift.up {A : Type u} (x : A) : N1.ULift A := ⟨PUnit.unit, x⟩

-- The two ticks select which payload is present, even across universes.
def N1.Sum (A : Type u) (B : Type v) :=
  Sigma θ (fun s => s.choose (ULift A : Type (max u v)) (ULift B : Type (max v u)))

def N1.Sum.inl {A : Type u} {B : Type v} (a : A) : N1.Sum A B := ⟨.τ, N1.ULift.up a⟩
def N1.Sum.inr {A : Type u} {B : Type v} (b : B) : N1.Sum A B := ⟨.π, N1.ULift.up b⟩
def N1.Eq (A : Type u) (a b : A) : Type u := N1.PropLift.eq a b
def N1.Eq.refl {A : Type u} {a : A} : N1.Eq A a a := N1.PropLift.mk rfl
def N1.PropWitness {P : Sort u} (w : P) : Type v := N1.PropLift.eq w w
def N1.PropWitness.witness {P : Sort mu} {w : P} : N1.PropWitness w := N1.PropLift.mk rfl

-- A single indexed witness opens either kind of staged result.
def Staged (s : Nat) (P : Sort u) := (_ : (N1.PropWitness s : Type)) → P
def Staged.mk {s : Nat} {P : Sort u} (p : P) : Staged s P := fun _ => p
def Staged.proof {s : Nat} {P : Sort u} (p : Staged s P) : P := p N1.PropWitness.witness
def Staged.prop {s : Nat} {P : Prop} (_ : Staged s P) : Prop := P

def N1.atStage (s : Nat) {P : Type u} (p : P) : Staged s P := Staged.mk p

/-! ### Projections and structural induction -/
def N1.fst {A : Type u} {B : A → Type v} (p : Sigma A B) := p.1
def N1.snd {A : Type u} {B : A → Type v} (p : Sigma A B) := p.2
def N1.empty_elim (C : Type u) (e : Empty) : C := False.elim e.2
def N1.nat_ind (motive : Nat -> Type mu) (s : Nat) (zc : motive Nat.zero) (sc : (k : Nat) -> motive k -> motive (Nat.succ k)) : motive s :=
  Nat.rec (motive := motive) zc sc s
def N1.ULift.down {A : Type u} (x : N1.ULift A) : A := x.2
def N1.ULift.cases {A : Type u} {P : (_ : (N1.ULift A : Type (max u v))) → Sort w}
    (f : (a : A) → P (.up a)) (x : N1.ULift A) : P x :=
  Cycle.single (P := fun t => P ⟨t, x.2⟩) (f x.2) x.1

-- The state of 2 selects the summand. Each summand has a single copy of its value.
def N1.Sum.cases {A : Type u} {B : Type v} {P : N1.Sum A B → Sort w}
    (left : (a : A) → P (.inl a)) (right : (b : B) → P (.inr b)) (x : N1.Sum A B) : P x :=
  θ.casesOn x.1 (P := fun s => (value : s.choose (N1.ULift A : Type (max u v)) (N1.ULift B : Type (max v u))) → P ⟨s, value⟩)
    (N1.ULift.cases left) (N1.ULift.cases right) x.2

def N1.Sum.fold {A : Type u} {B : Type v} {C : Sort w} (x : N1.Sum A B) (left : A → C) (right : B → C) : C :=
  N1.Sum.cases (P := fun _ => C) left right x
def N1.eq_ind (A : Type mu) (x : A) (motive : (y : A) -> N1.Eq A x y -> Type mv)
    (base : motive x (@N1.Eq.refl A x)) (y : A) (pf : N1.Eq A x y) : motive y pf :=
  Cycle.single (P := fun t => motive y ⟨t, pf.2⟩)
    (pf.2.rec (motive := fun y h => motive y (N1.PropLift.mk h)) base) pf.1
def N1.reverse {A : Type u} {x y : A} (h : N1.Eq A x y) : N1.Eq A y x := ⟨h.1, h.2.symm⟩
def N1.mapEq {A : Type u} {B : Type v} (f : A → B) {x y : A} (h : N1.Eq A x y) : N1.Eq B (f x) (f y) :=
  N1.PropLift.mk (congrArg f h.2)

def N1.chain {A : Type u} {x y z : A} (h : Eq A x y) (k : Eq A y z) : Eq A x z := ⟨h.1, h.2.trans k.2⟩

/-! ## Sparse polynomials over the integers -/
def PowerProduct := List (Prod PNat PNat)
def firstSign (p q : Option θ) := p.or q
def firstSign_neutral : {x y : Option θ} → Eq (firstSign x y) none →
    And (Eq x none) (Eq y none)
  | none, _, h => ⟨Eq.refl _, h⟩
  | some _, _, h => False.elim (bool_false_ne_true (congrArg isNeutral h))

def monoLexCmp : PowerProduct → PowerProduct → Option θ :=
  List.fold (List.cases none (fun _ _ => some θ.π)) fun ⟨v, e⟩ _ next =>
    List.cases (some θ.τ) fun ⟨w, d⟩ rest =>
      firstSign (PNat.cmp w v) (firstSign (PNat.cmp e d) (next rest))

def monoLexCmp_eq : (a b : PowerProduct) → Eq (monoLexCmp a b) none → Eq a b :=
  List.rec
    (List.cases (fun _ => rfl) fun _ _ h => False.elim (phase_ne_neutral h))
    (fun ⟨v, e⟩ _ ih => List.cases (fun h => False.elim (phase_ne_neutral h)) fun ⟨w, d⟩ rest h =>
      let first := firstSign_neutral h
      let second := firstSign_neutral first.right
      congrArg2 List.cons (congrArg2 Prod.mk (Eq.symm (nat_cmp_eq w v first.left))
        (nat_cmp_eq e d second.left)) (ih rest second.right))

def IntPoly := List (Prod PowerProduct ZInt)
def sparseEval {A B : Type} (op : B → B → B) (z : B) (f : A → B) : List A → B :=
  List.fold z fun x _ r => op (f x) r

def evalPower (v : PNat → QRat) (a : Prod PNat PNat) := QRat.pow (v a.1) a.2
def evalMono (v : PNat → QRat) := sparseEval QRat.mul QRat.one (evalPower v)
def evalTerm (v : PNat → QRat) (a : Prod PowerProduct ZInt) := QRat.mul (QRat.ofZInt a.2) (evalMono v a.1)
def evalIntPoly (v : PNat → QRat) := sparseEval QRat.add QRat.zero (evalTerm v)

-- Both merges take the smaller key first. Terms use the reverse lexicographic order.
def sparseMerge {A : Type} (cmp : A → A → Option θ) (join : A → A → List A → List A) :
    List A → List A → List A :=
  List.fold id fun x xs left => List.fold (.cons x xs) fun y ys right =>
    bySign (cmp x y) (.cons x (left (.cons y ys))) (join x y (left ys)) (.cons y right)

def bySign_sound {A : Type} (P : A → Prop) {neg zero pos : A} :
    (p : Option θ) → P neg → (Eq p .none → P zero) → P pos → P (bySign p neg zero pos) :=
  θ.phases (fun _ h _ => h rfl) (fun _ _ h => h) (fun h _ _ => h)

def sparseMerge_sound {A : Type} (op : QRat → QRat → QRat)
    (lift : ∀ {a b c d}, QRat.Eqv a c → QRat.Eqv b d → QRat.Eqv (op a b) (op c d))
    (assoc : ∀ a b c, QRat.Eqv (op (op a b) c) (op a (op b c)))
    (comm : ∀ a b, QRat.Eqv (op a b) (op b a))
    (z : QRat) (unit : ∀ a, QRat.Eqv (op z a) a)
    (f : A → QRat) (cmp : A → A → Option θ) (join : A → A → List A → List A)
    (both : ∀ x y r, Eq (cmp x y) none →
      QRat.Eqv (sparseEval op z f (join x y r)) (op (op (f x) (f y)) (sparseEval op z f r))) :
    ∀ a b, QRat.Eqv (sparseEval op z f (sparseMerge cmp join a b))
      (op (sparseEval op z f a) (sparseEval op z f b)) :=
  have swap (a b c : QRat) : QRat.Eqv (op a (op b c)) (op b (op a c)) :=
    QRat.eqv_trans (QRat.eqv_symm (assoc _ _ _)) (QRat.eqv_trans (lift (comm a b) rfl) (assoc _ _ _))
  have pair (a b c d : QRat) : QRat.Eqv (op (op a b) (op c d)) (op (op a c) (op b d)) :=
    QRat.eqv_trans (assoc _ _ _) (QRat.eqv_trans (lift rfl (swap b c d)) (QRat.eqv_symm (assoc _ _ _)))
  List.rec (fun _ => QRat.eqv_symm (unit _)) fun x xs left =>
    let ev := sparseEval op z f
    let a := ev (.cons x xs)
    List.rec (QRat.eqv_symm (QRat.eqv_trans (comm a z) (unit _))) fun y ys right =>
      let b := List.cons y ys
      bySign_sound (fun r => QRat.Eqv (ev r) (op a (ev b))) (cmp x y)
        (QRat.eqv_trans (lift rfl (left b)) (QRat.eqv_symm (assoc _ _ _)))
        (fun h => QRat.eqv_trans (both x y _ h)
          (QRat.eqv_trans (lift rfl (left ys)) (pair _ _ _ _)))
        (QRat.eqv_trans (lift rfl right) (swap _ _ _))

def monoMul : PowerProduct → PowerProduct → PowerProduct :=
  sparseMerge (fun x y => PNat.cmp x.1 y.1) fun x y => List.cons (x.1, PNat.add x.2 y.2)

def monoMul_sound (v : PNat → QRat) : ∀ a b, QRat.Eqv (evalMono v (monoMul a b)) (QRat.mul (evalMono v a) (evalMono v b)) :=
  sparseMerge_sound QRat.mul QRat.mul_congr QRat.mul_assoc QRat.mul_comm QRat.one QRat.one_mul (evalPower v)
    (fun x y => PNat.cmp x.1 y.1) (fun x y => List.cons (x.1, PNat.add x.2 y.2))
    fun ⟨x, i⟩ ⟨y, j⟩ _ h => match nat_cmp_eq x y h with
      | .refl _ => QRat.mul_congr (QRat.pow_add (v x) i j) rfl

def ipCons (m : PowerProduct) : ZInt → IntPoly → IntPoly :=
  ZInt.byMagnitude id fun s p => List.cons (m, ZInt.signed s p)
def ipCons_sound (v : PNat → QRat) (m : PowerProduct) (r : IntPoly) :
    ∀ c, QRat.Eqv (evalIntPoly v (ipCons m c r)) (QRat.add (evalTerm v (m, c)) (evalIntPoly v r)) :=
  ZInt.byMagnitude (QRat.eqv_symm (QRat.eqv_trans (QRat.add_congr (QRat.zero_mul _) rfl) (QRat.zero_add _))) (fun _ _ => rfl)

def ipAdd : IntPoly → IntPoly → IntPoly :=
  sparseMerge (fun x y => monoLexCmp y.1 x.1) fun x y => ipCons x.1 (ZInt.add x.2 y.2)

def ipAdd_sound (v : PNat → QRat) : ∀ a b, QRat.Eqv (evalIntPoly v (ipAdd a b)) (QRat.add (evalIntPoly v a) (evalIntPoly v b)) :=
  sparseMerge_sound QRat.add QRat.add_congr QRat.add_assoc QRat.add_comm QRat.zero QRat.zero_add (evalTerm v)
    (fun x y => monoLexCmp y.1 x.1) (fun x y => ipCons x.1 (ZInt.add x.2 y.2))
    fun ⟨x, i⟩ ⟨y, j⟩ r h => match (monoLexCmp_eq y x h).symm with
      | .refl _ => QRat.eqv_trans (ipCons_sound v x r (ZInt.add i j))
        (QRat.add_congr (QRat.eqv_trans (QRat.mul_congr (QRat.ofZInt_add i j) rfl) (QRat.add_mul _ _ _)) rfl)

def ipNeg : IntPoly → IntPoly := List.fold List.nil fun ⟨m, c⟩ _ rest => List.cons (m, ZInt.negOp c) rest

def ipNeg_sound (v : PNat → QRat) : ∀ p, QRat.Eqv (evalIntPoly v (ipNeg p)) (QRat.neg (evalIntPoly v p)) :=
  List.rec rfl fun ⟨m, c⟩ _ ih =>
    have ht : QRat.Eqv (evalTerm v (m, ZInt.negOp c)) (QRat.neg (evalTerm v (m, c))) :=
      congrArg (fun t => ZInt.mul t (QRat.denZ (evalMono v m))) (ZInt.neg_mul c (evalMono v m).num)
    QRat.eqv_trans (QRat.add_congr ht ih) (QRat.eqv_symm (QRat.neg_add_distrib _ _))

def ipMulTerm (m : PowerProduct) : ZInt → IntPoly → IntPoly :=
  ZInt.byMagnitude (fun _ => .nil) fun s p =>
    List.fold List.nil fun ⟨n, d⟩ _ rest => List.cons (monoMul m n, ZInt.mul (ZInt.signed s p) d) rest

def ipMulTerm_sound (v : PNat → QRat) (m : PowerProduct) :
    ∀ c b, QRat.Eqv (evalIntPoly v (ipMulTerm m c b)) (QRat.mul (evalTerm v (m, c)) (evalIntPoly v b)) :=
  ZInt.byMagnitude (fun _ => rfl) fun s p =>
    List.rec (QRat.eqv_symm (QRat.mul_zero _)) fun ⟨n, d⟩ _ ih =>
      let c := ZInt.signed s p
      have term : QRat.Eqv (evalTerm v (monoMul m n, ZInt.mul c d))
          (QRat.mul (evalTerm v (m, c)) (evalTerm v (n, d))) :=
        QRat.eqv_trans (QRat.mul_congr (QRat.ofZInt_mul c d) (monoMul_sound v m n))
          (congrArg (fun t => ZInt.mul t (ZInt.mul (QRat.denZ (evalMono v m)) (QRat.denZ (evalMono v n))))
            (ZInt.mul_mul_mul_comm c d (evalMono v m).num (evalMono v n).num))
      QRat.eqv_trans (QRat.add_congr term ih) (QRat.eqv_symm (QRat.mul_add _ _ _))

def ipScale := ipMulTerm List.nil
def ipScale_sound (v : PNat → QRat) : ∀ k p,
    QRat.Eqv (evalIntPoly v (ipScale k p)) (QRat.mul (QRat.ofZInt k) (evalIntPoly v p)) :=
  fun k p => QRat.eqv_trans (ipMulTerm_sound v .nil k p) (QRat.mul_congr (QRat.mul_one _) rfl)

-- Distribute one monomial at a time and merge like terms immediately.
def ipMul : IntPoly → IntPoly → IntPoly :=
  List.fold (fun _ => List.nil) fun ⟨m, c⟩ _ rest b => ipAdd (ipMulTerm m c b) (rest b)

def ipMul_sound (v : PNat → QRat) : ∀ a b,
    QRat.Eqv (evalIntPoly v (ipMul a b)) (QRat.mul (evalIntPoly v a) (evalIntPoly v b)) :=
  List.rec (fun _ => rfl) fun ⟨m, c⟩ _ ih b =>
    QRat.eqv_trans (ipAdd_sound v _ _) (QRat.eqv_trans
      (QRat.add_congr (ipMulTerm_sound v m c b) (ih b)) (QRat.eqv_symm (QRat.add_mul _ _ _)))

/-! ## Rational polynomials with a shared denominator -/
def QPoly := Fraction IntPoly
def QPoly.mk (d : Pos) (ts : IntPoly) : QPoly := ⟨ts, d⟩
def QPoly.eval (v : PNat → QRat) (p : QPoly) : QRat := QRat.divPos (evalIntPoly v p.num) p.den
def QPoly.zero : QPoly := mk Pos.xH List.nil
def QPoly.constRat : ZInt → Pos → QPoly :=
  ZInt.byMagnitude (fun _ => zero) fun s p d => mk d (.cons (.nil, ZInt.signed s p) .nil)
def QPoly.constRat_sound (v : PNat → QRat) : ∀ n d, QRat.Eqv (eval v (constRat n d)) (QRat.rat n d) :=
  ZInt.byMagnitude (fun _ => rfl) fun s p d =>
    QRat.divPos_congr d (QRat.eqv_trans (QRat.add_zero _) (QRat.mul_one (QRat.ofZInt (ZInt.signed s p))))
def QPoly.var (x : PNat) : QPoly := mk Pos.xH (.cons (.cons (x, PNat.succ .zero) .nil, ZInt.one) .nil)
def QPoly.var_sound (v : PNat → QRat) (x : PNat) : QRat.Eqv (eval v (var x)) (v x) :=
  QRat.eqv_trans (QRat.divPos_congr Pos.xH
    (QRat.eqv_trans (QRat.add_zero _) (QRat.eqv_trans (QRat.one_mul _) (QRat.eqv_trans (QRat.mul_one _) (QRat.mul_one (v x))))))
    (congrArg (ZInt.mul (v x).num) (ZInt.mul_one (QRat.denZ (v x))).symm)

-- Skip the operation when the input has no terms, regardless of denominator.
def QPoly.unlessEmpty {A : Type} (p : QPoly) (fallback : A) (f : QPoly → A) : A :=
  List.cases (motive := fun _ => A) fallback (fun _ _ => f p) p.num

def QPoly.unlessEmpty_sound {A : Type} (v : PNat → QRat) (p : QPoly) (fallback : A)
    (f : QPoly → A) (P : A → Prop) (empty : QRat.Eqv (eval v p) QRat.zero → P fallback)
    (more : P (f p)) : P (unlessEmpty p fallback f) :=
  have step : ∀ ts, (QRat.Eqv (eval v (mk p.den ts)) QRat.zero → P fallback) →
      P (f (mk p.den ts)) → P (unlessEmpty (mk p.den ts) fallback f) :=
    List.cases (fun h _ => h rfl) (fun _ _ _ h => h)
  step p.num empty more
def QPoly.mkClean (d : Pos) (ts : IntPoly) := unlessEmpty (mk d ts) zero id
def QPoly.mkClean_sound (v : PNat → QRat) (d : Pos) (ts : IntPoly) : QRat.Eqv (eval v (mkClean d ts)) (eval v (mk d ts)) :=
  unlessEmpty_sound v (mk d ts) zero id (fun r => QRat.Eqv (eval v r) (eval v (mk d ts))) (fun h => QRat.eqv_symm h) rfl
def QPoly.neg (p : QPoly) : QPoly := mkClean p.den (ipNeg p.num)
def QPoly.neg_sound (v : PNat → QRat) (p : QPoly) : QRat.Eqv (eval v (neg p)) (QRat.neg (eval v p)) :=
  QRat.eqv_trans (mkClean_sound v p.den _) (QRat.divPos_congr p.den (ipNeg_sound v p.num))

-- Time 2 exchanges denominators only when a common denominator is needed.
def QPoly.sum (p q : QPoly) (same : Bool) :=
  cond same (mkClean p.den (ipAdd p.num q.num))
    (mkClean (Pos.mul p.den q.den) (Fraction.cross (fun ts d => ipScale d ts) ipAdd p q))
def QPoly.add (p q : QPoly) := unlessEmpty p q fun a => unlessEmpty q a fun b => sum a b (Pos.beq a.den b.den)

def QPoly.add_sound (v : PNat → QRat) (p q : QPoly) : QRat.Eqv (eval v (add p q)) (QRat.add (eval v p) (eval v q)) :=
  have merge (d : Pos) (x y : IntPoly) : QRat.Eqv (eval v (mkClean d (ipAdd x y)))
      (QRat.divPos (QRat.add (evalIntPoly v x) (evalIntPoly v y)) d) :=
    QRat.eqv_trans (mkClean_sound v d _) (QRat.divPos_congr d (ipAdd_sound v x y))
  have step : ∀ b, Eq (Pos.beq p.den q.den) b →
      QRat.Eqv (eval v (sum p q b)) (QRat.add (eval v p) (eval v q)) :=
    Bool.rec (fun _ =>
      let d := Pos.mul p.den q.den
      QRat.eqv_trans (merge d _ _) (QRat.eqv_trans (QRat.divPos_congr d (QRat.add_congr
        (ipScale_sound v (ZInt.pos q.den) p.num) (ipScale_sound v (ZInt.pos p.den) q.num)))
        (QRat.divPos_add_gen _ _ p.den q.den)))
      (fun h => QRat.eqv_trans (merge p.den p.num q.num)
        (Eq.subst (motive := fun k => QRat.Eqv _ (QRat.add (eval v p) (eval v (mk k q.num))))
          (Pos.beq_eq p.den q.den h) (QRat.divPos_add_same _ _ p.den)))
  let P := fun r => QRat.Eqv (eval v r) (QRat.add (eval v p) (eval v q))
  unlessEmpty_sound v p q _ P (fun h => QRat.eqv_symm (QRat.eqv_trans (QRat.add_congr h rfl) (QRat.zero_add _)))
    (unlessEmpty_sound v q p _ P (fun h => QRat.eqv_symm (QRat.eqv_trans (QRat.add_congr rfl h) (QRat.add_zero _)))
      (step _ rfl))
def QPoly.sub (p q : QPoly) : QPoly := add p (neg q)
def QPoly.sub_sound (v : PNat → QRat) (p q : QPoly) : QRat.Eqv (eval v (sub p q)) (QRat.sub (eval v p) (eval v q)) :=
  QRat.eqv_trans (add_sound v p (neg q)) (QRat.add_congr rfl (neg_sound v q))
def QPoly.mul (p q : QPoly) :=
  unlessEmpty p zero fun a => unlessEmpty q zero fun b => mk (Pos.mul a.den b.den) (ipMul a.num b.num)

def QPoly.mul_sound (v : PNat → QRat) (p q : QPoly) : QRat.Eqv (eval v (mul p q)) (QRat.mul (eval v p) (eval v q)) :=
  let P := fun r => QRat.Eqv (eval v r) (QRat.mul (eval v p) (eval v q))
  unlessEmpty_sound v p zero _ P (fun h => QRat.eqv_symm (QRat.eqv_trans (QRat.mul_congr h rfl) (QRat.zero_mul _)))
    (unlessEmpty_sound v q zero _ P (fun h => QRat.eqv_symm (QRat.eqv_trans (QRat.mul_congr rfl h) (QRat.mul_zero _)))
      (QRat.eqv_trans (QRat.divPos_congr (Pos.mul p.den q.den) (ipMul_sound v p.num q.num))
        (QRat.divPos_mul _ _ p.den q.den)))
def QPoly.divPos (p : QPoly) (d : Pos) : QPoly := mkClean (Pos.mul p.den d) p.num
def QPoly.divPos_sound (v : PNat → QRat) (p : QPoly) (d : Pos) : QRat.Eqv (eval v (divPos p d)) (QRat.divPos (eval v p) d) :=
  QRat.eqv_trans (mkClean_sound v (Pos.mul p.den d) p.num)
    (QRat.divPos_divPos (evalIntPoly v p.num) p.den d)
def QPoly.pow (p : QPoly) : PNat → QPoly := PNat.fold (constRat ZInt.one Pos.xH) (mul p)
def QPoly.pow_sound (v : PNat → QRat) (p : QPoly) : ∀ k, QRat.Eqv (eval v (pow p k)) (QRat.pow (eval v p) k) :=
  PNat.rec (constRat_sound v ZInt.one Pos.xH)
    (fun k ih => QRat.eqv_trans (mul_sound v p (pow p k)) (QRat.mul_congr rfl ih))

-- A mismatch or an unmatched suffix survives the merge, even for zero
-- coefficients. Each cancellation consumes exactly one head on either side,
-- so duplicates and term order still matter without a sortedness assumption.
def QPoly.eqCheck (p q : QPoly) := unlessEmpty (sub p q) true (fun _ => false)

def QPoly.eqCheck_sound (v : PNat → QRat) (p q : QPoly) (h : Eq (eqCheck p q) true) : QRat.Eqv (eval v p) (eval v q) :=
  unlessEmpty_sound v (sub p q) true (fun _ => false) (fun b => Eq b true → QRat.Eqv (eval v p) (eval v q))
    (fun e _ => QRat.eqv_of_sub_eqv_zero (QRat.eqv_trans (QRat.eqv_symm (sub_sound v p q)) e))
    (fun he => False.elim (bool_false_ne_true he)) h

/-! ## Quaternion arithmetic -/
-- The four labels of 123i hold the scalar and three imaginary coordinates together.
def Quaternion.Axis : Type := Position Primes.Memory.i.labels
def Quaternion.Axis.w : Quaternion.Axis := none
def Quaternion.Axis.x : Quaternion.Axis := some none
def Quaternion.Axis.y : Quaternion.Axis := some (some θ.τ)
def Quaternion.Axis.z : Quaternion.Axis := some (some θ.π)

def Quaternion.each {P : Axis → Sort u} (w : P .w) (x : P .x) (y : P .y) (z : P .z) :
    (k : Axis) → P k :=
  Option.rec w (θ.phases x y z)
def Quaternion (A : Type) := Quaternion.Axis → A
def Quaternion.mk {A : Type} (w x y z : A) : Quaternion A := each (P := fun _ => A) w x y z
def Quaternion.w {A : Type} (q : Quaternion A) := q .w
def Quaternion.x {A : Type} (q : Quaternion A) := q .x
def Quaternion.y {A : Type} (q : Quaternion A) := q .y
def Quaternion.z {A : Type} (q : Quaternion A) := q .z

def Quaternion.map {A B : Type} (f : A → B) (q : Quaternion A) := mk (f q.w) (f q.x) (f q.y) (f q.z)

-- κ and the three half turns only exchange axes with their negatives.
-- Negating the moved coordinates realizes the action. Zeroing them projects
-- onto the fixed plane.
def Quaternion.onMoved {A : Type} (op : Char → Char) (f : A → A) (q : Quaternion A) : Quaternion A :=
  let act (c : Char) (x : A) := cond ((op c).beq c) x (f x)
  .mk (act 1 q.w) (act 2 q.x) (act 3 q.y) (act 'i' q.z)

-- The Hamilton product has the same four rows over either coefficient type.
def Quaternion.hamilton {A : Type} (add sub mul : A → A → A) (a b : Quaternion A) : Quaternion A :=
  .mk
    (sub (sub (sub (mul a.w b.w) (mul a.x b.x)) (mul a.y b.y)) (mul a.z b.z))
    (sub (add (add (mul a.w b.x) (mul a.x b.w)) (mul a.y b.z)) (mul a.z b.y))
    (add (add (sub (mul a.w b.y) (mul a.x b.z)) (mul a.y b.w)) (mul a.z b.x))
    (add (sub (add (mul a.w b.z) (mul a.x b.y)) (mul a.y b.x)) (mul a.z b.w))

def Quaternion.inner {A B : Type} (add : B → B → B) (mul : A → A → B) (a b : Quaternion A) : B :=
  add (add (mul a.w b.w) (mul a.x b.x)) (add (mul a.y b.y) (mul a.z b.z))

-- On the imaginary axes, ρ and its inverse select the oriented plane normal to k.
def Quaternion.plane (k : Option θ) : Prod Axis Axis :=
  let label := θ.phases (P := fun _ => Char) 2 3 'i' k
  let axis (c : Char) : Axis := cond (c.beq 2) .x (cond (c.beq 3) .y .z)
  (axis (ρ label), axis (ρ.inverse label))

-- Rotating a vector moves each coefficient to the next axis of ρ.
def Quaternion.rotate {A : Type} (q : Quaternion A) : Quaternion A := Option.rec q.w fun k => q (plane k).2

def Quaternion.I : Quaternion ZInt := .mk .zero .one .zero .zero
def Quaternion.J := I.rotate
def Quaternion.K := J.rotate

def Quaternion.cross {A : Type} (zero : A) (sub mul : A → A → A) (a b : Quaternion A) : Quaternion A :=
  Option.rec zero fun k =>
    let p := plane k
    sub (mul (a p.1) (b p.2)) (mul (a p.2) (b p.1))

def HQ := Quaternion QRat

-- Rational equivalence and polynomial evaluation both hold at every position.
def Quaternion.Rel {A : Type} (R : A → QRat → Prop) (a : Quaternion A) (b : HQ) := ∀ k, R (a k) (b k)
def HQ.sc (r : QRat) : HQ := .mk r QRat.zero QRat.zero QRat.zero
def HQ.ofZInt (n : ZInt) : HQ := sc (QRat.ofZInt n)
def HQ.rat (n : ZInt) (d : Pos) : HQ := sc (QRat.rat n d)
def HQ.zero : HQ := ofZInt ZInt.zero
def HQ.one : HQ := ofZInt ZInt.one
def HQ.basisI : HQ := Quaternion.I.map QRat.ofZInt
def HQ.basisJ : HQ := Quaternion.J.map QRat.ofZInt
def HQ.basisK : HQ := Quaternion.K.map QRat.ofZInt
def HQ.quat (a b c d : HQ) : HQ := .mk a.w b.w c.w d.w
def HQ.conj : HQ → HQ := Quaternion.onMoved κ.step QRat.neg
def HQ.complex : HQ → HQ := Quaternion.onMoved Adᵢ.step (fun _ => .zero)
def HQ.re (q : HQ) : HQ := sc q.w
def HQ.im (q : HQ) : HQ := .mk QRat.zero q.x q.y q.z
def HQ.qx (q : HQ) : HQ := sc q.x
def HQ.qy (q : HQ) : HQ := sc q.y
def HQ.qz (q : HQ) : HQ := sc q.z
def HQ.add (a b : HQ) : HQ := fun k => QRat.add (a k) (b k)
def HQ.neg (a : HQ) : HQ := Function.comp QRat.neg a
def HQ.sub (a b : HQ) : HQ := add a (neg b)
def HQ.mul : HQ → HQ → HQ := Quaternion.hamilton QRat.add QRat.sub QRat.mul
def HQ.divPos (a : HQ) (d : Pos) : HQ := fun k => QRat.divPos (a k) d
def HQ.scaleRat (n : ZInt) (d : Pos) (a : HQ) : HQ := Function.comp (QRat.scaleRat n d) a
def HQ.pow (a : HQ) : PNat → HQ := PNat.fold one (mul a)
def HQ.normSqScalar (q : HQ) : QRat := Quaternion.inner QRat.add QRat.mul q q
def HQ.norm_sq (q : HQ) : HQ := sc (normSqScalar q)
def HQ.dot (a b : HQ) : HQ := sc (Quaternion.inner QRat.add QRat.mul a b)
def HQ.cross : HQ → HQ → HQ := Quaternion.cross QRat.zero QRat.sub QRat.mul
def HQ.comm (a b : HQ) : HQ := sub (mul a b) (mul b a)
-- Squared commutator norm, shared by the plaquette and the 8D and 16D witnesses.
def HQ.Δ (a b : HQ) : HQ := norm_sq (comm a b)
def HQ.plaquette (a b : HQ) : HQ := mul (mul a b) (mul (conj a) (conj b))
def HQ.pos3 : Pos := Pos.xI Pos.xH
def HQ.pos4 : Pos := Pos.xO (Pos.xO Pos.xH)
def HQ.pos12 : Pos := Pos.xO (Pos.xO (Pos.xI Pos.xH))

-- Rotate in the reverse direction twice, putting y then z in the x position.
def compassCycle {A : Type} (add : Quaternion A → Quaternion A → Quaternion A)
    (term : Quaternion A → Quaternion A) (s q : Quaternion A) :=
  add (add (add s (term q)) (term q.rotate.rotate)) (term q.rotate)

def compassSum {A : Type} (add : Quaternion A → Quaternion A → Quaternion A)
    (zero : Quaternion A) (neg : A → A) (term : Quaternion A → Quaternion A) (q : Quaternion A) :=
  let cycle := compassCycle add term
  let turn op := Quaternion.onMoved op neg q
  cycle (cycle (cycle (cycle zero q) (turn Adᵢ.step)) (turn Adⱼ.step)) (turn Adₖ.step)

def HQ.compass (q v : HQ) : HQ :=
  divPos (compassSum add zero QRat.neg (fun g => mul (mul g v) (conj g)) q) pos12
def HQ.compass_eig (q : HQ) : HQ :=
  sc (QRat.divPos (QRat.sub (QRat.mul (.ofZInt (.pos pos4)) (.mul q.w q.w)) (normSqScalar q)) pos3)
def HQ.Eqv (a b : HQ) : Prop := Quaternion.Rel QRat.Eqv a b
def HQ.Le (a b : HQ) : Prop := QRat.Le a.w b.w
def HQ.Ge (a b : HQ) : Prop := Le b a
def HQ.eqv_refl (a : HQ) : Eqv a a := fun _ => rfl
def HQ.eqv_symm {a b : HQ} (h : Eqv a b) : Eqv b a := fun k => Eq.symm (h k)
def HQ.eqv_trans {a b c : HQ} (h : Eqv a b) (g : Eqv b c) : Eqv a c := fun k => QRat.eqv_trans (h k) (g k)
def HQ.neg_congr {a b : HQ} (h : Eqv a b) := fun k => QRat.neg_congr (h k)
def HQ.sub_congr {a b x y : HQ} (h : Eqv a x) (g : Eqv b y) := fun k => QRat.sub_congr (h k) (g k)

def Quaternion.hamilton_rel {A : Type} (R : A → QRat → Prop) (add sub mul : A → A → A)
    (plus : ∀ {a b x y}, R a x → R b y → R (add a b) (QRat.add x y))
    (minus : ∀ {a b x y}, R a x → R b y → R (sub a b) (QRat.sub x y))
    (times : ∀ {a b x y}, R a x → R b y → R (mul a b) (QRat.mul x y))
    {a b : Quaternion A} {x y : HQ} (ha : Rel R a x) (hb : Rel R b y) :
    Rel R (hamilton add sub mul a b) (HQ.mul x y) :=
  let t (i j : Axis) := times (ha i) (hb j)
  each
    (minus (minus (minus (t .w .w) (t .x .x)) (t .y .y)) (t .z .z))
    (minus (plus (plus (t .w .x) (t .x .w)) (t .y .z)) (t .z .y))
    (plus (plus (minus (t .w .y) (t .x .z)) (t .y .w)) (t .z .x))
    (plus (minus (plus (t .w .z) (t .x .y)) (t .y .x)) (t .z .w))

def HQ.mul_congr {a1 a2 b1 b2 : HQ} (ha : Eqv a1 a2) (hb : Eqv b1 b2) : Eqv (mul a1 b1) (mul a2 b2) :=
  Quaternion.hamilton_rel QRat.Eqv QRat.add QRat.sub QRat.mul QRat.add_congr QRat.sub_congr QRat.mul_congr ha hb
def HQ.pow_congr {a b : HQ} (h : Eqv a b) : forall k : PNat, Eqv (pow a k) (pow b k) :=
  PNat.rec (eqv_refl .one) fun _ => mul_congr h

/-! ## Polynomial quaternions -/
def QPoly4 := Quaternion QPoly
def QPoly4.eval (v : PNat → QRat) (p : QPoly4) : HQ := Function.comp (QPoly.eval v) p
def QPoly4.sc (p : QPoly) : QPoly4 := .mk p QPoly.zero QPoly.zero QPoly.zero
def QPoly4.zero : QPoly4 := sc QPoly.zero
def QPoly4.conj : QPoly4 → QPoly4 := Quaternion.onMoved κ.step QPoly.neg
def QPoly4.im (q : QPoly4) : QPoly4 := .mk QPoly.zero q.x q.y q.z
def QPoly4.add (a b : QPoly4) : QPoly4 := fun k => QPoly.add (a k) (b k)
def QPoly4.neg (a : QPoly4) : QPoly4 := Function.comp QPoly.neg a
def QPoly4.sub (a b : QPoly4) : QPoly4 := add a (neg b)
def QPoly4.mul : QPoly4 → QPoly4 → QPoly4 := Quaternion.hamilton QPoly.add QPoly.sub QPoly.mul
def QPoly4.divPos (a : QPoly4) (d : Pos) := fun k => QPoly.divPos (a k) d
def QPoly4.scaleRat (n : ZInt) (d : Pos) : QPoly4 → QPoly4 := Function.comp (QPoly.mul (.constRat n d))
def QPoly4.pow (a : QPoly4) := PNat.fold (sc (QPoly.constRat .one .xH)) (mul a)
def QPoly4.dot (a b : QPoly4) : QPoly4 := sc (Quaternion.inner QPoly.add QPoly.mul a b)
def QPoly4.cross : QPoly4 → QPoly4 → QPoly4 := Quaternion.cross QPoly.zero QPoly.sub QPoly.mul

def QPoly4.compass (q v : QPoly4) : QPoly4 :=
  divPos (compassSum add zero QPoly.neg (fun g => mul (mul g v) (conj g)) q) HQ.pos12
def QPoly4.compass_eig (q : QPoly4) : QPoly4 :=
  sc (QPoly.divPos (QPoly.sub (QPoly.mul (.constRat (.pos HQ.pos4) .xH) (.mul q.w q.w)) (dot q q).w) HQ.pos3)
def QPoly.Evaluates (v : PNat → QRat) (p : QPoly) (x : QRat) := QRat.Eqv (eval v p) x
def QPoly4.Rel (v : PNat → QRat) (p : QPoly4) (x : HQ) := HQ.Eqv (eval v p) x
def QPoly4.sc_sound {v a x} (h : QPoly.Evaluates v a x) : Rel v (sc a) (HQ.sc x) := Quaternion.each h rfl rfl rfl

-- Equality combines the four coordinate tests as a Boolean inner product.
def QPoly4.eqCheck := Quaternion.inner boolAnd QPoly.eqCheck

def QPoly4.eqCheck_sound (v : PNat → QRat) (a b : QPoly4) (h : Eq (eqCheck a b) true) :
    HQ.Eqv (eval v a) (eval v b) :=
  fun k => QPoly.eqCheck_sound v (a k) (b k)
    (Quaternion.each (P := fun i => Eq (QPoly.eqCheck (a i) (b i)) true)
      (bool_and_left (bool_and_left h)) (bool_and_right (bool_and_left h))
      (bool_and_left (bool_and_right h)) (bool_and_right (bool_and_right h)) k)

def QPoly.Binary (f : QPoly → QPoly → QPoly) (r : QRat → QRat → QRat) :=
  ∀ v {a b x y}, Evaluates v a x → Evaluates v b y → Evaluates v (f a b) (r x y)
def QPoly.add_rel : Binary add QRat.add := fun v a b _ _ h g => QRat.eqv_trans (add_sound v a b) (QRat.add_congr h g)
def QPoly.neg_rel (v : PNat → QRat) {a x} (h : Evaluates v a x) : Evaluates v (neg a) (QRat.neg x) :=
  QRat.eqv_trans (neg_sound v a) (QRat.neg_congr h)
def QPoly.sub_rel : Binary sub QRat.sub := fun v _ _ _ _ h g => add_rel v h (neg_rel v g)
def QPoly.mul_rel : Binary mul QRat.mul := fun v a b _ _ h g => QRat.eqv_trans (mul_sound v a b) (QRat.mul_congr h g)
def QPoly4.Unary (f : QPoly4 → QPoly4) (r : HQ → HQ) := ∀ v {a x}, Rel v a x → Rel v (f a) (r x)

def QPoly4.Binary (f : QPoly4 → QPoly4 → QPoly4) (r : HQ → HQ → HQ) :=
  ∀ v {a b x y}, Rel v a x → Rel v b y → Rel v (f a b) (r x y)
def QPoly4.add_rel : Binary add HQ.add := fun v _ _ _ _ h g k => QPoly.add_rel v (h k) (g k)
def QPoly4.sub_rel : Binary sub HQ.sub := fun v _ _ _ _ h g k => QPoly.sub_rel v (h k) (g k)
def QPoly4.neg_rel : Unary neg HQ.neg := fun v _ _ h k => QPoly.neg_rel v (h k)
def QPoly4.mul_rel : Binary mul HQ.mul := fun v =>
  Quaternion.hamilton_rel (QPoly.Evaluates v) QPoly.add QPoly.sub QPoly.mul
    (QPoly.add_rel v) (QPoly.sub_rel v) (QPoly.mul_rel v)

def QPoly4.turn_rel (op : Char → Char) :
    Unary (Quaternion.onMoved op QPoly.neg) (Quaternion.onMoved op QRat.neg) := fun v a x h =>
  let act (c : Char) (k : Quaternion.Axis) := Bool.rec
    (motive := fun b => QPoly.Evaluates v (cond b (a k) (QPoly.neg (a k))) (cond b (x k) (QRat.neg (x k))))
    (neg_rel v h k) (h k) ((op c).beq c)
  Quaternion.each (act 1 .w) (act 2 .x) (act 3 .y) (act 'i' .z)
def QPoly4.conj_rel : Unary conj HQ.conj := turn_rel κ.step
def QPoly4.inner_rel (v : PNat → QRat) {a b x y} (h : Rel v a x) (g : Rel v b y) :
    QPoly.Evaluates v (dot a b).w (HQ.dot x y).w :=
  let t (k : Quaternion.Axis) := QPoly.mul_rel v (h k) (g k)
  QPoly.add_rel v (QPoly.add_rel v (t .w) (t .x)) (QPoly.add_rel v (t .y) (t .z))
def QPoly4.divPos_rel (v : PNat → QRat) {a x} (h : Rel v a x) (d : Pos) : Rel v (divPos a d) (HQ.divPos x d) :=
  fun k => QRat.eqv_trans (QPoly.divPos_sound v _ d) (QRat.divPos_congr d (h k))

def QPoly4.scaleRat_rel (v : PNat → QRat) {a x} (h : Rel v a x) (n : ZInt) (d : Pos) :
    Rel v (scaleRat n d a) (HQ.scaleRat n d x) :=
  fun k => QPoly.mul_rel v (QPoly.constRat_sound v n d) (h k)
def QPoly4.pow_rel (v : PNat → QRat) {a x} (h : Rel v a x) : ∀ k, Rel v (pow a k) (HQ.pow x k) :=
  PNat.rec (sc_sound (QPoly.constRat_sound v .one .xH)) fun _ => mul_rel v h
def QPoly4.compass_eig_rel : Unary compass_eig HQ.compass_eig := fun v _ _ h =>
  sc_sound (QRat.eqv_trans (QPoly.divPos_sound v _ HQ.pos3) (QRat.divPos_congr HQ.pos3
    (QPoly.sub_rel v (QPoly.mul_rel v (QPoly.constRat_sound v (.pos HQ.pos4) .xH)
      (QPoly.mul_rel v (h .w) (h .w))) (inner_rel v h h))))
def QPoly4.rotate_rel : Unary Quaternion.rotate Quaternion.rotate := fun _ _ _ h =>
  Option.rec (h .w) fun k => h (Quaternion.plane k).2
def QPoly4.compass_rel : Binary compass HQ.compass := fun v _ _ _ _ h g =>
  let term {u z} (t : Rel v u z) := mul_rel v (mul_rel v t g) (conj_rel v t)
  let cycle {s t u z} (hs : Rel v s t) (hu : Rel v u z) :=
    add_rel v (add_rel v (add_rel v hs (term hu)) (term (rotate_rel v (rotate_rel v hu))))
      (term (rotate_rel v hu))
  let turn op := turn_rel op v h
  divPos_rel v (cycle (cycle (cycle (cycle (sc_sound (QRat.eqv_refl _)) h)
    (turn Adᵢ.step)) (turn Adⱼ.step)) (turn Adₖ.step)) HQ.pos12

/-! ## Quaternion expressions and their certificates -/
def listGetD {A : Type} (d : A) : List A → PNat → A := List.fold (fun _ => d) fun x _ f => PNat.cases x f
def envOf := listGetD QRat.zero

-- Count ticks at the indexing boundary. The empty cycle selects index zero.
def Cycle.index (c : Cycle) : PNat := PNat.ticks c.period
def HQExpr.EnvRel (v : PNat → QRat) (p : PNat → QPoly4) (x : PNat → HQ) := ∀ i, QPoly4.Rel v (p i) (x i)

-- An expression supplies both interpretations and proves that they agree
-- for every pair of related local environments, including under substitution.
def HQExpr :=
  Sigma ((PNat → QPoly4) → QPoly4) fun norm =>
  Sigma ((PNat → QRat) → (PNat → HQ) → HQ) fun eval =>
    ∀ vars nps vs, HQExpr.EnvRel vars nps vs → QPoly4.Rel vars (norm nps) (eval vars vs)
def HQExpr.norm (nps : PNat → QPoly4) (e : HQExpr) := e.1 nps
def HQExpr.eval (vars : PNat → QRat) (vs : PNat → HQ) (e : HQExpr) := e.2.1 vars vs
def HQExpr.norm_sound (vars : PNat → QRat) (e : HQExpr) := e.2.2 vars
def HQExpr.constant (q : Quaternion ZInt) : HQExpr :=
  ⟨fun _ => q.map (fun n => QPoly.constRat n .xH), fun _ _ => q.map QRat.ofZInt, fun v _ _ _ =>
    let h (k : Quaternion.Axis) := QPoly.constRat_sound v (q k) .xH
    Quaternion.each (h .w) (h .x) (h .y) (h .z)⟩
def HQExpr.constZInt (n : ZInt) : HQExpr := .constant (.mk n .zero .zero .zero)
def HQExpr.basisI : HQExpr := .constant Quaternion.I
def HQExpr.basisJ : HQExpr := .constant Quaternion.J
def HQExpr.basisK : HQExpr := .constant Quaternion.K

def HQExpr.varAt (idx : PNat) : HQExpr :=
  ⟨fun _ => QPoly4.sc (QPoly.var idx), fun vars _ => HQ.sc (vars idx),
    fun vars _ _ _ => QPoly4.sc_sound (QPoly.var_sound vars idx)⟩
def HQExpr.varR (i : Cycle) : HQExpr := .varAt i.index
def HQExpr.lvar (i : Cycle) : HQExpr := ⟨fun p => p i.index, fun _ x => x i.index, fun _ _ _ h => h i.index⟩

def HQExpr.quat (w x y z : HQExpr) : HQExpr :=
  let q := Quaternion.mk w x y z
  ⟨fun ps => q.map (fun (e : HQExpr) => (e.norm ps).w), fun v xs => q.map (fun (e : HQExpr) => (e.eval v xs).w),
    fun v ps xs h =>
      let rel (k : Quaternion.Axis) := (q k).norm_sound v ps xs h .w
      Quaternion.each (rel .w) (rel .x) (rel .y) (rel .z)⟩
def HQExpr.varC (r i : PNat) : HQExpr := .quat (.varAt r) (.varAt i) (.constZInt .zero) (.constZInt .zero)
def HQExpr.varPure (x y z : PNat) : HQExpr := .quat (.constZInt .zero) (.varAt x) (.varAt y) (.varAt z)
def HQExpr.varHQ (w x y z : PNat) : HQExpr := .quat (.varAt w) (.varAt x) (.varAt y) (.varAt z)

-- Lift operations preserving evaluation to expressions in any local context.
def HQExpr.unary (f g) (sound : QPoly4.Unary f g) (a : HQExpr) : HQExpr :=
  ⟨fun ps => f (a.norm ps), fun v xs => g (a.eval v xs), fun v ps xs h => sound v (a.norm_sound v ps xs h)⟩

def HQExpr.binary (f g) (sound : QPoly4.Binary f g) (a b : HQExpr) : HQExpr :=
  ⟨fun ps => f (a.norm ps) (b.norm ps), fun v xs => g (a.eval v xs) (b.eval v xs),
    fun v ps xs h => sound v (a.norm_sound v ps xs h) (b.norm_sound v ps xs h)⟩
def HQExpr.neg := unary QPoly4.neg HQ.neg QPoly4.neg_rel
def HQExpr.add := binary QPoly4.add HQ.add QPoly4.add_rel
def HQExpr.sub := binary QPoly4.sub HQ.sub QPoly4.sub_rel
def HQExpr.mul := binary QPoly4.mul HQ.mul QPoly4.mul_rel
def HQExpr.conj := unary QPoly4.conj HQ.conj QPoly4.conj_rel
def HQExpr.divPos (a : HQExpr) (d : Pos) :=
  unary (fun p => QPoly4.divPos p d) (fun x => HQ.divPos x d) (fun v _ _ h => QPoly4.divPos_rel v h d) a
def HQExpr.scaleRat (n : ZInt) (d : Pos) :=
  unary (QPoly4.scaleRat n d) (HQ.scaleRat n d) fun v _ _ h => QPoly4.scaleRat_rel v h n d
def HQExpr.pow (a : HQExpr) (k : PNat) :=
  unary (fun p => QPoly4.pow p k) (fun x => HQ.pow x k) (fun v _ _ h => QPoly4.pow_rel v h k) a

def HQExpr.coord (k : Quaternion.Axis) :=
  unary (fun p => QPoly4.sc (p k)) (fun x => HQ.sc (x k)) fun _ _ _ h => QPoly4.sc_sound (h k)
def HQExpr.re := coord .w
def HQExpr.qx := coord .x
def HQExpr.qy := coord .y
def HQExpr.qz := coord .z
def HQExpr.im := unary QPoly4.im HQ.im fun _ _ _ h => Quaternion.each (QRat.eqv_refl _) (h .x) (h .y) (h .z)
def HQExpr.dot := binary QPoly4.dot HQ.dot fun v _ _ _ _ ha hb => QPoly4.sc_sound (QPoly4.inner_rel v ha hb)
def HQExpr.normSq (a : HQExpr) := dot a a
def HQExpr.cross := binary QPoly4.cross HQ.cross fun v _ _ _ _ ha hb =>
  Option.rec (QRat.eqv_refl _) fun k =>
    let p := Quaternion.plane k
    let product (i j : Quaternion.Axis) := QPoly.mul_rel v (ha i) (hb j)
    QPoly.sub_rel v (product p.1 p.2) (product p.2 p.1)
def HQExpr.comm (a b : HQExpr) : HQExpr := .sub (.mul a b) (.mul b a)
def HQExpr.Δ (a b : HQExpr) : HQExpr := .normSq (.comm a b)
def HQExpr.plaquette (a b : HQExpr) : HQExpr := .mul (.mul a b) (.mul (.conj a) (.conj b))
def HQExpr.compass := binary QPoly4.compass HQ.compass QPoly4.compass_rel
def HQExpr.compassEig := unary QPoly4.compass_eig HQ.compass_eig QPoly4.compass_eig_rel

def HQExpr.call (args : PNat → HQExpr) (body : HQExpr) : HQExpr :=
  ⟨fun ps => body.norm (fun i => (args i).norm ps), fun v xs => body.eval v (fun i => (args i).eval v xs),
    fun v ps xs h => body.norm_sound v _ _ (fun i => (args i).norm_sound v ps xs h)⟩

def HQExpr.letIn (val body : HQExpr) : HQExpr :=
  ⟨fun ps => body.norm (PNat.cases (val.norm ps) ps), fun v xs => body.eval v (PNat.cases (val.eval v xs) xs),
    fun v ps xs h => body.norm_sound v _ _ (PNat.cases (val.norm_sound v ps xs h) h)⟩
def HQExpr.callDef (args : List HQExpr) := call (listGetD (.constZInt .zero) args)
def HQExpr.value (vars : PNat → QRat) := eval vars (fun _ => HQ.zero)
def HQExpr.normal := norm (fun _ => QPoly4.zero)
def HQExpr.sound (vars : PNat → QRat) (e : HQExpr) : QPoly4.Rel vars e.normal (e.value vars) :=
  e.norm_sound vars _ _ (fun _ => QPoly4.sc_sound (QRat.eqv_refl _))

def verify_refl_hq (vars : PNat → QRat) (lhs rhs : HQExpr)
    (h : Eq (QPoly4.eqCheck lhs.normal rhs.normal) Bool.true) :
    HQ.Eqv (lhs.value vars) (rhs.value vars) :=
  HQ.eqv_trans (HQ.eqv_symm (HQExpr.sound vars lhs))
    (HQ.eqv_trans (QPoly4.eqCheck_sound vars _ _ h) (rhs.sound vars))

-- A certificate selects w, x, y, then z for all remaining indices.
def Quaternion.axis : PNat → Axis := PNat.cases .w (PNat.cases .x (PNat.cases .y (fun _ => .z)))

def Quaternion.component {A : Type} (q : Quaternion A) (c : PNat) := q (axis c)
def qp4Comp_sound (vars : PNat → QRat) (e : HQExpr) (c : PNat) := e.sound vars (Quaternion.axis c)
def eq_comp_zero {vars : PNat → QRat} {lhs rhs : HQExpr} (c : PNat)
    (h : HQ.Eqv (lhs.value vars) (rhs.value vars)) := QRat.sub_eqv_zero_of_eqv (h (Quaternion.axis c))
def AllEqCompZero (vars : PNat → QRat) : List (Prod HQExpr PNat) → Prop :=
  List.fold True fun ⟨e, c⟩ _ rest => And (QRat.Eqv ((HQExpr.value vars e).component c) QRat.zero) rest

def normIdealComb : List QPoly → List (Prod HQExpr PNat) → QPoly :=
  List.fold (fun _ => QPoly.zero) fun cof _ next =>
    List.cases QPoly.zero fun ⟨e, c⟩ es =>
      QPoly.add (QPoly.mul cof (e.normal.component c)) (next es)

def normIdealComb_zero (vars : PNat → QRat) : (cofs : List QPoly) → (eqs : List (Prod HQExpr PNat)) →
    AllEqCompZero vars eqs → QPoly.Evaluates vars (normIdealComb cofs eqs) .zero :=
  List.rec (fun _ _ => QRat.eqv_refl QRat.zero)
    (fun cof _ ih => List.cases (fun _ => QRat.eqv_refl QRat.zero) fun ⟨e, c⟩ es h =>
      have hz := QRat.eqv_trans (qp4Comp_sound vars e c) h.left
      have term := QPoly.mul_rel vars (QRat.eqv_refl (QPoly.eval vars cof)) hz
      QRat.eqv_trans (QPoly.add_rel vars (QRat.eqv_trans term (QRat.mul_zero _)) (ih es h.right))
        (QRat.add_zero QRat.zero))

/-! ### SOS Positivstellensatz -/
-- The two ticks distinguish a single hypothesis from a product of two.
def GeAtom := N1.Sum HQExpr (Prod HQExpr HQExpr)
def GeAtom.hyp (e : HQExpr) : GeAtom := .inl e
def GeAtom.prod (a b : HQExpr) : GeAtom := .inr (a, b)

def evalGeAtom (vars : PNat → QRat) : GeAtom → QRat :=
  let value := fun e => (HQExpr.value vars e).w
  N1.Sum.cases value (fun p => QRat.mul (value p.1) (value p.2))

def normGeAtom : GeAtom → QPoly :=
  let normal := fun e => (HQExpr.normal e).w
  N1.Sum.cases normal (fun p => QPoly.mul (normal p.1) (normal p.2))

def normGeAtom_sound (v : PNat → QRat) : ∀ g, QPoly.Evaluates v (normGeAtom g) (evalGeAtom v g) :=
  let h (e : HQExpr) := e.sound v .w
  N1.Sum.cases h fun p => QPoly.mul_rel v (h p.1) (h p.2)

def AllGeZero (vars : PNat → QRat) : List GeAtom → Prop :=
  List.fold True fun g _ rest => And (QRat.Le QRat.zero (evalGeAtom vars g)) rest

def ge_from_hq_le {vars : PNat → QRat} {rhs lhs : HQExpr}
    (h : HQ.Le (rhs.value vars) (lhs.value vars)) :=
  QRat.sub_nonneg_of_le h
def ge_from_var_nonneg {vars : PNat → QRat} (idx : Cycle) (h : QRat.Le QRat.zero (vars idx.index)) :
    QRat.Le QRat.zero (evalGeAtom vars (GeAtom.hyp (HQExpr.varR idx))) := h
def GeAtom.get := listGetD (GeAtom.hyp (.constZInt .zero))

def allGeZero_get (v : PNat → QRat) : ∀ gs i, AllGeZero v gs → QRat.Le .zero (evalGeAtom v (GeAtom.get gs i)) :=
  List.rec (fun _ _ => ZInt.le_refl ZInt.zero)
    (fun _ _ ih => PNat.cases (fun h => h.left) (fun k h => ih k h.right))

def SqCert := List (Prod ZInt (Prod Pos QPoly))
def HypCert := List (Prod PNat (Prod ZInt (Prod Pos SqCert)))
def checkPosWeights : SqCert → Bool := List.fold Bool.true fun t _ => boolAnd (ZInt.isPosBool t.1)
def normSqCert : SqCert → QPoly := List.fold QPoly.zero fun ⟨wn, wd, sp⟩ _ ih =>
    QPoly.add (QPoly.mul (QPoly.constRat wn wd) (QPoly.mul sp sp)) ih
def evalSqCert (vars : PNat → QRat) : SqCert → QRat := List.fold QRat.zero fun ⟨wn, wd, sp⟩ _ ih =>
    QRat.add (QRat.mul (QRat.rat wn wd) (QRat.mul (QPoly.eval vars sp) (QPoly.eval vars sp))) ih

def normSqCert_sound (vars : PNat → QRat) : ∀ s, QPoly.Evaluates vars (normSqCert s) (evalSqCert vars s) :=
  List.rec (QRat.eqv_refl QRat.zero) (fun ⟨wn, wd, sp⟩ _ ih =>
    QPoly.add_rel vars (QPoly.mul_rel vars (QPoly.constRat_sound vars wn wd) (QPoly.mul_sound vars sp sp)) ih)

def evalSqCert_nonneg (vars : PNat → QRat) :
    ∀ (sqs : SqCert), Eq (checkPosWeights sqs) Bool.true → QRat.Le QRat.zero (evalSqCert vars sqs) :=
  List.rec (fun _ => ZInt.le_refl ZInt.zero) (fun ⟨wn, wd, _⟩ _ ih h =>
    have hwn : ZInt.NonNeg wn := ZInt.nonneg_of_isPos (ZInt.isPos_of_bool wn (bool_and_left h))
    QRat.add_nonneg (QRat.mul_nonneg (QRat.rat_nonneg wd hwn) (QRat.sq_nonneg _)) (ih (bool_and_right h)))

def checkHypCert : HypCert → Bool :=
  List.fold Bool.true fun ⟨_, n, _, sqs⟩ _ => boolAnd (boolAnd (ZInt.isNonNegBool n) (checkPosWeights sqs))

def normHypCert (ges : List GeAtom) : HypCert → QPoly := List.fold QPoly.zero fun ⟨hidx, cn, cd, hsqs⟩ _ ih =>
    let g := normGeAtom (GeAtom.get ges hidx)
    let mult := QPoly.add (QPoly.constRat cn cd) (normSqCert hsqs)
    QPoly.add (QPoly.mul g mult) ih
def QRat.nonneg_of_eqv {a b : QRat} (h : Eqv a b) := le_congr (eqv_refl zero) (eqv_symm h)

def normHypCert_nonneg (vars : PNat → QRat) (ges : List GeAtom) (hges : AllGeZero vars ges) :
    ∀ hyps, Eq (checkHypCert hyps) Bool.true → QRat.Le QRat.zero (QPoly.eval vars (normHypCert ges hyps)) :=
  List.rec (fun _ => ZInt.le_refl ZInt.zero) (fun ⟨i, n, d, sqs⟩ _ ih h =>
    have hw := bool_and_left h
    have hc := QRat.rat_nonneg d (ZInt.isNonNeg_of_bool n (bool_and_left hw))
    have hs := evalSqCert_nonneg vars sqs (bool_and_right hw)
    have hm := QPoly.add_rel vars (QPoly.constRat_sound vars n d) (normSqCert_sound vars sqs)
    QRat.nonneg_of_eqv (QPoly.add_sound vars _ _) (QRat.add_nonneg
      (QRat.nonneg_of_eqv (QPoly.mul_rel vars (normGeAtom_sound vars _) hm)
        (QRat.mul_nonneg (allGeZero_get vars ges i hges) (QRat.add_nonneg hc hs)))
      (ih (bool_and_right h))))

def checkSOS (lhs rhs : HQExpr) (eqs : List (Prod HQExpr PNat)) (ges : List GeAtom)
    (cofs : List QPoly) (baseSqs : SqCert) (hyps : HypCert) : Bool :=
  boolAnd (boolAnd (checkPosWeights baseSqs) (checkHypCert hyps))
    (QPoly.eqCheck (HQExpr.normal (HQExpr.sub lhs rhs)).w
      (QPoly.add (QPoly.add (normIdealComb cofs eqs) (normSqCert baseSqs)) (normHypCert ges hyps)))

def verify_sos_ge (vars : PNat → QRat) (lhs rhs : HQExpr)
    (eqs : List (Prod HQExpr PNat)) (heqs : AllEqCompZero vars eqs)
    (ges : List GeAtom) (hges : AllGeZero vars ges)
    (cofs : List QPoly) (baseSqs : SqCert) (hyps : HypCert)
    (hok : Eq (checkSOS lhs rhs eqs ges cofs baseSqs hyps) Bool.true) :
    HQ.Le (rhs.value vars) (lhs.value vars) :=
  have hw := bool_and_left hok
  have hsum := QPoly.add_rel vars (normIdealComb_zero vars cofs eqs heqs) (normSqCert_sound vars baseSqs)
  have hbase := QRat.nonneg_of_eqv (QRat.eqv_trans hsum (QRat.zero_add _))
    (evalSqCert_nonneg vars baseSqs (bool_and_left hw))
  have hhyp := normHypCert_nonneg vars ges hges hyps (bool_and_right hw)
  have hgoal := QRat.eqv_trans (QRat.eqv_symm (HQExpr.sound vars (HQExpr.sub lhs rhs) .w))
    (QPoly.eqCheck_sound vars _ _ (bool_and_right hok))
  QRat.le_of_sub_nonneg (QRat.nonneg_of_eqv (QRat.eqv_trans hgoal (QPoly.add_sound vars _ _))
    (QRat.add_nonneg hbase hhyp))

def Polar : Type (u + 1) := Sigma (Type u) fun P => Sigma (Type u) fun R => P → R → N1.Empty

/-! ## Constructive arithmetic and proof by reflection -/
def Refutation (P : Type u) := P → N1.Empty
def Not0 : Type → Type := Refutation
def one_nat : Nat := 1
def two_nat := one_nat.succ
def E := N1.Eq Nat

-- Put the counter last so the result type supplies the induction motive.
def N1.induct {P : Nat → Type u} (z : P 0) (s : ∀ i : Nat, P i → P i.succ) (n : Nat) := nat_ind P n z s

def add (a b : Nat) := N1.nat_ind (fun _ => Nat) a b (fun _ => Nat.succ)
def mul (a b : Nat) := N1.nat_ind (fun _ => Nat) a 0 (fun _ => add b)
def add_zero_r : ∀ a, E (add a 0) a := N1.induct N1.Eq.refl (fun _ => N1.mapEq Nat.succ)
def add_succ_r : ∀ a b : Nat, E (add a b.succ) (add a b).succ :=
  N1.induct (fun _ => N1.Eq.refl) (fun _ ih b => N1.mapEq Nat.succ (ih b))
def add_assoc : ∀ a b c, E (add (add a b) c) (add a (add b c)) :=
  N1.induct (fun _ _ => N1.Eq.refl) (fun _ ih b c => N1.mapEq Nat.succ (ih b c))
def mul_one_l : ∀ n, E (mul one_nat n) n := add_zero_r
def mul_one_r : ∀ n, E (mul n one_nat) n := add_zero_r

def mul_dist_l : ∀ a b c, E (mul (add a b) c) (add (mul a c) (mul b c)) :=
  N1.induct (fun _ _ => N1.Eq.refl) fun x ih b c =>
    N1.chain (N1.mapEq (add c) (ih b c)) (N1.reverse (add_assoc c (mul x c) (mul b c)))

def mul_assoc : ∀ a b c, E (mul (mul a b) c) (mul a (mul b c)) :=
  N1.induct (fun _ _ => N1.Eq.refl) fun x ih b c =>
    N1.chain (mul_dist_l b (mul x b) c) (N1.mapEq (add (mul b c)) (ih b c))

def Divides (d n : Nat) := Sigma Nat fun q => E (mul q d) n
def div_refl (n : Nat) : Divides n n := ⟨one_nat, mul_one_l n⟩
def div_one (n : Nat) : Divides one_nat n := ⟨n, mul_one_r n⟩
def div_zero (d : Nat) : Divides d 0 := ⟨0, N1.Eq.refl⟩
def div_trans (a b c : Nat) (h : Divides a b) (k : Divides b c) : Divides a c :=
  ⟨mul k.1 h.1, N1.chain (mul_assoc k.1 h.1 a) (N1.chain (N1.mapEq (mul k.1) h.2) k.2)⟩

def LE (m n : Nat) := Sigma Nat fun k => E (add k m) n
def GtOne := LE two_nat
def PrimeWitness (p : Nat) := N1.Pair (GtOne p) (∀ d, Divides d p → N1.Sum (E d one_nat) (E d p))

def is_zero : Nat → Type := N1.induct N1.Unit (fun _ _ => N1.Empty)
def pred_nat : Nat → Nat := N1.induct 0 (fun k _ => k)
def succ_inj_sym (a b : Nat) (h : E a.succ b.succ) : E a b := N1.mapEq pred_nat h
def zero_ne_succ (n : Nat) : E 0 n.succ → N1.Empty := N1.eq_ind Nat 0 (fun x _ => is_zero x) N1.Unit.tt n.succ
def finite_no_self_succ : ∀ n : Nat, Refutation (E n.succ n) :=
  N1.induct (fun h => zero_ne_succ 0 (N1.reverse h)) (fun _ ih h => ih (N1.mapEq pred_nat h))
def add_cancel_l : ∀ c a b, E (add c a) (add c b) → E a b :=
  N1.induct (fun _ _ h => h) (fun _ ih a b h => ih a b (N1.mapEq pred_nat h))

def add_comm : ∀ a b, E (add a b) (add b a) := N1.induct (fun b => N1.reverse (add_zero_r b)) fun k ih b =>
    N1.chain (N1.mapEq Nat.succ (ih b)) (N1.reverse (add_succ_r b k))
def gt_shape (p : Nat) (h : GtOne p) : Sigma Nat (fun w => E p w.succ.succ) :=
  ⟨h.1, N1.chain (N1.reverse h.2) (add_comm h.1 two_nat)⟩

def prime_non_degeneracy (p : Nat) (prime : PrimeWitness p) :
    N1.Pair (Not0 (E p 0)) (Not0 (E p one_nat)) :=
  let ⟨k, h⟩ := gt_shape p prime.1
  ⟨fun e => zero_ne_succ k.succ (N1.chain (N1.reverse e) h),
   fun e => zero_ne_succ k (N1.mapEq pred_nat (N1.chain (N1.reverse e) h))⟩

def mul_zero_r : ∀ a, E (mul a 0) 0 := N1.induct N1.Eq.refl (fun _ ih => ih)
def SwapLaw (op : Nat → Nat → Nat) := (x y z : Nat) → E (op x (op y z)) (op y (op x z))
def AssocLaw (op : Nat → Nat → Nat) := (x y z : Nat) → E (op (op x y) z) (op x (op y z))

def swap_of_comm (op : Nat → Nat → Nat) (assoc : AssocLaw op) (comm : ∀ a b, E (op a b) (op b a)) :
    SwapLaw op := fun a b c => N1.chain (N1.reverse (assoc a b c))
      (N1.chain (N1.mapEq (fun x => op x c) (comm a b)) (assoc b a c))

def add_swap := swap_of_comm add add_assoc add_comm

def mul_succ_r : ∀ a b : Nat, E (mul a b.succ) (add a (mul a b)) :=
  N1.induct (fun _ => N1.Eq.refl) fun k ih b =>
    N1.mapEq Nat.succ (N1.chain (N1.mapEq (add b) (ih b)) (add_swap b k (mul k b)))
def mul_comm : ∀ a b, E (mul a b) (mul b a) := N1.induct (fun b => N1.reverse (mul_zero_r b)) fun k ih b =>
    N1.chain (N1.mapEq (add b) (ih b)) (N1.reverse (mul_succ_r b k))

-- Strip one common block until a counter reaches zero.
def pairedDescent {P : Nat → Nat → Type} (left : ∀ b, P 0 b) (right : ∀ a : Nat, P a.succ 0)
    (step : ∀ a b, P a b → P a.succ b.succ) : ∀ a b, P a b :=
  N1.induct left (fun i ih => N1.induct (right i) (fun j _ => step i j (ih j)))

def mul_cancel_r_pos (c : Nat) : ∀ a b, E (mul a c.succ) (mul b c.succ) → E a b :=
  let p := c.succ
  pairedDescent
    (N1.induct (fun _ => N1.Eq.refl)
      (fun j _ h => N1.empty_elim _ (zero_ne_succ (add c (mul j p)) h)))
    (fun k h => N1.empty_elim _ (zero_ne_succ (add c (mul k p)) (N1.reverse h)))
    (fun k j ih h => N1.mapEq Nat.succ (ih (add_cancel_l p (mul k p) (mul j p) h)))

def mul_cancel_l (c a b : Nat) (h : E (mul c.succ a) (mul c.succ b)) : E a b :=
  mul_cancel_r_pos c a b (N1.chain (mul_comm a c.succ) (N1.chain h (mul_comm c.succ b)))
def CayleyAdd := add
def CayleyMul := mul
def cayley_add_reflect (a b : Nat) (h : ∀ x, E (CayleyAdd a x) (CayleyAdd b x)) : E a b :=
  N1.chain (N1.reverse (add_zero_r a)) (N1.chain (h 0) (add_zero_r b))
def cayley_mul_reflect (a b : Nat) (h : ∀ x, E (CayleyMul a x) (CayleyMul b x)) : E a b :=
  N1.chain (N1.reverse (mul_one_r a)) (N1.chain (h one_nat) (mul_one_r b))

-- The divisor is d + 1. The gap witnesses that the remainder is at most d.
def Division (a d : Nat) : Type :=
  Sigma Nat fun q => Sigma Nat fun r => Sigma Nat fun gap =>
    N1.Pair (E a (add (mul q d.succ) r)) (E (add r gap) d)

-- Increment the remainder until the gap reaches zero, then increment the quotient.
def division_step (a d q r gap : Nat) (h : E a (add (mul q d.succ) r)) :
    E (add r gap) d → Division a.succ d :=
  let m := mul q d.succ
  N1.nat_ind (fun g => E (add r g) d → Division a.succ d) gap
    (fun bound =>
      let rd := N1.chain (N1.reverse (add_zero_r r)) bound
      let ar := N1.chain h (N1.chain (add_comm m r) (N1.mapEq (fun t => add t m) rd))
      ⟨q.succ, 0, d, N1.chain (N1.mapEq Nat.succ ar)
        (N1.reverse (add_zero_r (mul q.succ d.succ))), N1.Eq.refl⟩)
    (fun k _ bound =>
      ⟨q, r.succ, k, N1.chain (N1.mapEq Nat.succ h) (N1.reverse (add_succ_r m r)),
        N1.chain (N1.reverse (add_succ_r r k)) bound⟩)

def euclid_div (a d : Nat) : Division a d :=
  N1.nat_ind (fun k => Division k d) a ⟨0, 0, d, N1.Eq.refl, N1.Eq.refl⟩
    (fun k ⟨q, r, gap, h, bound⟩ => division_step k d q r gap h bound)

-- LE exhibits a gap. LT exhibits a positive gap.
def LT (i n : Nat) := Sigma Nat (fun g => E (add g i).succ n)
def Dec (P : Type) := N1.Sum P (Not0 P)

def split_le (i n : Nat) : LE i n → N1.Sum (E i n) (LT i n)
  | ⟨.zero, h⟩ => .inl h
  | ⟨.succ g, h⟩ => .inr ⟨g, h⟩

def lt_succ_le (i n : Nat) (l : LT i n.succ) : LE i n := ⟨l.1, succ_inj_sym _ _ l.2⟩
def le_step (i n : Nat) (l : LE i n) : LE i n.succ := ⟨l.1.succ, N1.mapEq Nat.succ l.2⟩
def le_refl (i : Nat) : LE i i := ⟨0, N1.Eq.refl⟩
def lt_zero (i : Nat) (l : LT i 0) := zero_ne_succ _ (N1.reverse l.2)

-- Extend the table of earlier values by computing its next entry.
def strong_ind (P : Nat → Type) (step : ∀ n, (∀ i, LT i n → P i) → P n) (n : Nat) : P n :=
  step n (N1.nat_ind (fun k => ∀ i, LT i k → P i) n
    (fun i h => N1.empty_elim _ (lt_zero i h))
    (fun k ih i h => (split_le i k (lt_succ_le i k h)).fold
      (fun e => N1.eq_ind Nat k (fun t _ => P t) (step k ih) i (N1.reverse e)) (ih i)))

def Least (P : Nat → Type) (n : Nat) :=
  Sigma Nat (fun i => N1.Pair (LE i n) (N1.Pair (P i) (∀ j, LT j i → Not0 (P j))))
def Missing (P : Nat → Type) (n : Nat) := ∀ i, LE i n → Not0 (P i)
def Scan (P : Nat → Type) (n : Nat) := N1.Sum (Least P n) (Missing P n)

def bounded_minimum (P : Nat → Type) (dec : ∀ i, Dec (P i)) (n : Nat) : Scan P n :=
  let visit (k : Nat) (prev : ∀ i, LT i k → Not0 (P i)) : Scan P k :=
    (dec k).fold (fun p => .inl ⟨k, le_refl k, p, prev⟩) fun np => .inr fun i h p =>
      (split_le i k h).fold (fun e => np (N1.eq_ind Nat i (fun t _ => P t) p k e)) (fun l => prev i l p)
  N1.nat_ind (Scan P) n (visit 0 (fun i l _ => lt_zero i l)) fun k ih =>
    ih.fold (fun ⟨i, h, rest⟩ => .inl ⟨i, le_step i k h, rest⟩)
      (fun miss => visit k.succ (fun i l => miss i (lt_succ_le i k l)))

def lt_succ {a b : Nat} (l : LT a b) : LT a.succ b.succ :=
  ⟨l.1, N1.mapEq Nat.succ (N1.chain (add_succ_r l.1 a) l.2)⟩
def lt_ne {a b : Nat} (l : LT a b) (e : E a b) : N1.Empty :=
  zero_ne_succ l.1 (add_cancel_l a 0 l.1.succ
    (N1.chain (add_zero_r a) (N1.chain e (N1.chain (N1.reverse l.2) (add_comm l.1.succ a)))))

def NatComparison (a b : Nat) := Sigma (Option θ) (fun s => bySign s (LT a b) (E a b) (LT b a))
def compare_succ (a b : Nat) : ∀ s, bySign s (LT a b) (E a b) (LT b a) →
    bySign s (LT a.succ b.succ) (E a.succ b.succ) (LT b.succ a.succ) :=
  θ.phases (N1.mapEq Nat.succ) lt_succ lt_succ

def natCompare : ∀ a b, NatComparison a b := pairedDescent
  (fun | .zero => ⟨.none, N1.Eq.refl⟩ | .succ b => ⟨.some .π, b, N1.mapEq Nat.succ (add_zero_r b)⟩)
  (fun a => ⟨.some .τ, a, N1.mapEq Nat.succ (add_zero_r a)⟩)
  (fun a b c => ⟨c.1, compare_succ a b c.1 c.2⟩)

def natSign (a b : Nat) := (natCompare a b).1
def natSign_reverse : ∀ a b, N1.Eq (Option θ) (natSign b a) (Option.map ε (natSign a b)) :=
  pairedDescent (fun | .zero => N1.Eq.refl | .succ _ => N1.Eq.refl)
    (fun _ => N1.Eq.refl) (fun _ _ ih => ih)

def NatComparison.fold {a b : Nat} {C : Sort u} (c : NatComparison a b)
    (lt : LT a b → C) (eq : E a b → C) (gt : LT b a → C) : C :=
  θ.phases (P := fun s => bySign s (LT a b) (E a b) (LT b a) → C) eq gt lt c.1 c.2

def nat_dec (a b : Nat) : Dec (E a b) :=
  (natCompare a b).fold (fun h => .inr (lt_ne h)) N1.Sum.inl (fun h => .inr fun e => lt_ne h (N1.reverse e))
def quotient_bound (d n q : Nat) (h : E (mul q d.succ) n) : LE q n :=
  ⟨mul q d, N1.chain (add_comm (mul q d) q) (N1.chain (N1.reverse (mul_succ_r q d)) h)⟩

def dec_divides : ∀ d n, Dec (Divides d n)
  | .zero, n => (nat_dec 0 n).fold (fun e => .inl ⟨0, e⟩)
      (fun ne => .inr fun ⟨q, h⟩ => ne (N1.chain (N1.reverse (mul_zero_r q)) h))
  | .succ k, n =>
    let scan := bounded_minimum (fun q => E (mul q k.succ) n) (fun q => nat_dec (mul q k.succ) n) n
    scan.fold (fun ⟨q, _, h, _⟩ => .inl ⟨q, h⟩)
      (fun miss => .inr fun ⟨q, h⟩ => miss q (quotient_bound k n q h) h)

def divisor_bound (d k : Nat) : Divides d k.succ → LE d k.succ
  | ⟨.zero, h⟩ => N1.empty_elim _ (zero_ne_succ k h)
  | ⟨.succ q, h⟩ => ⟨mul q d, N1.chain (add_comm (mul q d) d) h⟩

def lt_unshift (i j : Nat) (l : LT i.succ j.succ) : LT i j :=
  ⟨l.1, N1.chain (N1.reverse (add_succ_r l.1 i)) (succ_inj_sym _ _ l.2)⟩

-- A proper nonunit divisor would occur earlier in the same search.
def least_prime (k i : Nat) (hit : Divides i.succ.succ k.succ.succ)
    (earlier : ∀ j, LT j i → Not0 (Divides j.succ.succ k.succ.succ)) : PrimeWitness i.succ.succ :=
  ⟨⟨i, add_comm i two_nat⟩, fun
    | .zero, ⟨q,h⟩ => N1.empty_elim _ (zero_ne_succ i.succ (N1.chain (N1.reverse (mul_zero_r q)) h))
    | .succ .zero, _ => .inl N1.Eq.refl
    | .succ (.succ j), h => (split_le _ _ (divisor_bound _ i.succ h)).fold N1.Sum.inr
      (fun l => N1.empty_elim _ (earlier j (lt_unshift j i (lt_unshift _ _ l)) (div_trans _ _ _ h hit)))⟩

def exists_prime_divisor (k : Nat) :
    Sigma Nat (fun p => N1.Pair (PrimeWitness p) (Divides p k.succ.succ)) :=
  let n := k.succ.succ
  let scan := bounded_minimum (fun i => Divides i.succ.succ n) (fun i => dec_divides i.succ.succ n) k
  scan.fold (fun ⟨i, _, hit, earlier⟩ => ⟨i.succ.succ, least_prime k i hit earlier, hit⟩)
    (fun miss => N1.empty_elim _ (miss k (le_refl k) (div_refl n)))

def Vec := Seq Nat
def partial_prod : ∀ n, Vec n → Nat := N1.induct (fun _ => one_nat) fun _ f v => mul (f v.2) v.1
def AllPrime (n : Nat) := N1.nat_ind (fun k => Vec k → Type) n
  (fun _ => N1.Unit) (fun _ all v => N1.Pair (PrimeWitness v.1) (all v.2))
def Factorization (n : Nat) :=
  Sigma Nat (fun l => Sigma (Vec l) (fun v => N1.Pair (AllPrime l v) (E (partial_prod l v) n)))
def nonzero (n : Nat) := Not0 (E n 0)

def quotient_strict (u w n : Nat) (h : E (mul u.succ w.succ.succ) n) : LT u.succ n :=
  ⟨add w (mul u w.succ), (quotient_bound w.succ n u.succ h).2⟩

def factor_nonzero : ∀ n, nonzero n → Factorization n :=
  strong_ind (fun n => nonzero n → Factorization n) fun
    | .zero, _, nz => N1.empty_elim _ (nz N1.Eq.refl)
    | .succ .zero, _, _ => ⟨0, N1.Unit.tt, N1.Unit.tt, N1.Eq.refl⟩
    | .succ (.succ k), smaller, _ =>
      match exists_prime_divisor k with
      | ⟨_, _, .zero, h⟩ => N1.empty_elim _ (zero_ne_succ k.succ h)
      | ⟨p, prime, .succ u, h⟩ =>
        let ⟨w, shape⟩ := gt_shape p prime.1
        let small := quotient_strict u w _ (N1.chain (N1.mapEq (mul u.succ) (N1.reverse shape)) h)
        let ⟨l, v, cert, prod⟩ := smaller u.succ small (fun e => zero_ne_succ u (N1.reverse e))
        ⟨l.succ, ⟨p, v⟩, ⟨prime, cert⟩, N1.chain (N1.mapEq (fun t => mul t p) prod) h⟩

def fta_existence (k : Nat) := factor_nonzero k.succ (fun e => zero_ne_succ k (N1.reverse e))
def sum_zero_right (x g : Nat) (h : E (add x g) 0) : E g 0 :=
  (split_le g 0 ⟨x, h⟩).fold id (fun l => N1.empty_elim _ (lt_zero g l))

-- Subtract equal blocks of d from both sides of q*d = v*d + g.
def cancel_blocks (d g : Nat) : ∀ v q, E (mul q d) (add (mul v d) g) → Divides d g :=
  pairedDescent (fun q h => ⟨q, h⟩)
    (fun j h => ⟨0, N1.reverse (sum_zero_right (mul j.succ d) g (N1.reverse h))⟩)
    (fun j k ih h => ih (add_cancel_l d (mul k d) (add (mul j d) g)
      (N1.chain h (add_assoc d (mul j d) g))))

def div_difference (d x y g : Nat) : Divides d x → Divides d y → E x (add y g) → Divides d g
  | ⟨q, hx⟩, ⟨v, hy⟩, h =>
    cancel_blocks d g v q (N1.chain hx (N1.chain h (N1.mapEq (fun t => add t g) (N1.reverse hy))))

def N1.mapBinary (op : Nat → Nat → Nat) {a b c d : Nat} (h : E a b) (k : E c d) :
    E (op a c) (op b d) := ⟨h.1, congrArg2 op h.2 k.2⟩
def div_sum (d x y : Nat) : Divides d x → Divides d y → Divides d (add x y)
  | ⟨q, hx⟩, ⟨v, hy⟩ => ⟨add q v, N1.chain (mul_dist_l q v d) (N1.mapBinary add hx hy)⟩
def div_scale (d x c : Nat) (h : Divides d x) := div_trans d x _ h ⟨c, N1.Eq.refl⟩
def div_rewrite (d x y : Nat) (e : E x y) (h : Divides d x) : Divides d y := ⟨h.1, N1.chain h.2 e⟩

def mul_dist_r (c x y : Nat) : E (mul c (add x y)) (add (mul c x) (mul c y)) :=
  N1.chain (mul_comm c (add x y)) (N1.chain (mul_dist_l x y c)
    (N1.mapBinary add (mul_comm x c) (mul_comm y c)))

def Bezout (a b g : Nat) := Sigma Nat fun u => Sigma Nat fun v =>
  N1.Sum (E (mul u a) (add (mul v b) g)) (E (mul v b) (add (mul u a) g))

def Common (a b g : Nat) := N1.Pair (Divides g a) (Divides g b)
def Greatest (a b g : Nat) := ∀ d, Common a b d → Divides d g
def GCD (a b : Nat) := Sigma Nat fun g => N1.Pair (Common a b g) (N1.Pair (Greatest a b g) (Bezout a b g))

def greatest_from_bezout (a b g : Nat) : Bezout a b g → Greatest a b g
  | ⟨u, v, gap⟩, d, ⟨da, db⟩ =>
    let dx := div_scale d a u da
    let dy := div_scale d b v db
    gap.fold (div_difference d _ _ g dx dy) (div_difference d _ _ g dy dx)

-- Adding the same prefix preserves a difference.
def translate_difference (c x y X Y g : Nat) (hx : E X (add c x)) (hy : E Y (add c y))
    (h : E x (add y g)) : E X (add Y g) :=
  N1.chain hx (N1.chain (N1.mapEq (add c) h)
    (N1.reverse (N1.chain (N1.mapEq (fun t => add t g) hy) (add_assoc c y g))))

def bezout_lift (a b q r g : Nat) (h : E a (add (mul q b) r)) : Bezout b r g → Bezout a b g
  | ⟨u, v, gap⟩ =>
    let hx := mul_dist_l (mul v q) u b
    let hy := N1.chain (N1.mapEq (mul v) h) (N1.chain (mul_dist_r v (mul q b) r)
      (N1.mapEq (fun t => add t (mul v r)) (N1.reverse (mul_assoc v q b))))
    ⟨v, add (mul v q) u, gap.fold
      (fun e => .inr (translate_difference _ _ _ _ _ g hx hy e))
      (fun e => .inl (translate_difference _ _ _ _ _ g hy hx e))⟩

def euclid_gcd_bezout (a b : Nat) : GCD a b :=
  strong_ind (fun k => ∀ t, GCD t k) (fun
    | .zero, _, t => ⟨t, ⟨div_refl t, div_zero t⟩, (fun _ h => h.1),
        one_nat, 0, N1.Sum.inl (mul_one_l t)⟩
    | .succ d, rec, t =>
      let ⟨q, r, gap, h, bound⟩ := euclid_div t d
      let l := N1.mapEq Nat.succ (N1.chain (add_comm gap r) bound)
      let ⟨g, ⟨gb, gr⟩, _, sub⟩ := rec r ⟨gap, l⟩ d.succ
      let bez := bezout_lift t d.succ q r g h sub
      let ga := div_rewrite g _ t (N1.reverse h) (div_sum g _ r (div_scale g d.succ q gb) gr)
      ⟨g, ⟨ga, gb⟩, greatest_from_bezout t d.succ g bez, bez⟩) b a

def scaled_difference (x y g b : Nat) (h : E x (add y g)) :=
  N1.chain (N1.mapEq (fun t => mul t b) h) (mul_dist_l y g b)

def product_swap (u p b : Nat) : E (mul (mul u p) b) (mul (mul u b) p) :=
  N1.chain (mul_assoc u p b)
    (N1.chain (N1.mapEq (mul u) (mul_comm p b)) (N1.reverse (mul_assoc u b p)))

def coprime_product (p a b : Nat) : Bezout p a one_nat → Divides p (mul a b) → Divides p b
  | ⟨u, v, gap⟩, hab =>
    let dx : Divides p (mul (mul u p) b) := ⟨mul u b, product_swap u b p⟩
    let dy := div_rewrite p _ _ (N1.reverse (mul_assoc v a b)) (div_scale p _ v hab)
    div_rewrite p _ b (mul_one_l b) (gap.fold
      (fun e => div_difference p _ _ _ dx dy (scaled_difference _ _ _ b e))
      (fun e => div_difference p _ _ _ dy dx (scaled_difference _ _ _ b e)))

def euclid_lemma (p a b : Nat) (prime : PrimeWitness p) (h : Divides p (mul a b)) :
    N1.Sum (Divides p a) (Divides p b) :=
  let ⟨g, ⟨gp, ga⟩, _, bez⟩ := euclid_gcd_bezout p a
  (prime.2 g gp).fold
    (fun e => .inr (coprime_product p a b (N1.eq_ind Nat g (fun t _ => Bezout p a t) bez _ e) h))
    (fun e => .inl (N1.eq_ind Nat g (fun t _ => Divides t a) ga _ e))

def indicator (t p : Nat) := cond (isNeutral (natSign t p)) one_nat 0
def count (t : Nat) : ∀ l, Vec l → Nat := N1.induct (fun _ => 0) fun _ f v => add (indicator t v.1) (f v.2)

def prime_not_div_one (p : Nat) (prime : PrimeWitness p) (h : Divides p one_nat) : N1.Empty :=
  let nondeg := prime_non_degeneracy p prime
  (split_le p 1 (divisor_bound p 0 h)).fold nondeg.2 fun lt =>
    nondeg.1 (sum_zero_right lt.1 p (lt_succ_le p 0 lt).2)

-- Removing one occurrence preserves primality, divides the product by p,
-- and subtracts exactly one from the multiplicity of p.
def Removed (p l : Nat) (v : Vec l) : Type :=
  Sigma Nat fun k => Sigma (Vec k) fun w =>
    N1.Pair (AllPrime k w) (N1.Pair
      (E (partial_prod l v) (mul (partial_prod k w) p))
      ((t : Nat) → E (count t l v) (add (indicator t p) (count t k w))))

def remove_prime (p : Nat) : (l : Nat) → (v : Vec l) → PrimeWitness p → AllPrime l v →
    Divides p (partial_prod l v) → Removed p l v
  | .zero, _, prime, _, h => N1.empty_elim _ (prime_not_div_one p prime h)
  | .succ k, v, prime, all, h =>
    (euclid_lemma p (partial_prod k v.2) v.1 prime h).fold
      (fun dt =>
        let ⟨j, w, primes, prod, counts⟩ := remove_prime p k v.2 prime all.2 dt
        ⟨j.succ, ⟨v.1, w⟩, ⟨all.1, primes⟩,
          N1.chain (N1.mapEq (fun x => mul x v.1) prod) (product_swap (partial_prod j w) p v.1),
          fun t => N1.chain (N1.mapEq (add (indicator t v.1)) (counts t))
            (add_swap (indicator t v.1) (indicator t p) (count t j w))⟩)
      (fun dh => (all.1.2 p dh).fold
        (fun e => N1.empty_elim _ ((prime_non_degeneracy p prime).2 e))
        (fun e => N1.eq_ind Nat v.1 (fun t _ => Removed t k.succ v)
          ⟨k, v.2, all.2, N1.Eq.refl, fun _ => N1.Eq.refl⟩ p (N1.reverse e)))

def SameMultiset (l : Nat) (v : Vec l) (m : Nat) (w : Vec m) := (t : Nat) → E (count t l v) (count t m w)

def prime_cancel (p a b : Nat) (prime : PrimeWitness p) (h : E (mul a p) (mul b p)) : E a b :=
  let shape := gt_shape p prime.1
  mul_cancel_r_pos shape.1.succ a b
    (N1.eq_ind Nat p (fun t _ => E (mul a t) (mul b t)) h _ shape.2)

def fta_uniqueness : (l : Nat) → (v : Vec l) → (m : Nat) → (w : Vec m) →
    AllPrime l v → AllPrime m w → E (partial_prod l v) (partial_prod m w) → SameMultiset l v m w
  | .zero, _, .zero, _, _, _, _ => fun _ => N1.Eq.refl
  | .zero, _, .succ j, w, _, all, h =>
    N1.empty_elim _ (prime_not_div_one w.1 all.1 ⟨partial_prod j w.2, N1.reverse h⟩)
  | .succ k, v, m, w, all, aw, h =>
    let ⟨j, z, primes, prod, counts⟩ := remove_prime v.1 m w all.1 aw ⟨partial_prod k v.2, h⟩
    let eq := prime_cancel v.1 (partial_prod k v.2) (partial_prod j z) all.1 (N1.chain h prod)
    let ih := fta_uniqueness k v.2 j z all.2 primes eq
    fun t => N1.chain (N1.mapEq (add (indicator t v.1)) (ih t)) (N1.reverse (counts t))

-- Canonical polynomial syntax. A polynomial is an ordered list of monomials.
-- A monomial is an ordered list of variable indices. Repetition records
-- coefficients in the outer list and exponents in the inner list.
def nonpositive (s : Option θ) : θ := bySign s .τ .τ .π
def natLE (a b : Nat) : θ := nonpositive (natSign a b)
def Mono := List Nat
def Poly := List Mono

def monoSign : Mono → Mono → Option θ := List.fold (List.fold .none (fun _ _ _ => .some .π)) fun a _ compare =>
    List.fold (.some .τ) fun b tail _ => firstSign (natSign a b) (compare tail)
def monoLE (a b : Mono) : θ := nonpositive (monoSign a b)
def insert (A : Type) (le : A → A → θ) (x : A) : List A → List A := List.fold (.cons x .nil) fun y ys ih =>
    (le x y).choose (.cons x (.cons y ys)) (.cons y ih)
def fold_values (A : Type) (unit : Nat) (op : Nat → Nat → Nat) (f : A → Nat) := sparseEval op unit f

def insert_sound (A : Type) (le : A → A → θ) (unit : Nat) (op : Nat → Nat → Nat)
    (value : A → Nat) (swap : SwapLaw op) (x : A) :
    (s : List A) → E (fold_values A unit op value (insert A le x s))
      (op (value x) (fold_values A unit op value s)) :=
  let ev := fold_values A unit op value
  List.rec N1.Eq.refl fun y ys ih =>
    (le x y).casesOn
      (P := fun p => E (ev (p.choose (.cons x (.cons y ys)) (.cons y (insert A le x ys))))
        (op (value x) (op (value y) (ev ys))))
      N1.Eq.refl (N1.chain (N1.mapEq (op (value y)) ih) (swap (value y) (value x) (ev ys)))

def merge (A : Type) (le : A → A → θ) (xs ys : List A) := List.fold ys (fun x _ => insert A le x) xs

def merge_sound (A : Type) (le : A → A → θ) (unit : Nat) (op : Nat → Nat → Nat)
    (value : A → Nat) (left_id : (y : Nat) → E (op unit y) y)
    (assoc : AssocLaw op) (swap : SwapLaw op) :
    let ev := fold_values A unit op value
    ∀ xs ys, E (ev (merge A le xs ys)) (op (ev xs) (ev ys)) :=
  let ev := fold_values A unit op value
  List.rec (fun ys => N1.reverse (left_id (ev ys))) fun x tail ih ys =>
    N1.chain (insert_sound A le unit op value swap x (merge A le tail ys))
      (N1.chain (N1.mapEq (op (value x)) (ih ys)) (N1.reverse (assoc (value x) (ev tail) (ev ys))))

def mul_swap := swap_of_comm mul mul_assoc mul_comm

def mono_eval (rho : Nat → Nat) : Mono → Nat := fold_values Nat one_nat mul rho
def poly_eval (rho : Nat → Nat) : Poly → Nat := fold_values Mono 0 add (mono_eval rho)
def mono_mul := merge Nat natLE
def poly_add := merge Mono monoLE

def mono_mul_sound (rho : Nat → Nat) := merge_sound Nat natLE one_nat mul rho mul_one_l mul_assoc mul_swap
def poly_add_sound (rho : Nat → Nat) :=
  merge_sound Mono monoLE 0 add (mono_eval rho) (fun _ => N1.Eq.refl) add_assoc add_swap

def times_mono (m : Mono) : Poly → Poly := List.fold .nil fun x _ => insert Mono monoLE (mono_mul m x)
def poly_mul (p q : Poly) : Poly := List.fold .nil (fun m _ => poly_add (times_mono m q)) p

def times_mono_sound (rho : Nat → Nat) (m : Mono) :
    (q : Poly) → E (poly_eval rho (times_mono m q)) (mul (mono_eval rho m) (poly_eval rho q)) :=
  let val := mono_eval rho
  List.rec (N1.reverse (mul_zero_r (val m))) fun x tail ih =>
    N1.chain (insert_sound Mono monoLE 0 add val add_swap (mono_mul m x) (times_mono m tail))
      (N1.chain (N1.mapBinary add (mono_mul_sound rho m x) ih)
        (N1.reverse (mul_dist_r (val m) (val x) (poly_eval rho tail))))

def poly_mul_sound (rho : Nat → Nat) :
    ∀ p q, E (poly_eval rho (poly_mul p q)) (mul (poly_eval rho p) (poly_eval rho q)) :=
  List.rec (fun _ => N1.Eq.refl) fun m tail ih q =>
    N1.chain (poly_add_sound rho (times_mono m q) (poly_mul tail q))
      (N1.chain (N1.mapBinary add (times_mono_sound rho m q) (ih q))
        (N1.reverse (mul_dist_l (mono_eval rho m) (poly_eval rho tail) (poly_eval rho q))))

-- A depth bound gives structural recursion for every finite expression.
-- Atoms are 0, 1, or an arbitrary variable. Internal nodes are sums or products.
def Atom := N1.Sum θ Nat
def Binary (A : Type) := N1.Sum (N1.Pair A A) (N1.Pair A A)

def Expr : Nat → Type := N1.induct Atom fun _ A => N1.Sum Atom (Binary A)

def expr_fold (C : Type) (atom : Atom → C) (plus times : C → C → C) : ∀ n, Expr n → C :=
  N1.induct atom fun k recEval =>
    let apply := fun (f : C → C → C) (p : N1.Pair (Expr k) (Expr k)) =>
      f (recEval p.1) (recEval p.2)
    N1.Sum.cases atom (N1.Sum.cases (apply plus) (apply times))

def atom_eval (rho : Nat → Nat) : Atom → Nat := N1.Sum.cases (θ.cases one_nat 0) rho
def eval (rho : Nat → Nat) := expr_fold Nat (atom_eval rho) add mul
def atom_norm : Atom → Poly := N1.Sum.cases (θ.cases (.cons .nil .nil) .nil) (fun i => .cons (.cons i .nil) .nil)
def norm := expr_fold Poly atom_norm poly_add poly_mul

def atom_sound (rho : Nat → Nat) : ∀ z, E (poly_eval rho (atom_norm z)) (atom_eval rho z) :=
  N1.Sum.cases (θ.cases N1.Eq.refl N1.Eq.refl)
    (fun i => N1.chain (add_zero_r (mul (rho i) one_nat)) (mul_one_r (rho i)))

def norm_sound (rho : Nat → Nat) : ∀ n (e : Expr n), E (poly_eval rho (norm n e)) (eval rho n e) :=
  N1.induct (atom_sound rho) fun _ ih =>
    N1.Sum.cases (atom_sound rho) (N1.Sum.cases
      (fun p => N1.chain (poly_add_sound rho _ _) (N1.mapBinary add (ih p.1) (ih p.2)))
      (fun p => N1.chain (poly_mul_sound rho _ _) (N1.mapBinary mul (ih p.1) (ih p.2))))

def semiring_reflection (i j : Nat) (e : Expr i) (f : Expr j)
    (h : N1.Eq Poly (norm i e) (norm j f)) (rho : Nat → Nat) : E (eval rho i e) (eval rho j f) :=
  N1.chain (N1.reverse (norm_sound rho i e))
    (N1.chain (N1.mapEq (poly_eval rho) h) (norm_sound rho j f))

def cayley_add_comp := add_assoc
def cayley_mul_comp := mul_assoc

/-! ## Arithmetic witnesses -/
def N1.both {A : Type u} {B : Type v} (a : A) (b : B) : Pair A B := ⟨a, b⟩
def N1.four (a : A) (b : B) (c : C) (d : D) := both a (both b (both c d))
def N1.witness {A : Sort u} (x : A) : (N1.PropWitness x : Type) := N1.PropWitness.witness

-- A bundle's type is the product of the statements of its witnesses.
def N1.statement {A : Type u} (_ : A) := A

-- Cancellation, division, prime factorization and uniqueness of multiplicities.
def PrimeArithmetic_witness :=
  N1.four add_cancel_l mul_cancel_l euclid_div
    (N1.four dec_divides exists_prime_divisor euclid_gcd_bezout
      (N1.both euclid_lemma (N1.both fta_existence fta_uniqueness)))

def PrimeArithmetic := N1.statement PrimeArithmetic_witness
def PrimeArithmetic_witness_staged := N1.atStage 8 PrimeArithmetic_witness

def PolynomialReflection_witness :=
  N1.four cayley_add_comp cayley_mul_comp cayley_add_reflect
    (N1.both cayley_mul_reflect (N1.both norm_sound semiring_reflection))
def PolynomialReflection := N1.statement PolynomialReflection_witness
def PolynomialReflection_witness_staged := N1.atStage 8 PolynomialReflection_witness

/-! ## Finite rooms and Hilbert’s hotel -/
def Iso (A B : Type u) :=
  Sigma (A → B) fun f => Sigma (B → A) fun g =>
    N1.Pair (∀ a, N1.Eq A (g (f a)) a) (∀ b, N1.Eq B (f (g b)) b)

def Equivalent (A : Type u) (B : Type v) := N1.Pair (A → B) (B → A)
def nno_rec (X : Type u) (z : X) (step : X → X) : Nat → X := N1.induct z (fun _ => step)

def nno_universal (X : Type u) (z : X) (step : X → X) :
    Sigma (Nat → X) fun f => N1.Pair (N1.Eq X (f 0) z)
      (N1.Pair ((n : Nat) → N1.Eq X (f (Nat.succ n)) (step (f n)))
        ((g : Nat → X) → N1.Eq X (g 0) z → ((n : Nat) → N1.Eq X (g (Nat.succ n)) (step (g n))) →
          (n : Nat) → N1.Eq X (g n) (f n))) :=
  let f := nno_rec X z step
  ⟨f, ⟨N1.Eq.refl, ⟨fun _ => N1.Eq.refl, fun g start next n =>
    N1.nat_ind (fun k => N1.Eq X (g k) (f k)) n start
      (fun k ih => N1.chain (next k) (N1.mapEq step ih))⟩⟩⟩

def epsilon_twice : (s : θ) → N1.Eq θ (ε (ε s)) s := θ.cases N1.Eq.refl N1.Eq.refl
def position_period (s : θ) (n : Nat) := epsilon_twice (nno_rec θ s ε n)

def polarity_basis (P : θ → Type u) (closed : (s : θ) → P s → P (ε s)) :
    Equivalent ((s : θ) → P s) (P .τ) :=
  ⟨fun all => all .τ, fun seed => θ.cases seed (closed .τ seed)⟩

def Rooms (n : Nat) : Type := nno_rec Type N1.Empty (N1.Sum N1.Unit) n
def Rooms.head {A : Type} : N1.Sum N1.Unit A := N1.Sum.inl N1.Unit.tt
def Rooms.tail {A : Type} (a : A) : N1.Sum N1.Unit A := N1.Sum.inr a
def Rooms.cases {A : Type} (P : N1.Sum N1.Unit A → Type u) (x : N1.Sum N1.Unit A)
    (h : P Rooms.head) (t : (a : A) → P (Rooms.tail a)) : P x :=
  N1.Sum.cases (P := P) (Cycle.single h) t x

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

def finite_no_hotel (n : Nat) : Iso (N1.Sum N1.Unit (Rooms n)) (Rooms n) → N1.Empty
  | ⟨f, g, left, _⟩ => finite_no_embedding n f fun x y h =>
    N1.chain (N1.reverse (left x)) (N1.chain (N1.mapEq g h) (left y))

-- The extra room becomes zero and the other rooms advance by one.

def hh_to : N1.Sum N1.Unit Nat → Nat := N1.Sum.cases (fun _ => 0) Nat.succ
def hh_from : Nat → N1.Sum N1.Unit Nat
  | .zero => Rooms.head
  | .succ n => Rooms.tail n

def hilbert_hotel_iso : Iso (N1.Sum N1.Unit Nat) Nat :=
  ⟨hh_to, ⟨hh_from,
    ⟨N1.Sum.cases (Cycle.single N1.Eq.refl) (fun _ => N1.Eq.refl),
     fun | .zero => N1.Eq.refl | .succ _ => N1.Eq.refl⟩⟩⟩

def disprove_cardinal_cancellation (cancel : ∀ X : Type, Refutation (Iso (N1.Sum N1.Unit X) X)) :=
  cancel Nat hilbert_hotel_iso

/-! ## Quaternion phases -/
def HQ.positivePhase : HQ :=
  let h := QRat.rat ZInt.one (.xO .xH)
  .mk h.neg h h h
def HQ.phase (s : Option θ) : HQ := bySign s (conj positivePhase) one positivePhase

theorem HQ.phase_ε : (s : Option θ) →
    let q := phase s
    let r := phase (Option.map ε s)
    And (Eq r (conj q)) (And (Eqv (mul q q) r) (Eqv (mul r q) one)) :=
  θ.phases
    ⟨rfl, Quaternion.each rfl rfl rfl rfl, Quaternion.each rfl rfl rfl rfl⟩
    ⟨rfl, Quaternion.each rfl rfl rfl rfl, Quaternion.each rfl rfl rfl rfl⟩
    ⟨rfl, Quaternion.each rfl rfl rfl rfl, Quaternion.each rfl rfl rfl rfl⟩

theorem HQ.phase_conjugate (s : Option θ) : Eq (phase (Option.map ε s)) (conj (phase s)) := (phase_ε s).1
theorem HQ.phase_square (s : Option θ) : Eqv (mul (phase s) (phase s)) (phase (Option.map ε s)) :=
  (phase_ε s).2.1
theorem HQ.phase_inverse (s : Option θ) : Eqv (mul (phase (Option.map ε s)) (phase s)) one := (phase_ε s).2.2
def HQ.phase_cubic (s : Option θ) : Eqv (mul (mul (phase s) (phase s)) (phase s)) one :=
  eqv_trans (mul_congr (phase_square s) (eqv_refl _)) (phase_inverse s)
def HQ.phase_unit : (s : Option θ) → QRat.Eqv (normSqScalar (phase s)) QRat.one := θ.phases rfl rfl rfl

def HQ.phase_sign : (s : Option θ) → (d : Pos) →
    Eq (ZInt.sign (ZInt.mul (phase s).x.num (ZInt.pos d))) s :=
  θ.phases (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

def HQ.phase_faithful (s t : Option θ) (h : Eqv (phase s) (phase t)) : Eq s t :=
  Eq.trans (Eq.symm (phase_sign s (phase t).x.den))
    (Eq.trans (congrArg ZInt.sign (h .x)) (phase_sign t (phase s).x.den))

-- Each block reserves one environment entry per position of the memory prime.
/-! ## Coordinate blocks -/
def HQExpr.blockOffset (block : Cycle) := PNat.mul block.index (PNat.ticks Primes.Memory.i.labels.length)
def HQExpr.varHQAt (w : PNat) : HQExpr := .varHQ w w.succ w.succ.succ w.succ.succ.succ
def HQExpr.quaternionVar (block : Cycle) := varHQAt (blockOffset block)
def HQExpr.complexVar (b : Cycle) := varC (blockOffset b) (blockOffset b).succ
def HQExpr.pureVar (block : Cycle) : HQExpr :=
  let x := blockOffset block
  .varPure x x.succ x.succ.succ
def HQ.square (q : HQ) := pow q (Cycle.index 2)
def HQExpr.square (q : HQExpr) := pow q (Cycle.index 2)

-- Place only the quaternions used by a certificate in its environment.
def HQ.coords (q : HQ) (tail : List QRat) := List.cons q.w (.cons q.x (.cons q.y (.cons q.z tail)))

def q₀ := HQExpr.quaternionVar []
def q₁ := HQExpr.quaternionVar 1
def q₂ := HQExpr.quaternionVar 2
def QRat.two := ofZInt (.pos (.xO .xH))
def HQ.two := sc QRat.two
def HQ.four := ofZInt (.pos pos4)
def HQExpr.zero := constZInt .zero
def HQExpr.two := constZInt (.pos (.xO .xH))
def HQExpr.four := constZInt (.pos HQ.pos4)
def HQExpr.positivePhase : HQExpr := .divPos (.constant (.mk (.negOp .one) .one .one .one)) (.xO .xH)

-- A doubling has two phases. The second reverses both products and changes
-- subtraction to addition. The conjugated term always reads the opposite phase.
def doubleMul {A : Type} (add sub mul : A → A → A) (star : A → A)
    (x y : θ → A) (s : θ) : A :=
  let prod (a b : A) := s.choose (mul a b) (mul b a)
  (s.choose sub add) (prod (x .τ) (y s)) (prod (star (y (ε s))) (x .π))

def phases {A : Type} (a b : A) (s : θ) : A := s.choose a b

def octAssoc {A : Type} (add sub mul : A → A → A) (star : A → A) (s : θ) (a b c d e f : A) :=
  let m := doubleMul add sub mul star
  let x := phases a b
  let y := phases c d
  let z := phases e f
  sub (m (m x y) z s) (m x (m y z) s)

def oct_assoc_l := octAssoc HQ.add HQ.sub HQ.mul HQ.conj .τ
def oct_assoc_r := octAssoc HQ.add HQ.sub HQ.mul HQ.conj .π
def oct_assoc_l_hq_ast := octAssoc HQExpr.add HQExpr.sub HQExpr.mul HQExpr.conj .τ
def oct_assoc_r_hq_ast := octAssoc HQExpr.add HQExpr.sub HQExpr.mul HQExpr.conj .π

-- Apply the same doubling twice to get the four quaternion coordinates.
def sedDefect {A : Type} (add sub mul : A → A → A) (star neg norm : A → A)
    (a b c d e f g h : A) :=
  let lift (op : A → A → A) (x y : θ → A) (s : θ) := op (x s) (y s)
  let conj (x : θ → A) := phases (star (x .τ)) (neg (x .π))
  let product := doubleMul (lift add) (lift sub) (doubleMul add sub mul star) conj
  let pair a b c d := phases (phases a b) (phases c d)
  let z := product (pair a b c d) (pair e f g h)
  let sq x y := add (norm x) (norm y)
  sub (add (add (sq (z .τ .τ) (z .τ .π)) (norm (z .π .τ))) (norm (z .π .π)))
    (mul (add (sq a b) (sq c d)) (add (sq e f) (sq g h)))

def sed_norm_diff := sedDefect HQ.add HQ.sub HQ.mul HQ.conj HQ.neg HQ.norm_sq
def sed_norm_diff_hq_ast := sedDefect HQExpr.add HQExpr.sub HQExpr.mul HQExpr.conj HQExpr.neg HQExpr.normSq

-- Keep the original left-associated dot product for the Lyapunov statement.
def dot4 (a b : HQ) : HQ :=
  .add (.add (.add (.mul (.re a) (.re b)) (.mul (.qx a) (.qx b)))
    (.mul (.qy a) (.qy b))) (.mul (.qz a) (.qz b))

def dot4_hq_ast (a b : HQExpr) : HQExpr :=
  .add (.add (.add (.mul (.re a) (.re b)) (.mul (.qx a) (.qx b)))
    (.mul (.qy a) (.qy b))) (.mul (.qz a) (.qz b))

def spin_act (q v : HQ) : HQ := .mul (.mul q v) (.conj q)
def spin_act_hq_ast (q v : HQExpr) : HQExpr := .mul (.mul q v) (.conj q)
def lyapunov_dV (q dq : HQ) : HQ := .mul .two (dot4 q dq)
def lyapunov_dV_hq_ast (q dq : HQExpr) : HQExpr := .mul .two (dot4_hq_ast q dq)
def lyap_fwd (q om : HQ) : HQ := lyapunov_dV q (.add (.mul (.neg (.divPos .four HQ.pos3)) q) (.mul om q))
def lyap_fwd_hq_ast (q om : HQExpr) : HQExpr :=
  lyapunov_dV_hq_ast q (.add (.mul (.neg (.divPos .four HQ.pos3)) q) (.mul om q))
def compass_disc (q : HQ) : HQ := .sub (.mul .four (.norm_sq q)) (.square (.mul .two (.re q)))
def compass_disc_hq_ast (q : HQExpr) : HQExpr := .sub (.mul .four (.normSq q)) (.square (.mul .two (.re q)))

def alternatingSum {A : Type} (add sub : A → A → A) (p : θ) (acc : A) (xs : List A) : A :=
  List.fold (fun _ a => a) (fun x _ next s a => next (ε s) (θ.choose s (add a x) (sub a x))) xs p acc

def alternatingTriple {A : Type} (add sub mul : A → A → A) (a b c : A) : A :=
  let t := fun x y z => mul (mul x y) z
  alternatingSum add sub .π (t a b c)
    (.cons (t a c b) (.cons (t b c a) (.cons (t b a c) (.cons (t c a b) (.cons (t c b a) .nil)))))

def alternatingQuad {A : Type} (add sub mul : A → A → A)
    (t : A → A → A → A) (a b c d : A) : A :=
  alternatingSum add sub .π (mul a (t b c d))
    (.cons (mul b (t a c d)) (.cons (mul c (t a b d)) (.cons (mul d (t a b c)) .nil)))

def s3_alt := alternatingTriple HQ.add HQ.sub HQ.mul
def s3_alt_hq_ast := alternatingTriple HQExpr.add HQExpr.sub HQExpr.mul
def s4_alt := alternatingQuad HQ.add HQ.sub HQ.mul s3_alt
def s4_alt_hq_ast := alternatingQuad HQExpr.add HQExpr.sub HQExpr.mul s3_alt_hq_ast

/-! ### Quaternion identities -/
-- Each certificate proves equality at the given coordinates. q₀, q₁, q₂
-- stand for x, y, z. The evaluated equation is the type of the result.
def HQ.env₁ (x : HQ) := envOf (coords x .nil)
def HQ.env₂ (x y : HQ) := envOf (coords x (coords y .nil))
def HQ.env₃ (x y z : HQ) := envOf (coords x (coords y (coords z .nil)))
def HQ.commutator (x y : HQ) := verify_refl_hq (env₂ x y)
    (.comm q₀ q₁) (.mul .two (.cross q₀ q₁)) rfl
def HQ.cross_defect (x y : HQ) := verify_refl_hq (env₂ x y)
    (.Δ q₀ q₁) (.mul .four (.normSq (.cross q₀ q₁))) rfl

-- In the 8D arrangement of pinch_8d_assoc_explode the right coordinate carries the entire associator.
def HQ.octonion_left (x y z : HQ) := verify_refl_hq (env₃ x y z)
    (oct_assoc_l_hq_ast q₀ .zero q₁ .zero .zero q₂) .zero rfl
def HQ.octonion_right (x y z : HQ) := verify_refl_hq (env₃ x y z)
    (oct_assoc_r_hq_ast q₀ .zero q₁ .zero .zero q₂) (.mul q₂ (.comm q₀ q₁)) rfl
def HQ.octonion_energy (x y z : HQ) := verify_refl_hq (env₃ x y z)
    (.add (.normSq (oct_assoc_l_hq_ast q₀ .zero q₁ .zero .zero q₂))
      (.normSq (oct_assoc_r_hq_ast q₀ .zero q₁ .zero .zero q₂)))
    (.mul (.Δ q₀ q₁) (.normSq q₂)) rfl

-- In the 16D arrangement of pinch_16d_norm_explode the norm defect is exactly −Δ.
def HQ.sedenion_defect (x y : HQ) := verify_refl_hq (env₂ x y)
    (sed_norm_diff_hq_ast q₀ .zero q₁ .zero .zero q₁ .zero (.neg q₀)) (.neg (.Δ q₀ q₁)) rfl
def HQ.plaquette_defect (x y : HQ) := verify_refl_hq (env₂ x y)
    (.sub (.mul (.normSq q₀) (.normSq q₁)) (.re (.plaquette q₀ q₁)))
    (.divPos (.Δ q₀ q₁) (.xO .xH)) rfl

-- The spin action separates into a scalar multiple and a commutator correction.
def HQ.spin_commutator (x y : HQ) := verify_refl_hq (env₂ x y)
    (spin_act_hq_ast q₀ q₁) (.add (.mul (.normSq q₀) q₁) (.mul (.comm q₀ q₁) (.conj q₀))) rfl

-- Only the real part of a left multiplier changes the squared norm to first order.
def HQ.lyapunov_dot (x y : HQ) := verify_refl_hq (env₂ x y)
    (lyapunov_dV_hq_ast q₀ q₁) (.mul .two (.dot q₀ q₁)) rfl
def HQ.lyapunov_product (x y : HQ) := verify_refl_hq (env₂ x y)
    (lyapunov_dV_hq_ast q₀ (.mul q₁ q₀)) (.mul .two (.mul (.re q₁) (.normSq q₀))) rfl

-- Averaging the identity and the half-turn about i recovers the plane used in the Hopf proof.
theorem HQ.hopf_projection (x : HQ) :
    Eqv (divPos (add x (spin_act .basisI x)) (.xO .xH)) x.complex :=
  have p := verify_refl_hq (env₁ x)
    (.divPos (.add q₀ (spin_act_hq_ast .basisI q₀)) (.xO .xH)) (.complexVar []) rfl
  Quaternion.each (p .w) (p .x) (p .y) (p .z)

-- FTN’s phase h = (−1 + i + j + k)/2 acts in three different ways below.
theorem HQ.phase_cubed (x : HQ) :
    Eqv (mul positivePhase (.mul positivePhase (.mul positivePhase x)))
      x :=
  have p := verify_refl_hq (env₁ x)
    (.mul .positivePhase (.mul .positivePhase (.mul .positivePhase q₀)))
    q₀ rfl
  Quaternion.each (p .w) (p .x) (p .y) (p .z)

-- Conjugating by the inverse phase gives the forward axis cycle ρ.
theorem HQ.phase_rotation (x : HQ) :
    Eqv (spin_act (conj positivePhase) x)
      x.rotate :=
  have p := verify_refl_hq (env₁ x)
    (spin_act_hq_ast (.conj .positivePhase) q₀) (.quat (.varR []) (.varR 3) (.varR 1) (.varR 2)) rfl
  Quaternion.each (p .w) (p .x) (p .y) (p .z)

-- The twelve-term compass evaluated at h retains exactly the scalar part.
def HQ.phase_projection (x : HQ) := verify_refl_hq (env₁ x)
    (.compass .positivePhase q₀) (.re q₀) rfl
def HQ.compass_formula (x y : HQ) := verify_refl_hq (env₂ x y)
    (.compass q₀ q₁) (.add (.mul (.normSq q₀) (.re q₁)) (.mul (.compassEig q₀) (.im q₁))) rfl
def HQ.compass_imaginary (x : HQ) := verify_refl_hq (env₁ x)
    (compass_disc_hq_ast q₀) (.mul .four (.normSq (.im q₀))) rfl
def HQ.compass_eigenvalue (x : HQ) := verify_refl_hq (env₁ x)
    (compass_disc_hq_ast q₀)
    (.mul (.constZInt (.pos pos3)) (.sub (.normSq q₀) (.compassEig q₀))) rfl

-- The signed volume of three imaginary parts measures the effect of interchanging two factors.
def HQ.swap_scalar (x y z : HQ) := verify_refl_hq (env₃ x y z)
    (.sub (.re (.mul (.mul q₁ q₀) q₂)) (.re (.mul (.mul q₀ q₁) q₂)))
    (.mul .two (.dot (.cross q₀ q₁) q₂)) rfl
def HQ.swap_compass (x y z : HQ) := verify_refl_hq (env₃ x y z)
    (.sub (.compassEig (.mul (.mul q₁ q₀) q₂)) (.compassEig (.mul (.mul q₀ q₁) q₂)))
    (.divPos (.mul (.constZInt (.pos (.xO pos4)))
      (.mul (.dot (.cross q₀ q₁) q₂) (.re (.mul (.add (.mul q₀ q₁) (.mul q₁ q₀)) q₂)))) pos3) rfl

/-! ## The four vertices -/
def K4.b := HQExpr.varR []
def K4.x := HQExpr.varR 1
def K4.y := HQExpr.varR 2
def K4.z := HQExpr.varR 3
def K4.w := HQExpr.varR i
def K4.nine := HQExpr.constZInt (ZInt.pos (Pos.xI HQ.pos4))
def K4.bound := HQExpr.divPos nine HQ.pos4
def K4.sum := HQExpr.add (HQExpr.add (HQExpr.add x y) z) w
def K4.squares := HQExpr.add (HQExpr.add (HQExpr.add (HQExpr.square x) (HQExpr.square y))
    (HQExpr.square z)) (HQExpr.square w)
def K4.edge (u v : HQExpr) : HQExpr := .square (.sub u v)
def K4.lap : HQExpr :=
  .add (.add (.add (.add (.add (edge x y) (edge x z))
    (edge x w)) (edge y z)) (edge y w)) (edge z w)

-- The phase puts the vertex sum in the scalar part and the differences in the
-- imaginary part. These identities hold before imposing the K₄ hypotheses.
def K4.phase := HQExpr.mul .positivePhase (.quat x y z w)
def K4.vars (x y z t : QRat) := envOf (.cons .zero (HQ.coords (.mk x y z t) .nil))

def K4.vertex_sum (x y z t : QRat) := verify_refl_hq (vars x y z t) (.neg sum) (.mul .two (.re phase)) rfl
def K4.vertex_squares (x y z t : QRat) := verify_refl_hq (vars x y z t) squares (.normSq phase) rfl
def K4.energy (x y z t : QRat) : HQ := lap.value (vars x y z t)
def K4.compass (x y z t : QRat) := verify_refl_hq (vars x y z t) lap (compass_disc_hq_ast phase) rfl
theorem HQ.ge_of_eqv {x y z : HQ} (h : Eqv x y) (hy : Ge y z) : Ge x z :=
  QRat.le_congr (QRat.eqv_refl _) (QRat.eqv_symm (h .w)) hy

def k4_1plus3_prime_above_9_4
    (_p_w _p_x _p_y _p_z q_w q_x q_y q_z _v_x _v_y _v_z beta f1 f2 f3 f4 vA vB wCut V g : QRat)
    (_unit : HQ.Eqv (.norm_sq (.mk q_w q_x q_y q_z)) .one)
    (h_eq_1 : HQ.Eqv (K4.sum.value (K4.vars f1 f2 f3 f4)) .zero)
    (h_eq_2 : HQ.Eqv (K4.squares.value (K4.vars f1 f2 f3 f4)) .one)
    (_a : QRat.Le .zero vA) (_b : QRat.Le .zero vB) (_c : QRat.Le .zero wCut)
    (_v : QRat.Le .zero V) (_g : QRat.Le .zero g)
    (h_ge_5 : HQ.Ge (.sc beta) (.divPos (.ofZInt (.pos (.xI HQ.pos4))) HQ.pos4)) :
    HQ.Ge (.mul (.sc beta) (K4.energy f1 f2 f3 f4)) (.ofZInt (.pos (.xI HQ.pos4))) :=
  have hs := HQ.eqv_trans (HQ.eqv_symm (K4.vertex_sum f1 f2 f3 f4)) (HQ.neg_congr h_eq_1)
  have hn := HQ.eqv_trans (HQ.eqv_symm (K4.vertex_squares f1 f2 f3 f4)) h_eq_2
  have disc := HQ.sub_congr (HQ.mul_congr (HQ.eqv_refl HQ.four) hn) (HQ.pow_congr hs (Cycle.index 2))
  have energy : HQ.Eqv (K4.energy f1 f2 f3 f4) HQ.four :=
    HQ.eqv_trans (K4.compass f1 f2 f3 f4) (HQ.eqv_trans disc (Quaternion.each rfl rfl rfl rfl))
  let vars := envOf (.cons beta .nil)
  HQ.ge_of_eqv (HQ.mul_congr (HQ.eqv_refl (.sc beta)) energy)
    (verify_sos_ge vars (.mul K4.b .four) K4.nine .nil True.intro
      (.cons (.hyp (.sub K4.b K4.bound)) .nil)
      ⟨@ge_from_hq_le vars K4.bound K4.b h_ge_5, True.intro⟩ .nil .nil
      (.cons ⟨.zero, .pos HQ.pos4, .xH, .nil⟩ .nil) rfl)

def k4_1plus3_prime_above_9_4_staged := Staged.mk (s := .zero) k4_1plus3_prime_above_9_4

def prime_norm_multiplicative (a b c d e f g h _i _j _k _l _x _y _z : QRat) :=
  verify_refl_hq (HQ.env₂ (.mk a b c d) (.mk e f g h))
    (.normSq (.mul q₀ q₁)) (.mul (.normSq q₀) (.normSq q₁)) rfl
def prime_norm_multiplicative_staged := Staged.mk (s := .zero) prime_norm_multiplicative

-- The three factors have squared norms 3, 5 and 7.
def HQ.P3 : HQ := .mk .one .one .one .zero
def HQ.P5 : HQ := .mk .two .one .zero .zero
def HQ.P7 : HQ := .mk .two .one .one .one

def ascending_worm_beats_swapped_compass_by_16
    (_a_w _a_x _a_y _a_z _b_w _b_x _b_y _b_z _c_w _c_x _c_y _c_z _v_x _v_y _v_z : QRat) :
    let W_asc := HQ.mul (.mul .P3 .P5) .P7
    let W_swp := HQ.mul (.mul .P5 .P3) .P7
    HQ.Eqv (.sub (.compass_eig W_swp) (.compass_eig W_asc))
      (.ofZInt (.pos (.xO (.xO HQ.pos4)))) :=
  HQ.eqv_trans (HQ.swap_compass .P3 .P5 .P7) (Quaternion.each rfl rfl rfl rfl)

def ascending_worm_beats_swapped_compass_by_16_staged := Staged.mk (s := .zero) ascending_worm_beats_swapped_compass_by_16

-- The three dimensions use one common list of scalar parameters.
def pinchLaw {P : HQ → QRat → QRat → QRat → QRat → HQ → Prop}
    (law : ∀ q i j k g r, P q i j k g r)
    (a b c d i j k g _x₁ _y₁ _x₂ _y₂ _x₃ _y₃ u v w z _t μ _x _y : QRat)
    (_g : QRat.Le .zero g) (_μ : QRat.Le .zero μ) :=
  law (.mk a b c d) i j k g (.mk u v w z)

def pinch_16d_norm_explode := pinchLaw fun _ _ _ _ _ _ => HQ.sedenion_defect .basisK .basisJ
def pinch_8d_assoc_explode := pinchLaw fun _ _ _ _ _ r => HQ.octonion_energy .basisI .basisJ r

def lyapunov_4d_exact_split := pinchLaw fun q i j k g _ =>
  let vars := envOf (HQ.coords q (.cons i (.cons j (.cons k (.cons g .nil)))))
  verify_refl_hq vars
    (lyapunov_dV_hq_ast q₀ (.add (.mul (.neg (.varR 7)) q₀) (.mul (.pureVar 1) q₀)))
    (.mul (.mul (.neg .two) (.varR 7)) (.normSq q₀)) rfl

def pinch_16d_norm_explode_staged := Staged.mk (s := .zero) pinch_16d_norm_explode
def pinch_8d_assoc_explode_staged := Staged.mk (s := .zero) pinch_8d_assoc_explode
def lyapunov_4d_exact_split_staged := Staged.mk (s := .zero) lyapunov_4d_exact_split

-- Both inequalities reduce to a positive multiple of a squared quaternion norm.
theorem HQ.scaled_norm_nonneg (q : HQ) (n d : Pos) :
    Ge (.mul (.rat (.pos n) d) (.norm_sq q)) .zero :=
  have hn : QRat.Le .zero (normSqScalar q) :=
    QRat.add_nonneg (QRat.add_nonneg (QRat.sq_nonneg q.w) (QRat.sq_nonneg q.x))
      (QRat.add_nonneg (QRat.sq_nonneg q.y) (QRat.sq_nonneg q.z))
  have h := QRat.mul_nonneg (QRat.rat_nonneg d (.pos n)) hn
  have hz := QRat.sq_nonneg QRat.zero
  QRat.add_nonneg (QRat.add_nonneg (QRat.add_nonneg h hz) hz) hz

-- A certificate sees six ordered blocks of memory i and three angular components.
def frameLaw {P : HQ → HQ → HQ → HQ → HQ → HQ → QRat → QRat → QRat → Prop}
    (law : ∀ a b c d q p x y z, P a b c d q p x y z)
    (a b c d e f g h i j k l m n o p q r s t u v w x ω₁ ω₂ ω₃ : QRat) :=
  law (.mk a b c d) (.mk e f g h) (.mk i j k l) (.mk m n o p) (.mk q r s t) (.mk u v w x) ω₁ ω₂ ω₃

def ftn2_compass_sos := frameLaw fun _ _ _ _ q _ _ _ _ =>
  HQ.ge_of_eqv (HQ.compass_imaginary q) (HQ.scaled_norm_nonneg (.im q) HQ.pos4 .xH)
def ftn2_s4_refolds := frameLaw fun a b c d _ _ _ _ _ =>
  let vars := envOf (HQ.coords a (HQ.coords b (HQ.coords c (HQ.coords d .nil))))
  verify_refl_hq vars (s4_alt_hq_ast q₀ q₁ q₂ (.quaternionVar 3)) .zero rfl

-- A spin acts multiplicatively up to its squared norm. Apply the same law
-- to the two multiplications in a second spin.
def HQ.spin_product (q x y : HQ) : Eqv (mul (spin_act q x) (spin_act q y))
    (mul (norm_sq q) (spin_act q (mul x y))) :=
  verify_refl_hq (env₃ q x y)
    (.mul (spin_act_hq_ast q₀ q₁) (spin_act_hq_ast q₀ q₂))
    (.mul (.normSq q₀) (spin_act_hq_ast q₀ (.mul q₁ q₂))) rfl

def HQ.spin_conj (q x : HQ) : Eqv (conj (spin_act q x)) (spin_act q (conj x)) :=
  verify_refl_hq (env₂ q x) (.conj (spin_act_hq_ast q₀ q₁)) (spin_act_hq_ast q₀ (.conj q₁)) rfl
def HQ.mul_assoc (a b c : HQ) : Eqv (mul (mul a b) c) (mul a (mul b c)) :=
  verify_refl_hq (env₃ a b c) (.mul (.mul q₀ q₁) q₂) (.mul q₀ (.mul q₁ q₂)) rfl

def ftn2_laver_self_dist := frameLaw fun q x y _ _ _ _ _ _ =>
  let n := HQ.norm_sq q
  HQ.eqv_trans (HQ.mul_congr (HQ.spin_product q x y) (HQ.spin_conj q x))
    (HQ.eqv_trans (HQ.mul_assoc n _ _)
      (HQ.eqv_trans (HQ.mul_congr (HQ.eqv_refl n) (HQ.spin_product q (.mul x y) (.conj x)))
        (HQ.eqv_symm (HQ.mul_assoc n n _))))

def ftn2_hopf_s1_fiber := frameLaw fun _ _ _ _ q p _ _ _ =>
  let vars := envOf (HQ.coords q (.cons p.w (.cons p.x .nil)))
  verify_refl_hq vars (spin_act_hq_ast (.mul q₀ (.complexVar 1)) .basisI)
    (.mul (.normSq (.complexVar 1)) (spin_act_hq_ast q₀ .basisI)) rfl

def ftn2_lyap_sink_sos := frameLaw fun _ _ _ _ q _ x y z =>
  let vars := envOf (HQ.coords q (.cons x (.cons y (.cons z .nil))))
  HQ.ge_of_eqv
    (verify_refl_hq vars (.neg (lyap_fwd_hq_ast q₀ (.pureVar 1)))
      (.mul (.re (.divPos (.constZInt (.pos (.xO HQ.pos4))) HQ.pos3)) (.normSq q₀)) rfl)
    (HQ.scaled_norm_nonneg q (.xO HQ.pos4) HQ.pos3)

def atFive {P : Prop} (p : P) := Staged.mk (s := (5 : Cycle).period) p
def ftn2_compass_sos_staged := atFive ftn2_compass_sos
def ftn2_s4_refolds_staged := atFive ftn2_s4_refolds
def ftn2_laver_self_dist_staged := atFive ftn2_laver_self_dist
def ftn2_hopf_s1_fiber_staged := atFive ftn2_hopf_s1_fiber
def ftn2_lyap_sink_sos_staged := atFive ftn2_lyap_sink_sos

def polarized_dn_completeness (P : Type) : Not0 (Not0 (N1.Sum P (Not0 P))) :=
  fun h => h (.inr (fun p => h (.inl p)))
def Staged.liftProof {s : Nat} {P : Prop} (p : Staged s P) : (N1.PropLift P : Type) := N1.PropLift.mk p.proof

def compass_pinch_witness :=
  N1.four prime_norm_multiplicative_staged.liftProof ascending_worm_beats_swapped_compass_by_16_staged.liftProof
    pinch_16d_norm_explode_staged.liftProof
    (N1.both pinch_8d_assoc_explode_staged.liftProof lyapunov_4d_exact_split_staged.liftProof)

def CompassPinch_U0 : Type := N1.statement compass_pinch_witness
def RussianDollStack_U4 := N1.Pair (Type 4) (N1.Pair (Type 3) (N1.Pair (Type 2) (Type 1)))
def ftn_russian_doll_u4 : RussianDollStack_U4 := ⟨Type 3, ⟨Type 2, ⟨Type 1, Type 0⟩⟩⟩
def ftn_theorem := N1.both compass_pinch_witness (N1.both polarized_dn_completeness ftn_russian_doll_u4)
def ftn_theorem_staged := N1.atStage 4 ftn_theorem

/-! ## Polarities and morphisms -/
def NPos (X : Polar) := X.1
def NNeg (X : Polar) := X.2.1
def NClash (X : Polar) : NPos X → NNeg X → N1.Empty := X.2.2

def signedPoint (P F : Type u) (reject : F → N1.Empty) (s : Option θ) : Polar :=
  let side (t : Option θ) := bySign t F F P
  let clash : (t : Option θ) → side t → side (Option.map ε t) → N1.Empty :=
    θ.phases (fun p _ => reject p) (fun _ r => reject r) (fun p _ => reject p)
  ⟨side s, ⟨side (Option.map ε s), clash s⟩⟩

def ofPolarity := signedPoint (N1.ULift N1.Unit) (N1.ULift N1.Empty) N1.ULift.down
def groundPoint := signedPoint N1.Unit N1.Empty id

def Morphism (X Y : (Polar : Type (u+1))) :=
  Sigma (NPos X → NPos Y) fun f =>
    Sigma (NNeg Y → NNeg X) fun g =>
      (p : NPos X) → (r : NNeg Y) → N1.Eq N1.Empty (NClash Y (f p) r) (NClash X p (g r))

def morphism {X Y : Polar} (f : NPos X → NPos Y) (g : NNeg Y → NNeg X) : Morphism X Y :=
  ⟨f, ⟨g, fun p r => N1.empty_elim _ (NClash Y (f p) r)⟩⟩
def DN (P : Type u) := Refutation (Refutation P)
def NTop := groundPoint (some .τ)
def NDual (X : Polar) : Polar := ⟨X.2.1, ⟨X.1, fun r p => X.2.2 p r⟩⟩

def NTensor (X Y : (Polar : Type (u+1))) : Polar :=
  ⟨N1.Pair (NPos X) (NPos Y), ⟨N1.Sum (NNeg X) (NNeg Y), fun p =>
    N1.Sum.cases (NClash X p.1) (NClash Y p.2)⟩⟩

def NId (X : Polar) : Morphism X X := ⟨id, ⟨id, fun _ _ => N1.Eq.refl⟩⟩

def NComp (X Y Z : Polar) (f : Morphism X Y) (g : Morphism Y Z) : Morphism X Z :=
  ⟨fun p => g.1 (f.1 p), ⟨fun r => f.2.1 (g.2.1 r),
    fun p r => N1.chain (g.2.2 (f.1 p) r) (f.2.2 p (g.2.1 r))⟩⟩

def NDualMap (X Y : Polar) (m : Morphism X Y) : Morphism (NDual Y) (NDual X) :=
  ⟨m.2.1, ⟨m.1, fun r p => N1.reverse (m.2.2 p r)⟩⟩

def Lift (X : (Polar : Type (u+1))) : Polar :=
  ⟨N1.Pair (Type u) (NPos X), ⟨N1.Pair (Type u) (NNeg X),
    fun p r => NClash X p.2 r.2⟩⟩

def StageLT := LT

def StageGuard (s t : Nat) (X : Polar) : Polar :=
  ⟨N1.Pair (StageLT s t) (NPos X), ⟨N1.Sum (Refutation (StageLT s t)) (NNeg X), fun p =>
    N1.Sum.cases (fun deny => deny p.1) (NClash X p.2)⟩⟩
def StageGuard_irreflexive (s : Nat) (gap : StageLT s s) := lt_ne gap N1.Eq.refl
def NZero := NDual NTop
def NPlus (X Y : Polar) := NDual (NTensor (NDual X) (NDual Y))

def Lift_commutes_dual (X : (Polar : Type (u+1))) :
    N1.Pair (N1.Eq _ (NPos (Lift (NDual X))) (NPos (NDual (Lift X))))
            (N1.Eq _ (NNeg (Lift (NDual X))) (NNeg (NDual (Lift X)))) :=
  ⟨N1.Eq.refl, N1.Eq.refl⟩
def Lift_commutes_dual_staged := N1.atStage 6 Lift_commutes_dual

def NBuild (X Y : Polar) (m : Morphism X Y) (stable : DN (NPos Y) → NPos Y)
    (h : DN (NPos X)) : NPos Y :=
  stable (fun deny => h (fun p => deny (m.1 p)))

def NKill (X Y : Polar) (m : Morphism X Y) (h : DN (NPos X)) := fun r => h (fun p => NClash Y (m.1 p) r)
def tau_of_not_pi : (b : θ) → Refutation (N1.Eq θ b .π) → N1.Eq θ b .τ :=
  θ.cases (fun _ => N1.Eq.refl) (fun deny => N1.empty_elim _ (deny N1.Eq.refl))

def unrefutable_u0_proves_pi01 (check : Nat → θ) (R : Type u)
    (refute : Sigma Nat (fun n => N1.Eq θ (check n) .π) → R)
    (deny : Refutation R) (n : Nat) : N1.Eq θ (check n) .τ :=
  tau_of_not_pi (check n) (fun h => deny (refute ⟨n, h⟩))
def unrefutable_u0_proves_pi01_staged := N1.atStage 6 unrefutable_u0_proves_pi01
def IsEmptyObj (X : Polar) := N1.Pair (Refutation (NPos X)) (Refutation (NNeg X))
def IsPosOnly (X : Polar) := Refutation (NNeg X)
def N1.Subsingleton (A : Type u) := (a b : A) → N1.Eq A a b
def IsSubSing (X : Polar) := N1.Pair (N1.Subsingleton (NPos X)) (N1.Subsingleton (NNeg X))

def NDual_involution (X : Polar) : N1.Eq Polar (NDual (NDual X)) X := N1.Eq.refl
def LiftHom {X Y : Polar} (f : Morphism X Y) : Morphism (Lift X) (Lift Y) :=
  morphism (fun p => ⟨p.1, f.1 p.2⟩) (fun r => ⟨r.1, f.2.1 r.2⟩)
def SameMap {X Y : Polar} (f g : Morphism X Y) :=
  N1.Pair ((x : NPos X) → N1.Eq _ (f.1 x) (g.1 x)) ((r : NNeg Y) → N1.Eq _ (f.2.1 r) (g.2.1 r))
def SameMap.refl {X Y : Polar} (f : Morphism X Y) : SameMap f f := ⟨fun _ => N1.Eq.refl, fun _ => N1.Eq.refl⟩
def N1.swap {P Q : Type u} (p : Pair P Q) : Pair Q P := ⟨p.2, p.1⟩
def NTop_terminal (X : Polar) : Morphism X NTop := morphism (fun _ => N1.Unit.tt) (N1.empty_elim _)
def NZero_initial (X : Polar) := NDualMap _ _ (NTop_terminal (NDual X))

def IsSubSing.top : IsSubSing NTop := ⟨Cycle.single (Cycle.single N1.Eq.refl), fun e _ => N1.empty_elim _ e⟩
def NTop_unique {X : Polar} (f : Morphism X NTop) : SameMap f (NTop_terminal X) :=
  ⟨fun x => IsSubSing.top.1 (f.1 x) N1.Unit.tt, fun e => N1.empty_elim _ e⟩
def NZero_unique {X : Polar} (f : Morphism NZero X) := N1.swap (NTop_unique (NDualMap _ _ f))
def NLeft (X Y : Polar) : Morphism (NTensor X Y) X := morphism N1.fst N1.Sum.inl
def NRight (X Y : Polar) : Morphism (NTensor X Y) Y := morphism N1.snd N1.Sum.inr
def NPair {Z X Y : Polar} (f : Morphism Z X) (g : Morphism Z Y) : Morphism Z (NTensor X Y) :=
  morphism (fun x => ⟨f.1 x, g.1 x⟩) (N1.Sum.cases f.2.1 g.2.1)

def NPair_beta {Z X Y : Polar} (f : Morphism Z X) (g : Morphism Z Y) :
    N1.Pair (SameMap (NComp _ _ _ (NPair f g) (NLeft X Y)) f)
            (SameMap (NComp _ _ _ (NPair f g) (NRight X Y)) g) :=
  ⟨SameMap.refl f, SameMap.refl g⟩

def N1.pair_ext {A B : Type u} (p q : N1.Pair A B) (h : N1.Eq A p.1 q.1) (k : N1.Eq B p.2 q.2) :
    N1.Eq (N1.Pair A B) p q := N1.PropLift.mk (congrArg2 Prod.mk h.2 k.2)

def NPair_unique {Z X Y : Polar} (h : Morphism Z (NTensor X Y)) (f : Morphism Z X) (g : Morphism Z Y)
    (l : SameMap (NComp _ _ _ h (NLeft X Y)) f)
    (r : SameMap (NComp _ _ _ h (NRight X Y)) g) : SameMap h (NPair f g) :=
  ⟨fun x => N1.pair_ext _ _ (l.1 x) (r.1 x), N1.Sum.cases l.2 r.2⟩

def NTensorMap {X Y A B : Polar} (f : Morphism X A) (g : Morphism Y B) :=
  NPair (NComp _ _ _ (NLeft X Y) f) (NComp _ _ _ (NRight X Y) g)
def NInl (X Y : Polar) := NDualMap _ _ (NLeft (NDual X) (NDual Y))
def NInr (X Y : Polar) := NDualMap _ _ (NRight (NDual X) (NDual Y))
def NCopair {Z X Y : Polar} (f : Morphism X Z) (g : Morphism Y Z) :=
  NDualMap _ _ (NPair (NDualMap _ _ f) (NDualMap _ _ g))

def NCopair_beta {Z X Y : Polar} (f : Morphism X Z) (g : Morphism Y Z) :
    N1.Pair (SameMap (NComp _ _ _ (NInl X Y) (NCopair f g)) f)
            (SameMap (NComp _ _ _ (NInr X Y) (NCopair f g)) g) :=
  ⟨SameMap.refl f, SameMap.refl g⟩

def NCopair_unique {Z X Y : Polar} (h : Morphism (NPlus X Y) Z) (f : Morphism X Z) (g : Morphism Y Z)
    (l : SameMap (NComp _ _ _ (NInl X Y) h) f)
    (r : SameMap (NComp _ _ _ (NInr X Y) h) g) : SameMap h (NCopair f g) :=
  N1.swap (NPair_unique (NDualMap _ _ h) (NDualMap _ _ f) (NDualMap _ _ g) (N1.swap l) (N1.swap r))

def IsPosOnly.top : IsPosOnly NTop := id
def IsPosOnly.tensor {X Y : Polar} (f : IsPosOnly X) (g : IsPosOnly Y) : IsPosOnly (NTensor X Y) := N1.Sum.cases f g
def IsEmptyObj.dual {X : Polar} (h : IsEmptyObj X) : IsEmptyObj (NDual X) := N1.swap h
def IsEmptyObj.tensor {X Y : Polar} (hx : IsEmptyObj X) (hy : IsEmptyObj Y) : IsEmptyObj (NTensor X Y) :=
  ⟨fun p => hx.1 p.1, N1.Sum.cases hx.2 hy.2⟩
def IsSubSing.dual {X : Polar} (h : IsSubSing X) : IsSubSing (NDual X) := N1.swap h
def NComp_unit_left {X Y : Polar} (f : Morphism X Y) : SameMap (NComp _ _ _ (NId X) f) f := SameMap.refl f
def NComp_unit_right {X Y : Polar} (f : Morphism X Y) : SameMap (NComp _ _ _ f (NId Y)) f := SameMap.refl f

def NComp_assoc {W X Y Z : Polar} (f : Morphism W X) (g : Morphism X Y) (h : Morphism Y Z) :
    SameMap (NComp _ _ _ (NComp _ _ _ f g) h) (NComp _ _ _ f (NComp _ _ _ g h)) := SameMap.refl _
def signLE (s t : Option θ) := N1.Sum (N1.Eq _ s (some .π)) (N1.Sum (N1.Eq _ s t) (N1.Eq _ t (some .τ)))
def signLE_reverse {s t : Option θ} : signLE s t → signLE (Option.map ε t) (Option.map ε s) :=
  N1.Sum.cases (fun h => .inr (.inr (N1.mapEq (Option.map ε) h)))
    (N1.Sum.cases (fun h => .inr (.inl (N1.reverse (N1.mapEq (Option.map ε) h))))
      (fun h => .inl (N1.mapEq (Option.map ε) h)))

def rejectPoint : N1.ULift N1.Empty → N1.Empty := N1.ULift.down

def PointMap (s t : Option θ) := Morphism (ofPolarity s) (ofPolarity t)
def pointUnit := N1.ULift.up N1.Unit.tt
def absurdPoint {A : Type u} (e : N1.ULift N1.Empty) : A := N1.empty_elim _ (rejectPoint e)

def pointLE : (s t : Option θ) → PointMap s t → signLE s t :=
  θ.phases
    (θ.phases (fun _ => .inr (.inl N1.Eq.refl)) (fun _ => .inr (.inr N1.Eq.refl))
      (fun m => absurdPoint (m.2.1 pointUnit)))
    (θ.phases (fun m => absurdPoint (m.1 pointUnit)) (fun _ => .inr (.inr N1.Eq.refl))
      (fun m => absurdPoint (m.1 pointUnit)))
    (fun _ _ => .inl N1.Eq.refl)

def realizeLE (s t : Option θ) : signLE s t → PointMap s t :=
  N1.Sum.cases
    (fun e => N1.eq_ind _ (some θ.π) (fun a _ => PointMap a t)
      (morphism absurdPoint (fun _ => pointUnit)) s (N1.reverse e))
    (N1.Sum.cases (fun e => N1.eq_ind _ s (fun a _ => PointMap s a) (NId _) t e)
      (fun e => N1.eq_ind _ (some θ.τ) (fun a _ => PointMap s a)
        (morphism (fun _ => pointUnit) absurdPoint) t (N1.reverse e)))

def point_morphism (s t : Option θ) : Equivalent (PointMap s t) (signLE s t) := ⟨pointLE s t, realizeLE s t⟩
def tau_ne_pi (h : N1.Eq θ .τ .π) : N1.Empty :=
  N1.eq_ind θ .τ (fun s _ => s.choose N1.Unit N1.Empty) N1.Unit.tt .π h
def epsilon_no_fix : (s : θ) → Refutation (N1.Eq θ s (ε s)) := θ.cases tau_ne_pi (fun h => tau_ne_pi (N1.reverse h))
def NTwo := NPlus NTop NTop
def leftPoint : NPos NTwo := N1.Sum.inl N1.Unit.tt
def rightPoint : NPos NTwo := N1.Sum.inr N1.Unit.tt
def pointBit (p : NPos NTwo) : θ := p.1
def Nswap2 : Morphism NTwo NTwo := morphism (fun p => (ε (pointBit p)).choose leftPoint rightPoint) id

def points_distinct (h : N1.Eq (NPos NTwo) leftPoint rightPoint) := tau_ne_pi (N1.mapEq pointBit h)

/-! ## Irreducibility of the generators -/
def N_generators_irreducible :=
  let moved : Refutation (N1.Eq _ (Nswap2.1 leftPoint) leftPoint) := fun h => points_distinct (N1.reverse h)
  let twice : N1.Eq _ ((NComp _ _ _ Nswap2 Nswap2).1 leftPoint) leftPoint := N1.Eq.refl
  let separated (h : IsSubSing (Lift NTop)) : N1.Empty :=
    let a : NPos (Lift NTop) := ⟨N1.Unit, N1.Unit.tt⟩
    N1.eq_ind _ a (fun p _ => p.1) N1.Unit.tt _ (h.1 a ⟨N1.Empty, N1.Unit.tt⟩)
  let guarded (s : Nat) :=
    let X := StageGuard s (Nat.succ s) NTop
    let p : NPos X := ⟨⟨0, N1.Eq.refl⟩, N1.Unit.tt⟩
    Prod.mk (fun h : IsEmptyObj X => h.1 p)
      (fun m : Morphism X (StageGuard s s NTop) => StageGuard_irreflexive s (m.1 p).1)
  Prod.mk (fun h : IsEmptyObj NTop => h.1 N1.Unit.tt)
    (Prod.mk (fun h : IsPosOnly NZero => h N1.Unit.tt)
      (Prod.mk (fun h : IsSubSing NTwo => points_distinct (h.1 leftPoint rightPoint))
        (Prod.mk (Prod.mk moved twice) (Prod.mk separated guarded))))

def N_generators_irreducible_staged := N1.atStage 6 N_generators_irreducible

/-! ## Reflection across stages -/
def N_U : (Polar : Type (nu_u + 2)) := ⟨Type nu_u, ⟨Refutation (Type nu_u), fun A nA => nA A⟩⟩

-- A positive gap is exactly the evidence needed to move a result forward.
def Staged.reflect {s t : Nat} {P : Sort u} (_ : StageLT s t) (p : Staged s P) : Staged t P := mk p.proof

def asLater {s t : Nat} : StageLT s t → LE (Nat.succ s) t
  | ⟨g, h⟩ => ⟨g, N1.chain (add_succ_r g s) h⟩
def Binding {s : Nat} {P : Type u} (t : Nat) (p : Staged s P) :=
  Sigma (StageLT s t) fun later => N1.Eq P (Staged.reflect later p).proof p.proof

def binding_exact {s : Nat} {P : Type u} (t : Nat) (p : Staged s P) :
    Equivalent (Binding t p) (StageLT s t) :=
  ⟨N1.fst, fun gap => ⟨gap, N1.Eq.refl⟩⟩

def testify {s t : Nat} {P : Type i} (gap : StageLT s t) (p : Staged s P) :
    N1.Pair (StageLT s t) (Staged t P) :=
  ⟨gap, Staged.reflect gap p⟩

-- Stage 6 lifts each stage-5 proposition along the same strict gap.
def Staged.next {s : Nat} {P : Sort u} (p : Staged s P) : Staged s.succ P := reflect ⟨0, N1.Eq.refl⟩ p

def reflectHQ {P : Prop} (p : Staged 5 P) := Staged.next (N1.atStage 5 p.liftProof)
def ftn1_root := (Staged.reflect (t := 6) ⟨1, N1.Eq.refl⟩ ftn_theorem_staged).proof

def hq_compass := (reflectHQ ftn2_compass_sos_staged).proof
def hq_s4 := (reflectHQ ftn2_s4_refolds_staged).proof
def hq_laver := (reflectHQ ftn2_laver_self_dist_staged).proof
def hq_hopf := (reflectHQ ftn2_hopf_s1_fiber_staged).proof
def hq_sink := (reflectHQ ftn2_lyap_sink_sos_staged).proof

def hq_bundle :=
  N1.four k4_1plus3_prime_above_9_4_staged.liftProof hq_compass hq_s4
    (N1.both hq_laver (N1.both hq_hopf hq_sink))

def HQ_V2_Bundle : Type := N1.statement hq_bundle
def ftn_v2_stage6_core : N1.Pair (N1.PropWitness ftn_theorem : Type) (N1.Pair HQ_V2_Bundle (Polar : Type 2)) :=
  ⟨N1.PropWitness.witness, hq_bundle, N_U⟩
def ftn_v2_stage6_core_staged := N1.atStage 6 ftn_v2_stage6_core

-- --- STAGE 7: Culminating Synthesis (`ftn_v2_theorem`) ---

def ref_stage6 := (Staged.next ftn_v2_stage6_core_staged).proof

def polarClosure (X : Polar) (p : NPos X) :
    N1.Pair (Refutation (Morphism X (NDual X))) (Morphism (NDual X) X) :=
  ⟨fun m => NClash X p (N1.fst m p), morphism (fun _ => p) (fun _ => p)⟩

def ftn_v2_theorem := N1.both (N1.witness ftn_v2_stage6_core) (polarClosure NTop N1.Unit.tt)
def ftn_v2_consistent := ftn_v2_theorem.2.1
def ftn_v2_explosion := ftn_v2_theorem.2.2
def ftn_v2_theorem_staged := N1.atStage 7 ftn_v2_theorem
def reflect6 {P : Type u} (proof : Staged 6 P) : Staged 8 P := Staged.reflect ⟨1, N1.Eq.refl⟩ proof
def irreducible_staged := reflect6 N_generators_irreducible_staged
def irreducible := Staged.proof irreducible_staged
def closure := (Staged.next ftn_v2_theorem_staged).proof
def elevator := (reflect6 Lift_commutes_dual_staged).proof

def pi01_staged := reflect6 unrefutable_u0_proves_pi01_staged
def pi01 := Staged.proof pi01_staged

def scaffold_witnesses :=
  N1.four (N1.witness N_generators_irreducible) (N1.witness ftn_v2_theorem)
    (N1.witness Lift_commutes_dual) (N1.witness unrefutable_u0_proves_pi01)

def LiftMap : Type (u+1) :=
  (X : (Polar : Type (u+1))) → N1.Pair (NPos X → NPos (Lift X)) (NNeg X → NNeg (Lift X))
def lift_witnesses : LiftMap := fun X => ⟨fun p => ⟨NPos X, p⟩, fun r => ⟨NPos X, r⟩⟩
def downward_refutation_collapse (X : Polar) (deny : Refutation (NNeg (Lift X))) : Refutation (NNeg X) :=
  fun r => deny ((lift_witnesses X).2 r)
def downward_pi01_collapse : (b : θ) → DN (N1.ULift (N1.Eq θ b .τ)) → N1.Eq θ b .τ :=
  θ.cases (fun _ => N1.Eq.refl) (fun h => N1.empty_elim _ (h (fun e => tau_ne_pi (N1.reverse e.down))))

/-! ## Diagonal arguments -/
def Covers {A : Type u} {B : Type v} (R : B → B → Type w) (f : A → A → B) :=
  (g : A → B) → Sigma A (fun a => (x : A) → R (f a x) (g x))

def diagonal {A : Type u} {B : Type v} (R : B → B → Type w) (f : A → A → B)
    (cover : Covers R f) (step : B → B) : Sigma B (fun b => R b (step b)) :=
  let ⟨a, h⟩ := cover (fun x => step (f x x))
  ⟨f a a, h a⟩

def lawvere_fixed_point_pointwise (A : Type u) (B : Type v) (f : A → A → B)
    (cover : Covers (N1.Eq B) f) (step : B → B) : Sigma B (fun b => N1.Eq B (step b) b) :=
  let ⟨b, h⟩ := diagonal (N1.Eq B) f cover step
  ⟨b, N1.reverse h⟩

def lawvere_fixed_point (A : Type u) (B : Type v) (f : A → A → B)
    (surj : (g : A → B) → Sigma A (fun a => N1.Eq (A → B) (f a) g)) :=
  lawvere_fixed_point_pointwise A B f (fun g =>
    let ⟨a, h⟩ := surj g
    ⟨a, fun x => N1.mapEq (fun (k : A → B) => k x) h⟩)

def russell_no_naive_comprehension (A : Type u) (mem : A → A → Type v)
    (cover : Covers Equivalent mem) : N1.Empty :=
  let ⟨P, reject, accept⟩ := diagonal Equivalent mem cover Refutation
  let deny : Refutation P := fun p => reject p p
  deny (accept deny)

def no_point_surjection {A : Type u} {B : Type v} (f : A → A → B)
    (step : B → B) (free : (b : B) → Refutation (N1.Eq B b (step b))) :
    Refutation (Covers (N1.Eq B) f) :=
  fun cover => let ⟨b, h⟩ := diagonal (N1.Eq B) f cover step
               free b h

def polarity_escape (A : Type u) (f : A → A → θ) := no_point_surjection f ε epsilon_no_fix
def Truth : Polar := ofPolarity (some .τ)
def ZeroObj : Polar := NDual Truth
def Closure : Type u :=
  N1.Pair (Refutation (Morphism Truth ZeroObj : Type u)) (Morphism ZeroObj Truth : Type u)
def all_universe_closure : Closure := polarClosure Truth (N1.ULift.up N1.Unit.tt)
def zero_ne_truth (h : N1.Eq Polar ZeroObj Truth) : N1.Empty :=
  all_universe_closure.1 (N1.eq_ind Polar ZeroObj (fun X _ => Morphism X ZeroObj) (NId ZeroObj) Truth h)

def Collapse : Type (u+1) :=
  Prod (Cycle.State 1 : Type (u+1)) ((check : Nat → θ) →
    DN (N1.ULift ((n : Nat) → N1.Eq θ (check n) .τ) : Type u) →
    (n : Nat) → N1.Eq θ (check n) .τ)

def pi01_collapse : Collapse :=
  ⟨PUnit.unit, fun check h n => downward_pi01_collapse (check n)
    (fun deny => h (fun all => deny ⟨all.1, all.2 n⟩))⟩

def strict_stage_irreflexive : (s : Nat) → Not0 (LT s s) := StageGuard_irreflexive
def Irreducibility_witness :=
  N1.both (N1.witness N_generators_irreducible) (N1.both strict_stage_irreflexive prime_non_degeneracy)
def Irreducibility : Type := N1.statement Irreducibility_witness

def Decomposition : Type (nu_u+1) :=
  N1.Pair PrimeArithmetic (N1.Pair PolynomialReflection (N1.Pair (N1.PropWitness ftn_v2_theorem : Type)
    (N1.Pair (Refutation (N1.Eq (Polar : Type (nu_u+1)) ZeroObj Truth)) (Closure : Type nu_u))))

def Decomposition_witness : Decomposition :=
  ⟨PrimeArithmetic_witness, PolynomialReflection_witness, N1.PropWitness.witness,
    zero_ne_truth, all_universe_closure⟩

def PhaseDichotomy_witness :=
  N1.four finite_no_self_succ add_cancel_l hilbert_hotel_iso disprove_cardinal_cancellation
def PhaseDichotomy : Type 1 := N1.statement PhaseDichotomy_witness

def VerticalFrontier : Type (nu_u+1) :=
  N1.Pair (LiftMap : Type (nu_u+1)) (N1.Pair (Collapse : Type (nu_u+1))
    (N1.Pair ((X : (Polar : Type (nu_u+1))) → Refutation (NNeg (Lift X)) → Refutation (NNeg X))
      (N1.Pair ((A : Type nu_u) → (f : A → A → θ) → Refutation (Covers (N1.Eq θ) f))
        ((s : Nat) → Not0 (LT s s)))))

def VerticalFrontier_witness : VerticalFrontier :=
  ⟨lift_witnesses, pi01_collapse, downward_refutation_collapse, polarity_escape, strict_stage_irreflexive⟩

def ftn_v2_4pillar_theorem : N1.Pair Irreducibility (N1.Pair (Decomposition : Type (u+1))
    (N1.Pair PhaseDichotomy (VerticalFrontier : Type (u+1)))) :=
  ⟨Irreducibility_witness, Decomposition_witness, PhaseDichotomy_witness, VerticalFrontier_witness⟩
def ftn_v2_4pillar_theorem_staged := N1.atStage 8 ftn_v2_4pillar_theorem
def laterPillars (t : Nat) (gap : StageLT 8 t) := testify gap ftn_v2_4pillar_theorem_staged
def recoverPillars (t : Nat) (gap : StageLT 8 t) :
    Eq (laterPillars t gap).2.proof ftn_v2_4pillar_theorem := Eq.refl _

/-! ## Stage laws -/
def Stages.Judgment (A : Type) := Nat → N1.Sum A Nat → Type
def Stages.Safe (H : A → Type) (D : Judgment A) (s : Nat) := (a : A) → Not0 (H a) → Not0 (D s (.inl a))
def Stages.Truth (H : A → Type) (D : Judgment A) : N1.Sum A Nat → Type := N1.Sum.cases H (Safe H D)
def Stages.Derives {A : Type} (H : A → Type) (t : Nat) : N1.Sum A Nat → Type :=
  N1.Sum.cases H (fun s => LT s t)
def Stages.Included (D V : Judgment A) := (t : Nat) → (c : N1.Sum A Nat) → D t c → V t c
def Stages.Same (D V : Judgment A) := N1.Pair (Included D V) (Included V D)
def Stages.Sound (H : A → Type) (D : Judgment A) := Included D (fun _ => Truth H D)
def Stages.Persistent (D : Judgment A) := (s t : Nat) → LE s t → (c : N1.Sum A Nat) → D s c → D t c
def Stages.NoSelf (D : Judgment A) := (s : Nat) → Not0 (D s (.inr s))
def Stages.Admissible (H : A → Type) (D : Judgment A) :=
  N1.Pair (Sound H D) (N1.Pair (Persistent D) (NoSelf D))
def Stages.Maximal (H : A → Type) (D : Judgment A) :=
  N1.Pair (Admissible H D) ((V : Judgment A) → Admissible H V → Included D V → Included V D)
def Stages.Complete (H : A → Type) (D : Judgment A) :=
  (c : N1.Sum A Nat) → Truth H D c → Sigma Nat (fun t => D t c)
def Stages.Stable (D : Judgment A) := (s t : Nat) → (a : A) → D s (.inl a) → D t (.inl a)

def Stages.Grows (D : Judgment A) :=
  (s : Nat) → Sigma (N1.Sum A Nat) (fun c => N1.Pair (D (Nat.succ s) c) (Not0 (D s c)))
def Stages.Requirements (H : A → Type) (D : Judgment A) :=
  N1.Pair (Admissible H D) (N1.Pair (Complete H D) (N1.Pair (Stable D) (Grows D)))
def Stages.safe {H : A → Type} {D : Judgment A} (h : Sound H D) (s : Nat) : Safe H D s := fun a f p => f (h s (.inl a) p)
def Stages.noEarly {D : Judgment A} (p : Persistent D) (n : NoSelf D) (s t : Nat) (d : D t (.inr s)) : LT s t :=
  let deny (l : LE t s) := N1.empty_elim (LT s t) (n s (p t s l _ d))
  (natCompare s t).fold id (fun e => deny ⟨0, N1.reverse e⟩) (fun l => deny ⟨l.1.succ, l.2⟩)

def Stages.upperBound {H : A → Type} {D : Judgment A} (h : Admissible H D) : Included D (Derives H) :=
  fun t => N1.Sum.cases (fun a => h.1 t (.inl a)) (fun s => noEarly h.2.1 h.2.2 s t)

-- A fresh judgment at k+1 cannot be stable, and every earlier clock is already present.
def Stages.clock {D : Judgment A} (p : Persistent D) (n : NoSelf D) (b : Stable D) (g : Grows D)
    (s t : Nat) : Equivalent (D t (.inr s)) (LT s t) :=
  let next := strong_ind (fun k => D (Nat.succ k) (.inr k)) fun k ih =>
    let ⟨c, now, fresh⟩ := g k
    N1.Sum.cases (P := fun x => D k.succ x → Not0 (D k x) → D k.succ (.inr k))
      (fun a d f => N1.empty_elim _ (f (b _ k a d)))
      (fun r d f => (split_le r k (lt_succ_le r k (noEarly p n r _ d))).fold
        (fun e => N1.eq_ind Nat r (fun j _ => D k.succ (.inr j)) d k e)
        (fun l => N1.empty_elim _ (f (p _ k (asLater l) _ (ih r l))))) c now fresh
  ⟨noEarly p n s t, fun l => p _ t (asLater l) _ (next s)⟩

def Stages.characterize {H : A → Type} {D : Judgment A} (h : Requirements H D) : Same D (Derives H) :=
  let ⟨adm, complete, stable, grows⟩ := h
  ⟨upperBound adm, fun t => N1.Sum.cases
    (fun x e => let ⟨s, d⟩ := complete (.inl x) e
                stable s t x d)
    (fun s => (clock adm.2.1 adm.2.2 stable grows s t).2)⟩

def Stages.meets {H : A → Type} {D : Judgment A} (h : Same D (Derives H)) : Requirements H D :=
  let ⟨read, write⟩ := h
  let sound : Sound H D := fun t =>
    N1.Sum.cases (fun a => read t (.inl a)) (fun s _ a f d => f (read s (.inl a) d))
  let stable : Stable D := fun s t a d => write t (.inl a) (read s (.inl a) d)

  let persist : Persistent D := fun s t ⟨j, hj⟩ =>
    N1.Sum.cases (stable s t) fun r d =>
      let ⟨i, hi⟩ := read s (.inr r) d
      write t (.inr r) ⟨add j i, N1.chain (N1.mapEq Nat.succ (add_assoc j i r))
        (N1.chain (N1.reverse (add_succ_r j (add i r))) (N1.chain (N1.mapEq (add j) hi) hj))⟩
  let deny : NoSelf D := fun s d => StageGuard_irreflexive s (read s (.inr s) d)
  let next := fun s => write (Nat.succ s) (.inr s) ⟨0, N1.Eq.refl⟩
  let complete : Complete H D :=
    N1.Sum.cases (fun a e => ⟨0, write 0 (.inl a) e⟩) (fun s _ => ⟨Nat.succ s, next s⟩)
  ⟨⟨sound, persist, deny⟩, complete, stable, fun s => ⟨.inr s, next s, deny s⟩⟩
def Stages.realized (H : A → Type) : Requirements H (Derives H) := meets ⟨fun _ _ => id, fun _ _ => id⟩

def Stages.maximalIff {H : A → Type} {D : Judgment A} : Equivalent (Maximal H D) (Requirements H D) :=
  ⟨fun m =>
    let lo := upperBound m.1
    meets ⟨lo, m.2 (Derives H) (realized H).1 lo⟩,
   fun h => ⟨h.1, fun _ a _ t c d => (characterize h).2 t c (upperBound a t c d)⟩⟩

def Stages.agreement {H : A → Type} {D V : Judgment A} (d : Maximal H D) (v : Maximal H V) : Same D V :=
  let x := characterize (maximalIff.1 d)
  let y := characterize (maximalIff.1 v)
  ⟨fun t c p => y.2 t c (x.1 t c p), fun t c p => x.2 t c (y.1 t c p)⟩

def Stages.Previous (D : Judgment A) (a : A) : Nat → Type
  | .zero => N1.Empty
  | .succ k => D k (.inl a)
def Stages.Step (H : A → Type) (D : Judgment A) (t : Nat) : N1.Sum A Nat → Type :=
  N1.Sum.cases (fun a => N1.Sum (H a) (Previous D a t)) (fun s => N1.Pair (LT s t) (Safe H D s))

def Stages.reference (H : A → Type) : Same (Derives H) (Step H (Derives H)) :=
  ⟨fun _ => N1.Sum.cases (fun _ => N1.Sum.inl) (fun _ l => ⟨l, fun _ f => f⟩),
   fun t => N1.Sum.cases
    (fun a => N1.Sum.cases id (N1.nat_ind (fun k => Previous (Derives H) a k → H a) t
      (N1.empty_elim _) (fun _ _ => id)))
    (fun _ q => q.1)⟩

def Stages.verifier {H : A → Type} {D V : Judgment A} (rule : Same D (Step H D)) (publicProof : Same V D) : Same V (Derives H) :=
  let read (a : A) (t : Nat) := N1.nat_ind (fun k => D k (.inl a) → H a) t
    (fun d => (rule.1 0 (.inl a) d).fold id (N1.empty_elim _))
    (fun k ih d => (rule.1 (Nat.succ k) (.inl a) d).fold id ih)
  ⟨fun t => N1.Sum.cases
    (fun a d => read a t (publicProof.1 t (.inl a) d))
    (fun s d => N1.fst (rule.1 t (.inr s) (publicProof.1 t (.inr s) d))),
   fun t =>
    let write := fun c d => publicProof.2 t c (rule.2 t c d)
    N1.Sum.cases (fun a d => write (.inl a) (.inl d))
      (fun s d => write (.inr s) ⟨d, fun a f p => f (read a s p)⟩)⟩

def stage_laws :=
  N1.four (@Stages.realized) (@Stages.clock) (@Stages.maximalIff)
    (N1.both (@Stages.agreement) (N1.both (@Stages.reference) (@Stages.verifier)))

def position_laws :=
  let U := Type _
  N1.four (polarity_basis : (P : θ → U) → _) epsilon_twice epsilon_no_fix
    (N1.both position_period (N1.both (point_morphism : (s t : Option θ) → (_ : U)) (@signLE_reverse)))

def phase_laws :=
  let lift {P : Prop} (h : P) : (N1.PropLift P : Type) := N1.PropLift.mk h
  N1.four (lift HQ.phase_faithful) (lift HQ.phase_conjugate) (lift HQ.phase_square)
    (N1.both (lift HQ.phase_cubic) (lift HQ.phase_unit))

-- Pair laws about objects in the same universe.
def N1.bothSameLevel {A B : Type u} : A → B → Pair A B := both

def polarized_maps :=
  N1.bothSameLevel NDual_involution (N1.bothSameLevel (@NComp_unit_left) (N1.bothSameLevel (@NComp_unit_right)
    (N1.bothSameLevel (@NComp_assoc) (N1.bothSameLevel (@NPair_beta) (N1.bothSameLevel (@NPair_unique)
      (N1.bothSameLevel (@NCopair_beta) (@NCopair_unique)))))))

def generator_laws :=
  N1.four irreducible (@NTop_unique) (@NZero_unique)
    (N1.bothSameLevel (@IsEmptyObj.dual) (N1.bothSameLevel (@IsEmptyObj.tensor)
      (N1.bothSameLevel (@IsPosOnly.tensor) (@IsSubSing.dual))))

def counting_laws :=
  N1.four nno_universal natCompare natSign_reverse
    (N1.both finite_no_embedding (N1.both finite_no_hotel hilbert_hotel_iso))

def diagonal_laws :=
  let U := Type _
  let V := Type _
  N1.four (lawvere_fixed_point_pointwise : (A : U) → (B : V) → _)
    (lawvere_fixed_point : (A : U) → (B : V) → _)
    (russell_no_naive_comprehension : (A : U) → (mem : A → A → V) → _)
    (N1.both (@no_point_surjection : {_A : U} → {_B : V} → _) (polarity_escape : (A : U) → _))

-- Specialize the two sides of the diagonal laws to the same universe as the other laws.
/-! ## The foundation theorem -/
def FTN :=
  let Laws := Type _
  let U : Laws := Type _
  N1.both (ftn_v2_4pillar_theorem : (_ : Laws))
    (N1.both (N1.both ftn1_root (N1.both ref_stage6 closure))
      (N1.both (N1.both (position_laws : (_ : Laws)) phase_laws)
        (N1.both (N1.bothSameLevel (generator_laws : (_ : Laws)) polarized_maps)
          (N1.both (counting_laws : (_ : Laws)) (N1.both (diagonal_laws : N1.Pair ((A B : U) → _) _)
            (N1.both stage_laws (@binding_exact : {_s : Nat} → {_P : U} → _)))))))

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
