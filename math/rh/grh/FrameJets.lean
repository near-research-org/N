import grh.ValuedJets

/-! Commuting differential symbols act on ordinary Taylor coefficients.
Arbitrary row frames act on products of determinants through their determinants. -/
set_option autoImplicit false
namespace RH.GRH.FrameJets

open Lean.Grind Kernel.Operators Kernel.Ledger JetDivisibility Std
attribute [local instance] Semiring.natCast Ring.intCast
universe u
variable {R : Type u} [CommRing R]

/-- A monomial is a derivative word modulo permutation of commuting variables. -/
def wordSetoid : Setoid Word := ⟨List.Perm,⟨List.Perm.refl,fun h => h.symm,fun h k => h.trans k⟩⟩
abbrev Monomial := Quotient wordSetoid

def monomial (w : Word) : Monomial := Quotient.mk wordSetoid w

private def combine (u v : Monomial) : Monomial :=
  Quotient.liftOn₂ u v (fun a b => monomial (a++b))
    (fun _ _ _ _ h k => Quotient.sound (List.Perm.append h k))

private theorem combine_assoc (u v w : Monomial) : combine (combine u v) w=combine u (combine v w) := by
  induction u,v using Quotient.inductionOn₂ with
  | _ a b =>
    induction w using Quotient.inductionOn with
    | _ c => exact congrArg monomial (List.append_assoc a b c)

private theorem combine_comm (u v : Monomial) : combine u v=combine v u := by
  induction u,v using Quotient.inductionOn₂ with
  | _ a b => exact Quotient.sound (List.perm_append_comm (l₁:=a) (l₂:=b))

private theorem combine_nil (u : Monomial) : combine (monomial []) u=u := by
  induction u using Quotient.inductionOn with | _ w => rfl

/-- Finite sums of monomial coefficients, represented by their action on
all test functions. This permits coefficient pairing before any specialization
of the differential variables. -/
inductive FinitePairing (R : Type u) [CommRing R] : ((Monomial → R) → R) → Prop
  | zero : FinitePairing R (fun _ => 0)
  | term (a : R) (x : Monomial) : FinitePairing R (fun f => a*f x)
  | add {p q} : FinitePairing R p → FinitePairing R q → FinitePairing R (fun f => p f+q f)

@[ext] structure DifferentialPolynomial (R : Type u) [CommRing R] where
  read : (Monomial → R) → R
  finite : FinitePairing R read

namespace DifferentialPolynomial
abbrev P (R : Type u) [CommRing R] := DifferentialPolynomial R

def term (a : R) (x : Monomial) : P R := ⟨fun f => a*f x,.term a x⟩

def constant (a : R) : P R := term a (monomial [])
def variableSymbol (i : Nat) : DifferentialPolynomial R := term 1 (monomial [i])

def plus (p q : P R) : P R := ⟨fun f => p.read f+q.read f,.add p.finite q.finite⟩

private theorem finite_scale {g : (Monomial → R) → R} (h : FinitePairing R g) (a : R) :
    FinitePairing R (fun f => a*g f) := by
  induction h with
  | zero => simpa only [Semiring.mul_zero] using (FinitePairing.zero (R:=R))
  | term b x => simpa only [Semiring.mul_assoc] using (FinitePairing.term (a*b) x)
  | add _ _ h k => simpa only [Semiring.left_distrib] using (FinitePairing.add h k)

def scale (a : R) (p : P R) : P R := ⟨fun f => a*p.read f,finite_scale p.finite a⟩

private theorem finite_shift {g : (Monomial → R) → R} (h : FinitePairing R g) (a : Monomial) :
    FinitePairing R (fun f => g (fun u => f (combine a u))) := by
  induction h with
  | zero => exact .zero
  | term c u => exact .term c _
  | add _ _ hf hg => exact .add hf hg

private theorem finite_product {g : (Monomial → R) → R} (h : FinitePairing R g) (q : P R) :
    FinitePairing R (fun f => g (fun x => q.read (fun y => f (combine x y)))) := by
  induction h with
  | zero => exact .zero
  | term a x => exact finite_scale (finite_shift q.finite x) a
  | add _ _ h k => exact .add h k

def times (p q : P R) : P R :=
  ⟨fun f => p.read (fun x => q.read (fun y => f (combine x y))),finite_product p.finite q⟩

private theorem read_zero (p : P R) : p.read (fun _ => 0)=0 := by
  obtain ⟨g,finite⟩ := p
  change g (fun _ => 0)=0
  induction finite with
  | zero => rfl
  | term _ _ => exact Semiring.mul_zero _
  | add _ _ h k => dsimp only; rw [h,k,Semiring.add_zero]

private theorem read_add (p : P R) (f g : Monomial → R) :
    p.read (fun x => f x+g x)=p.read f+p.read g := by
  obtain ⟨P,h⟩ := p
  change P _=P f+P g
  induction h with
  | zero => grind only
  | term a x => exact Semiring.left_distrib ..
  | add _ _ h k => dsimp only; rw [h,k]; grind only

private theorem read_scale (p : P R) (a : R) (f : Monomial → R) :
    p.read (fun x => a*f x)=a*p.read f := by
  obtain ⟨P,h⟩ := p
  change P _=a*P f
  induction h with
  | zero => grind only
  | term b x => grind only
  | add _ _ h k => dsimp only; rw [h,k]; grind only

private theorem read_swap (p q : P R) (f : Monomial → Monomial → R) :
    p.read (fun x => q.read (fun y => f x y))=q.read (fun y => p.read (fun x => f x y)) := by
  obtain ⟨P,h⟩ := p
  change P _=q.read (fun y => P (fun x => f x y))
  induction h with
  | zero => exact (read_zero q).symm
  | term a x => exact (read_scale q a (f x)).symm
  | add _ _ h k => dsimp only; rw [h,k,read_add]

instance : NatCast (P R) := ⟨fun n => constant (n:R)⟩
instance : IntCast (P R) := ⟨fun n => constant (n:R)⟩
instance (n : Nat) : OfNat (P R) n := ⟨constant (OfNat.ofNat n:R)⟩
instance : Add (P R) := ⟨plus⟩
instance : Neg (P R) := ⟨scale (-1)⟩
instance : Sub (P R) := ⟨fun a b => plus a (scale (-1) b)⟩
instance : Mul (P R) := ⟨times⟩
instance : SMul Nat (P R) := ⟨fun n => scale (n:R)⟩
instance : SMul Int (P R) := ⟨fun n => scale (n:R)⟩
private def power (p : P R) : Nat → (P R)
  | 0 => 1
  | n+1 => (power p n)*p
instance : HPow (P R) Nat (P R) := ⟨power⟩

@[local simp] private law plus_read (p q : P R) (f) : (p+q).read f=p.read f+q.read f
@[local simp] private law times_read (p q : P R) (f) :
    (p*q).read f=p.read (fun x => q.read (fun y => f (combine x y)))
@[local simp] private theorem zero_read (f : Monomial → R) : (0:(P R)).read f=0 := Semiring.zero_mul _
@[local simp] private theorem one_read (f : Monomial → R) : (1:(P R)).read f=f (monomial []) := Semiring.one_mul _
@[local simp] private theorem neg_read (p : P R) (f) : (-p).read f= -p.read f := by
  change (-1:R)*_= _; grind only

private theorem equal {p q : P R} (h : ∀ f, p.read f=q.read f) : p=q := DifferentialPolynomial.ext (funext h)

instance : CommRing (P R) where
  add_zero p := equal fun f => by simp [Semiring.add_zero]
  add_assoc p q t := equal fun f => by simp [Semiring.add_assoc]
  add_comm p q := equal fun f => by simp [AddCommMonoid.add_comm]
  mul_one p := equal fun f => by simp only [times_read,one_read,fun x => (combine_comm x (monomial [])).trans (combine_nil x)]
  one_mul p := equal fun f => by simp only [times_read,one_read,combine_nil]
  zero_mul p := equal fun f => by simp only [times_read,zero_read]
  mul_zero p := equal fun f => by simp only [times_read,zero_read,read_zero]
  mul_assoc p q t := equal fun f => by simp only [times_read,combine_assoc]
  mul_comm p q := equal fun f => by
    rw [times_read,times_read,read_swap]; apply congrArg q.read; funext y
    apply congrArg p.read; funext x; rw [combine_comm]
  right_distrib p q t := equal fun f => by simp only [times_read,plus_read]
  left_distrib p q t := equal fun f => by simp only [times_read,plus_read,read_add]
  ofNat_succ n := equal fun f => by
    change (OfNat.ofNat (n+1):R)*_=(OfNat.ofNat n:R)*_+1*_
    rw [Semiring.ofNat_succ]; grind only
  ofNat_eq_natCast n := congrArg constant (Semiring.ofNat_eq_natCast (α:=R) n)
  nsmul_eq_natCast_mul n p := equal fun f => by change (n:R)*p.read f=(n:R)*p.read (fun y => f (combine (monomial []) y)); simp only [combine_nil]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  zsmul_natCast_eq_nsmul n p := equal fun f => by
    change ((n:Int):R)*p.read f=(n:R)*p.read f; rw [Ring.intCast_natCast]
  intCast_ofNat n := congrArg constant (Ring.intCast_ofNat (α:=R) n)
  intCast_neg n := equal fun f => by change ((-n:Int):R)*_=(-1:R)*((n:R)*_); rw [Ring.intCast_neg]; grind only
  neg_add_cancel p := equal fun f => by simp only [plus_read,neg_read,zero_read]; grind only
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n p := equal fun f => by
    change ((-n:Int):R)*p.read f=(-1:R)*((n:R)*p.read f); rw [Ring.intCast_neg]; grind only

@[simp] theorem read_constant_mul (a : R) (p : P R) (f) : (constant a*p).read f=a*p.read f := by
  change a*p.read (fun y => f (combine (monomial []) y))=_
  simp only [combine_nil]

theorem constant_mul (a b : R) : constant (a*b)=constant a*constant b :=
  equal fun f => by rw [read_constant_mul]; change (a*b)*_=a*(b*_); grind only

theorem constant_add (a b : R) : constant (a+b)=constant a+constant b :=
  equal fun f => by change (a+b)*_=a*_+b*_; grind only

theorem constant_sub (a b : R) : constant (a-b)=constant a-constant b :=
  equal fun f => by change (a-b)*_=a*_+(-1)*(b*_); grind only

theorem read_listSum {I : Type _} (a : I → P R) (l : List I) (f : Monomial → R) :
    (listSum a l).read f=listSum (fun i => (a i).read f) l := by
  induction l with
  | nil => exact zero_read f
  | cons i l ih => simp only [listSum,plus_read,ih]

theorem variable_word (w : Word) :
    (w.map (variableSymbol (R:=R))).prod=term 1 (monomial w) := by
  have term_mul (a b : R) (x y : Monomial) :
      term a x*term b y=term (a*b) (combine x y) :=
    equal fun _ => (Semiring.mul_assoc ..).symm
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons,List.prod_cons,ih,variableSymbol,term_mul,Semiring.one_mul]; rfl

private theorem cofactor_constant {I : Type _} (a : I → R) (f : List I → R) (xs : List I) :
    cofactor (fun i => constant (a i)) (fun ys => constant (f ys)) xs=constant (cofactor a f xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih => simp only [cofactor,ih (fun ys => f (i::ys)),constant_mul,constant_sub]

private theorem minor_constant {I J : Type _} (a : I → J → R) (cs : List J) (rs : List I) :
    minor (fun i j => constant (a i j)) cs rs=constant (minor a cs rs) := by
  induction cs generalizing rs with
  | nil => cases rs <;> rfl
  | cons j js ih => simp only [minor,funext ih,cofactor_constant]

theorem det_constant {h : Nat} (a : OpOver R h) :
    opDet (fun i j => constant (a i j))=constant (opDet a) := minor_constant ..

end DifferentialPolynomial

theorem orders_perm {u w : Word} (h : u.Perm w) : orders u=orders w := by
  let cmp := fun a b : Nat => decide (a≤b)
  have sorted (l : Word) : (l.mergeSort cmp).Pairwise (fun a b => cmp a b) :=
    List.pairwise_mergeSort (by simp [cmp]; omega) (by simp [cmp]; omega) l
  have eq : u.mergeSort cmp=w.mergeSort cmp := List.Perm.eq_of_pairwise
    (by simp [cmp]; omega) (sorted u) (sorted w)
    ((List.mergeSort_perm u cmp).trans (h.trans (List.mergeSort_perm w cmp).symm))
  unfold orders
  change (u.mergeSort cmp).eraseDups.map _=(w.mergeSort cmp).eraseDups.map _
  rw [eq]
  exact List.map_congr_left (fun i _ => congrArg (Prod.mk i) (h.count i))

theorem flatten_orders (w : Word) :
    ((orders w).flatMap fun m => List.replicate m.2 m.1).Perm w := by
  apply List.perm_iff_count.mpr
  intro a
  have expand (ks : List Nat) (nd : ks.Nodup) :
      (ks.flatMap (fun k => List.replicate (w.count k) k)).count a =
        if a∈ks then w.count a else 0 := by
    induction ks with
    | nil => simp
    | cons b ks ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      by_cases eq : b=a
      · subst b; simp [List.flatMap_cons,ih tail,fresh]
      · simp [List.flatMap_cons,List.count_replicate,ih tail,eq,Ne.symm eq]
  have counts := expand w.mergeSort.eraseDups (support_nodup _)
  simp only [orders,List.flatMap_map]
  rw [counts]
  have mem : a∈w.mergeSort.eraseDups ↔ a∈w := List.mem_eraseDups.trans (List.mergeSort_perm w _).mem_iff
  by_cases h : a∈w
  · rw [ite_eq_left (mem.mpr h)]
  · rw [ite_eq_right (mt mem.mp h),List.count_eq_zero_of_not_mem h]


/-- Monomial evaluation of the signed symbol of a differential operator. -/
def symbol (X : Nat → R) (A : Operator) : R :=
  listSum (fun (c,w) => (c:R)*(w.map X).prod) A

private def signAt (k : Nat) : R := if k%2=0 then 1 else -1

private theorem cofactor_zip (v : Nat → R) (f : List Nat → R) (cols : List Nat) :
    listSum (fun t : Nat × Nat => signAt t.2 * (v t.1 * f (cols.eraseIdx t.2))) cols.zipIdx = cofactor v f cols := by
  have signAt_succ (k : Nat) : signAt (k+1) = -(signAt k : R) := by
    unfold signAt; split <;> split <;> first | omega | grind only
  induction cols generalizing f with
  | nil => rfl
  | cons a cols ih =>
    rw [List.zipIdx_cons',listSum,listSum_map,cofactor]
    have flip (t : Nat × Nat) :
        signAt (t.2+1) * (v t.1 * f ((a::cols).eraseIdx (t.2+1))) =
        (-1:R) * (signAt t.2 * (v t.1 * f (a::cols.eraseIdx t.2))) := by
      rw [signAt_succ,List.eraseIdx_cons_succ]; grind only
    change (1:R)*(v a*f cols) + listSum (fun t : Nat × Nat =>
      signAt (t.2+1)*(v t.1*f ((a::cols).eraseIdx (t.2+1)))) _=_
    rw [funext flip,listSum_scale,ih (fun s => f (a::s))]; grind only

private theorem symbol_signed (X : Nat → R) (A : Operator) (i k : Nat) :
    symbol X (A.map fun (c,w) => (if k%2=0 then c else -c,i::w))=
    signAt k * (X i * symbol X A) := by
  unfold symbol; rw [listSum_map]
  have each (t : Int × Word) : (((if k%2=0 then t.1 else -t.1):Int):R)*((i::t.2).map X).prod =
      (signAt k * X i) * ((t.1:R)*(t.2.map X).prod) := by
    simp only [List.map_cons,List.prod_cons]
    unfold signAt; split <;> first | grind only | rw [Ring.intCast_neg]; grind only
  change listSum (fun t : Int × Word => (((if k%2=0 then t.1 else -t.1):Int):R)*((i::t.2).map X).prod) A = _
  rw [funext each,listSum_scale]
  <;> grind only

/-- The signed differential words are the row-first expansion of the
kernel's ordinary determinant minor, including unequal and empty shapes. -/
theorem symbol_minor (X : Nat → R) (entry : Nat → Nat → Nat) (rows cols : List Nat) :
    symbol X (minorTerms entry rows cols) = minor (fun i j => X (entry i j)) cols rows := by
  induction rows generalizing cols with
  | nil =>
    cases cols with
    | nil => change ((1:Int):R)*1+0=1; rw [Ring.intCast_one,Semiring.mul_one,Semiring.add_zero]
    | cons j js => rfl
  | cons i rows ih =>
    rw [minor_row_expand,←cofactor_zip,minorTerms,symbol,listSum_flatMap]
    apply listSum_congr_on
    rintro ⟨j,k⟩ _
    exact (symbol_signed X (minorTerms entry rows (cols.eraseIdx k)) (entry i j) k).trans
      (by rw [ih])

/-- Composition multiplies the symbols of the differential operators. -/
theorem symbol_compose (X : Nat → R) (A B : Operator) :
    symbol X (compose A B)=symbol X A * symbol X B := by
  have symbol_word_append (X : Nat → R) (u v : Word) :
      ((u++v).map X).prod=(u.map X).prod*(v.map X).prod := by
    induction u with
    | nil => simp [Semiring.one_mul]
    | cons i us ih => simp only [List.cons_append,List.map_cons,List.prod_cons,ih,Semiring.mul_assoc]
  let term (t : Int × Word) := (t.1:R)*(t.2.map X).prod
  have row (t : Int × Word) :
      listSum term (B.map fun (c,w) => (t.1*c,t.2++w)) = symbol X B * term t := by
    rw [listSum_map]
    have eq (b : Int × Word) : term (t.1*b.1,t.2++b.2)=term t*term b := by
      dsimp [term]; rw [Ring.intCast_mul,symbol_word_append]; grind only
    change listSum (fun b : Int × Word => term (t.1*b.1,t.2++b.2)) B=_
    rw [funext eq,listSum_scale]; exact CommSemiring.mul_comm ..
  change listSum term (compose A B) = _
  rw [compose,listSum_flatMap]
  change listSum (fun t : Int × Word => listSum term (B.map fun (c,w) => (t.1*c,t.2++w))) A=_
  rw [funext row,listSum_scale]; exact CommSemiring.mul_comm ..

/-- The complete Schur symbol is the ordinary product of the corresponding
kernel minors. -/
theorem symbol_schur (X : Nat → R) (entry : Nat → Nat → Nat) (minors : List (List Nat × List Nat)) :
    symbol X (schurOperator entry minors) =
      (minors.map fun m => minor (fun i j => X (entry i j)) m.2 m.1).prod := by
  induction minors with
  | nil => change ((1:Int):R)*1+0=1; rw [Ring.intCast_one,Semiring.mul_one,Semiring.add_zero]
  | cons m ms ih =>
    change symbol X (compose (minorTerms entry m.1 m.2) (schurOperator entry ms))=_
    rw [symbol_compose,symbol_minor,ih,List.map_cons,List.prod_cons]


open DifferentialPolynomial

/-- A row frame acts on each indicated column of a square Schur block. -/
structure RowBlock (R : Type u) where
  h : Nat
  row : Fin h → Nat
  col : Fin h → Nat
  frame : OpOver R h

def RowBlock.indices (b : RowBlock R) : List Nat × List Nat :=
  ((List.finRange b.h).map b.row,(List.finRange b.h).map b.col)

private theorem minor_indexed {h : Nat} (A : Nat → Nat → R) (r c : Fin h → Nat) :
    minor A ((List.finRange h).map c) ((List.finRange h).map r)=opDet (fun i j => A (r i) (c j)) := by
  rw [minor_map_cols,←minor_transpose,minor_map_cols,minor_transpose]; rfl

/-- Coordinate-level action on derivative directions. This equation only
mentions a single row and column, and allows the base directions to be
arbitrary finite differential symbols. -/
def Compatible (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial R) (b : RowBlock R) : Prop :=
  ∀ i j, D (entry (b.row i) (b.col j)) =
    finSum (fun k => constant (b.frame i k)*base (entry (b.row k) (b.col j)))

private theorem block_covariance (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial R)
    (b : RowBlock R) (act : Compatible entry D base b) :
    minor (fun i j => D (entry i j)) b.indices.2 b.indices.1 =
      constant (opDet b.frame)*minor (fun i j => base (entry i j)) b.indices.2 b.indices.1 := by
  unfold RowBlock.indices
  rw [minor_indexed,minor_indexed]
  have eq : (fun i j => D (entry (b.row i) (b.col j))) =
      opComp (fun i k => constant (b.frame i k)) (fun k j => base (entry (b.row k) (b.col j))) :=
    funext fun i => funext (act i)
  rw [eq,opDet_comp,det_constant]

/-- Equality of the full differential symbols. It holds integrally and
may be paired with any source Taylor series. -/
theorem frame_symbol (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial R) (bs : List (RowBlock R))
    (act : ∀ b∈bs, Compatible entry D base b) :
    symbol D (schurOperator entry (bs.map RowBlock.indices)) =
    constant ((bs.map fun b => opDet b.frame).prod)*symbol base (schurOperator entry (bs.map RowBlock.indices)) := by
  rw [symbol_schur,symbol_schur]
  induction bs with
  | nil => exact (Semiring.one_mul _).symm
  | cons b bs ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [block_covariance entry D base b (act b (by simp)),ih (fun t h => act t (by simp [h])),constant_mul]
    grind only

private theorem prod_perm {S : Type _} [CommRing S] {l₁ l₂ : List S} (π : l₁.Perm l₂) :
    l₁.prod=l₂.prod := by
  induction π with
  | nil => rfl
  | cons _ _ ih => simp only [List.prod_cons,ih]
  | swap => simp only [List.prod_cons]; grind only
  | trans _ _ h k => exact h.trans k

/-- Evaluation of a commuting differential word against ordinary Taylor
coefficients. Multiplicities in a word give the factorial normalization. -/
def coefficientTest (series : MultiIndex → R) : Monomial → R :=
  Quotient.lift (fun w => (multiFactorial (orders w):R)*series (orders w))
    (fun _ _ h => by rw [orders_perm h])

variable {K : Type u} [Field K]

/-- The ordinary Taylor coefficient after substitution of directions.
Each coefficient is a finite sum, including when the source series is infinite. -/
def pullback (D : Nat → DifferentialPolynomial K) (series : MultiIndex → K) (α : MultiIndex) : K :=
  (multiFactorial α:K)⁻¹ *
    ((α.flatMap fun m => List.replicate m.2 m.1).map D).prod.read (coefficientTest series)

private theorem normalization_nz [IsCharP K 0] (α : MultiIndex) : (multiFactorial α:K)≠0 := by
  have pos : 0<multiFactorial α := by
    induction α with
    | nil => decide
    | cons m ms ih => exact Nat.mul_pos (factorial_pos m.2) ih
  intro h
  have hz := (IsCharP.natCast_eq_zero_iff (α:=K) 0 _).mp h
  simp at hz
  omega

theorem pullback_word [IsCharP K 0] (D : Nat → DifferentialPolynomial K) (series : MultiIndex → K) (w : Word) :
    (multiFactorial (orders w):K)*pullback D series (orders w)=(w.map D).prod.read (coefficientTest series) := by
  simp only [pullback,←Semiring.mul_assoc,Field.mul_inv_cancel (normalization_nz (orders w)),Semiring.one_mul]
  rw [prod_perm ((flatten_orders w).map D)]

/-- Pairing the transformed symbol is evaluation of the original signed
operator on the explicitly transformed coefficient series. -/
theorem read_symbol [IsCharP K 0] (D : Nat → DifferentialPolynomial K) (series : MultiIndex → K) (A : Operator) :
    (symbol D A).read (coefficientTest series)=valuedJet A (pullback D series) := by
  rw [symbol,read_listSum,valuedJet]
  apply listSum_congr_on
  rintro ⟨c,w⟩ _
  change (constant (c:K)*(w.map D).prod).read _=_
  dsimp only
  rw [read_constant_mul,Semiring.mul_assoc,pullback_word]

theorem identity_jet (series : MultiIndex → K) (A : Operator) :
    (symbol (variableSymbol (R:=K)) A).read (coefficientTest series)=valuedJet A series := by
  rw [symbol,read_listSum,valuedJet]
  apply listSum_congr_on
  rintro ⟨c,w⟩ _
  change (constant (c:K)*_).read _=_
  rw [read_constant_mul,variable_word]
  change (c:K)*(1*((multiFactorial (orders w):K)*series (orders w)))=_
  dsimp only
  rw [Semiring.one_mul,Semiring.mul_assoc]

/-- Non-diagonal Schur covariance on ordinary coefficients, with one
determinant factor for every selected square block. -/
theorem frame_jet [IsCharP K 0] (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial K)
    (bs : List (RowBlock K)) (series : MultiIndex → K) (act : ∀ b∈bs, Compatible entry D base b) :
    valuedJet (schurOperator entry (bs.map RowBlock.indices)) (pullback D series) =
    (bs.map fun b => opDet b.frame).prod*valuedJet (schurOperator entry (bs.map RowBlock.indices)) (pullback base series) := by
  rw [←read_symbol,frame_symbol entry D base bs act,read_constant_mul,read_symbol]

theorem frame_jet_variables [IsCharP K 0] (entry : Nat → Nat → Nat) (D : Nat → DifferentialPolynomial K)
    (bs : List (RowBlock K)) (series : MultiIndex → K)
    (act : ∀ b∈bs, Compatible entry D variableSymbol b) :
    valuedJet (schurOperator entry (bs.map RowBlock.indices)) (pullback D series) =
    (bs.map fun b => opDet b.frame).prod*valuedJet (schurOperator entry (bs.map RowBlock.indices)) series := by
  rw [←read_symbol,frame_symbol entry D variableSymbol bs act,read_constant_mul,identity_jet]

private theorem unit_word_factor (L : Word) : wordFactor (fun _ => (1:K)) L=1 := by
  induction L with
  | nil => rfl
  | cons i L ih => change 1*wordFactor (fun _ => (1:K)) L=1; rw [ih,Semiring.one_mul]

private theorem unit_schur_factor (ms : List (List Nat × List Nat)) :
    schurFactor (fun _ => (1:K)) (fun _ => (1:K)) ms=1 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change (wordFactor (fun _ => (1:K)) m.1*wordFactor (fun _ => (1:K)) m.2)*schurFactor _ _ ms=1
    rw [unit_word_factor,unit_word_factor,ih,Semiring.one_mul,Semiring.one_mul]

/-- A bound through the box degree on the changed coefficients transfers to
the original Schur jet by the exact scalar covariance and its determinant
lower bound. The coordinate range is tested only on the specified minors. -/
theorem real_bound_of_covariance (v : UltrametricNorm K Real) (p V : Nat) (hp : Near.IsPrime p)
    (normP : v.norm (p:K)=(p:Real)⁻¹) (entry : Nat → Nat → Nat) (ms : List (List Nat × List Nat))
    (pulled base : MultiIndex → K) (d : K) (H ρ ω coupling charge : Real) (hn : 0≤H)
    (covariance : valuedJet (schurOperator entry ms) pulled=d*valuedJet (schurOperator entry ms) base)
    (paid : (p:Real)^(ω*coupling-ρ*(boxCount ms:Real)-charge)≤v.norm d)
    (indices : ∀ m∈ms, ∀ i∈m.1, ∀ j∈m.2, entry i j<V)
    (coefficients : BoundedThrough v (boxCount ms) H pulled) :
    v.norm (valuedJet (schurOperator entry ms) base) ≤
      (p:Real)^(charge-((1/((p:Real)-1)-ρ)*(boxCount ms:Real)+ω*coupling-
        (V:Real)*((floorLogPrime p hp.1 (boxCount ms)+1:Nat):Real)))*H := by
  let B := boxCount ms
  let s := floorLogPrime p hp.1 B+1
  have pp : 0<(p:Real) := (Real.ofRat_lt_ofRat 0 (p:Rat)).mpr (Rat.natCast_pos.mpr (by have := hp.1; omega))
  have neutral : (p:Real)^((0:Real)*0-0*(B:Real)-0)≤
      v.norm (schurFactor (fun _ => (1:K)) (fun _ => 1) ms) := by
    rw [unit_schur_factor,v.norm_one,show (0:Real)*0-0*(B:Real)-0=0 by grind only,
      Real.rpow_of_pos pp,Semiring.zero_mul,Real.exp_zero]; exact le_refl _
  have shape (t) (ht : t∈schurOperator entry ms) : ((orders t.2).map Prod.snd).sum=B ∧
      (orders t.2).length≤V ∧ ∀ j∈orders t.2, j.2<p^s := by
    obtain ⟨deg,supp,digits⟩ := schur_shape entry ms V indices t ht
    exact ⟨deg,supp,fun j hj => Nat.lt_of_le_of_lt (digits j hj) (box_lt_digit_cutoff p B hp.1)⟩
  have bound (t) (ht : t∈schurOperator entry ms) :
      v.norm (diagonalSeries (fun _ => (1:K)) pulled (orders t.2))≤H := by
    rw [diagonalSeries,monomialFactor_orders,unit_word_factor,Semiring.one_mul]
    exact coefficients _ (Nat.le_of_eq (shape t ht).1)
  have high := real_schurJet_bound v p s B V hp normP entry _ _ _ (fun _ _ => (Semiring.one_mul (1:K)).symm)
    ms pulled H 0 0 0 0 hn neutral shape bound
  rw [covariance,v.norm_mul] at high
  have low := OrderedRing.mul_le_mul_of_nonneg_right paid (v.norm_nonneg (valuedJet (schurOperator entry ms) base))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (Real.rpow_pos pp (ω*coupling-ρ*(B:Real)-charge))).mp
  rw [←Semiring.mul_assoc,←Real.rpow_add pp]
  change (p:Real)^(ω*coupling-ρ*(B:Real)-charge)*v.norm (valuedJet (schurOperator entry ms) base)≤
    (p:Real)^(ω*coupling-ρ*(B:Real)-charge+(charge-((1/((p:Real)-1)-ρ)*(B:Real)+ω*coupling-(V:Real)*(s:Real))))*H
  rw [show ω*coupling-ρ*(B:Real)-charge+(charge-((1/((p:Real)-1)-ρ)*(B:Real)+ω*coupling-(V:Real)*(s:Real))) =
      0-((1/((p:Real)-1)-0)*(B:Real)+0*0-(V:Real)*(s:Real)) by grind only]
  exact le_trans low high


private theorem scale_cofactor {I : Type _} (a b : R) (v : I → R) (f : List I → R) (xs : List I) :
    cofactor (fun i => a*v i) (fun rs => b*f rs) xs=(a*b)*cofactor v f xs := by
  induction xs generalizing f with
  | nil => exact (Semiring.mul_zero _).symm
  | cons i xs ih => simp only [cofactor,ih (fun ys => f (i::ys))]; grind only

private theorem scale_columns {I J : Type _} (A : I → J → R) (w : J → R) (cs : List J) (rs : List I) :
    minor (fun i j => w j*A i j) cs rs=(cs.map w).prod*minor A cs rs := by
  induction cs generalizing rs with
  | nil => exact (Semiring.one_mul _).symm
  | cons j cs ih =>
    simp only [minor,funext ih,List.map_cons,List.prod_cons,scale_cofactor]

/-- A separately charged column scales every row entry after the row frame. -/
def ChargedCompatible (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial R)
    (b : RowBlock R) (w : Fin b.h → R) : Prop :=
  ∀ i j, D (entry (b.row i) (b.col j)) =
    constant (w j)*finSum (fun k => constant (b.frame i k)*base (entry (b.row k) (b.col j)))

def chargedDet (b : RowBlock R) (w : Fin b.h → R) : R := opDet b.frame*((List.finRange b.h).map w).prod

private theorem charged_block (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial R)
    (b : RowBlock R) (w : Fin b.h → R) (act : ChargedCompatible entry D base b w) :
    minor (fun i j => D (entry i j)) b.indices.2 b.indices.1 =
      constant (chargedDet b w)*minor (fun i j => base (entry i j)) b.indices.2 b.indices.1 := by
  have constant_prod {I : Type _} (f : I → R) (L : List I) :
      (L.map fun i => constant (f i)).prod=constant ((L.map f).prod) := by
    induction L with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.prod_cons,ih,constant_mul]
  unfold RowBlock.indices chargedDet
  rw [minor_indexed,minor_indexed]
  let C := opComp (fun i k => constant (b.frame i k)) (fun k j => base (entry (b.row k) (b.col j)))
  have eq : (fun i j => D (entry (b.row i) (b.col j))) = fun i j => constant (w j)*C i j :=
    funext fun i => funext (act i)
  rw [eq,opDet,scale_columns,constant_prod,←opDet]
  change _*opDet (opComp _ _)=_
  rw [opDet_comp,det_constant,constant_mul]
  grind only

theorem charged_frame_symbol (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial R)
    (bs : List (RowBlock R)) (w : (b : RowBlock R) → Fin b.h → R)
    (act : ∀ b∈bs, ChargedCompatible entry D base b (w b)) :
    symbol D (schurOperator entry (bs.map RowBlock.indices)) =
    constant ((bs.map fun b => chargedDet b (w b)).prod)*symbol base (schurOperator entry (bs.map RowBlock.indices)) := by
  rw [symbol_schur,symbol_schur]
  induction bs with
  | nil => exact (Semiring.one_mul _).symm
  | cons b bs ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [charged_block entry D base b (w b) (act b (by simp)),ih (fun t h => act t (by simp [h])),constant_mul]
    grind only

theorem charged_frame_jet [IsCharP K 0] (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial K)
    (bs : List (RowBlock K)) (w : (b : RowBlock K) → Fin b.h → K) (series : MultiIndex → K)
    (act : ∀ b∈bs, ChargedCompatible entry D base b (w b)) :
    valuedJet (schurOperator entry (bs.map RowBlock.indices)) (pullback D series) =
    (bs.map fun b => chargedDet b (w b)).prod*valuedJet (schurOperator entry (bs.map RowBlock.indices)) (pullback base series) := by
  rw [←read_symbol,charged_frame_symbol entry D base bs w act,read_constant_mul,read_symbol]

/-- The full non-diagonal estimate including separate column charges. Only the
coefficient bound on the transformed series and the scalar determinant cost
enter the valuation inequality. -/
theorem real_frame_bound [IsCharP K 0] (v : UltrametricNorm K Real) (p V : Nat) (hp : Near.IsPrime p)
    (normP : v.norm (p:K)=(p:Real)⁻¹) (entry : Nat → Nat → Nat) (D base : Nat → DifferentialPolynomial K)
    (bs : List (RowBlock K)) (w : (b : RowBlock K) → Fin b.h → K) (series : MultiIndex → K)
    (act : ∀ b∈bs, ChargedCompatible entry D base b (w b))
    (H ρ ω coupling charge : Real) (hn : 0≤H)
    (paid : (p:Real)^(ω*coupling-ρ*(boxCount (bs.map RowBlock.indices):Real)-charge)≤
      v.norm ((bs.map fun b => chargedDet b (w b)).prod))
    (indices : ∀ m∈bs.map RowBlock.indices, ∀ i∈m.1, ∀ j∈m.2, entry i j<V)
    (bounds : BoundedThrough v (boxCount (bs.map RowBlock.indices)) H (pullback D series)) :
    v.norm (valuedJet (schurOperator entry (bs.map RowBlock.indices)) (pullback base series)) ≤
      (p:Real)^(charge-((1/((p:Real)-1)-ρ)*(boxCount (bs.map RowBlock.indices):Real)+ω*coupling-
        (V:Real)*((floorLogPrime p hp.1 (boxCount (bs.map RowBlock.indices))+1:Nat):Real)))*H :=
  real_bound_of_covariance v p V hp normP entry _ _ _ _ H ρ ω coupling charge hn
    (charged_frame_jet entry D base bs w series act) paid indices bounds

end RH.GRH.FrameJets
