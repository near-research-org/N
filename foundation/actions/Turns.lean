import Actions

/-!
# A shift and two right turns determine a Hurwitz multiplier

We assume three local equations on an arbitrary function of the whole
Hurwitz lattice. In particular we do not assume additivity of that function.
Coordinates in D are doubled by the original FTN implementation.
-/
namespace FTN.Turns
open ToN.HurwitzReturn ToN.HurwitzReturn.Division
open Hamilton Hamilton.Scalar N.Pairing.Lattice
attribute [local instance] instAddD instMulD instZeroD instOneD

def X := embed (.integral i)
def Y := embed (.integral j)
def Z := embed (.integral k)

structure Local (f : D → D) : Prop where
  shift : ∀ p, f (p+1) = f p + f 1
  turnX : ∀ p, f (p*X) = f p * X
  turnY : ∀ p, f (p*Y) = f p * Y

-- Basic operations on the doubled lattice, as in ToN.HurwitzReturn.
private theorem prod (x y : D) : scale two (x*y).val = mul x.val y.val :=
  (multiply x.property y.property).2

private theorem twiceAdd (x y : V) : scale two (add x y) = add (scale two x) (scale two y) :=
  Q.eq (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)

private theorem assoc (x y z : D) : x*y*z = x*(y*z) := by
  apply Subtype.ext
  apply scaleInject
  rw [prod,prod]
  apply scaleInject
  rw [← homogeneous,prod,← scale_mul,prod,associative]

private theorem left (x y z : D) : (x+y)*z = x*z+y*z := by
  apply Subtype.ext
  apply scaleInject
  change scale two ((x+y)*z).val = scale two (add (x*z).val (y*z).val)
  rw [prod,twiceAdd,prod,prod]
  exact linear _ _ _

private theorem right (x y z : D) : x*(y+z) = x*y+x*z := by
  apply Subtype.ext
  apply scaleInject
  change scale two (x*(y+z)).val = scale two (add (x*y).val (x*z).val)
  rw [prod,twiceAdd,prod,prod]
  exact right_linear _ _ _

private theorem oneR (x : D) : x*1 = x := (commute 1 x).trans (timesOne x)
private theorem plusAssoc (x y z : D) : (x+y)+z = x+(y+z) :=
  Subtype.ext (Q.eq (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _))
private theorem zeroL (x : D) : 0+x = x :=
  Subtype.ext (Q.eq (zero_add _) (zero_add _) (zero_add _) (zero_add _))
private theorem zeroR (x : D) : x+0 = x :=
  Subtype.ext (Q.eq (add_zero _) (add_zero _) (add_zero _) (add_zero _))
private theorem twice (x : D) : (x+x).val = scale two x.val := by
  have s (a : Int) : a+a = two*a := by rw [two,add_mul,one_mul]
  exact Q.eq (s _) (s _) (s _) (s _)

private theorem minusR (p : D) : p * (opp 1) = opp p := by
  have e : p * (opp 1) + p = 0 := by
    have m : opp 1 + 1 = 0 := rfl
    have z : p * 0 = 0 := (commute 0 p).trans (timesZero p)
    exact (congrArg (p * opp 1 + ·) (oneR p).symm).trans
      ((right p (opp 1) 1).symm.trans ((congrArg (p * ·) m).trans z))
  have h := congrArg (· + opp p) e
  rw [plusAssoc,zeroSum,zeroR,zeroL] at h
  exact h

theorem quarterTurns : X*X = opp 1 ∧ Y*Y = opp 1 ∧ X*Y = Z ∧ Y*X = opp Z :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem twiceTurn (x t : D) (sq : t*t = opp 1) : x*t*t = opp x := by
  rw [assoc,sq,minusR]

variable {f : D → D}
def Shift (f : D → D) (p : D) := ∀ q, f (q+p) = f q + f 1 * p

private theorem combine {p r : D} (a : Shift f p) (b : Shift f r) : Shift f (p+r) := by
  intro q
  rw [← plusAssoc,b,a,right,plusAssoc]

private theorem turn {p : D} (hp : Shift f p) (t : D) (sq : t*t = opp 1)
    (rot : ∀ q, f (q*t) = f q*t) : Shift f (p*t) := by
  intro q
  have e : opp q*t*t = q := (twiceTurn _ _ sq).trans (Subtype.ext (Q.eq (neg_neg _) (neg_neg _) (neg_neg _) (neg_neg _)))
  have h := congrArg (· * t) (hp (opp q*t))
  rw [← rot,left,left,← rot,e,assoc (f 1)] at h
  exact h

private theorem negative (l : Local f) {p} (h : Shift f p) : Shift f (opp p) := by
  have s := quarterTurns.1
  have e := turn (turn h X s l.turnX) X s l.turnX
  rw [twiceTurn p X s] at e
  exact e

def copies (n : Int) (p : D) : D :=
  match n with
  | .ofNat k => central k*p
  | .negSucc k => opp (central (k+1)*p)

private theorem copiesVal (n : Int) (p : D) : (copies n p).val = scale n p.val := by
  cases n with
  | ofNat k => exact scaled k p
  | negSucc k =>
    change neg (central (k+1)*p).val = scale (-Int.ofNat (k+1)) p.val
    rw [scaled]
    exact Q.eq (neg_mul _ _).symm (neg_mul _ _).symm (neg_mul _ _).symm (neg_mul _ _).symm

private theorem repeatShift (l : Local f) {p} (h : Shift f p) (n) : Shift f (copies n p) := by
  have many (k : Nat) : Shift f (central k*p) := by
    induction k with
    | zero =>
      rw [timesZero]
      intro q
      rw [zeroR,show f 1 * 0 = 0 from (commute 0 _).trans (timesZero _),zeroR]
    | succ k ih =>
      rw [← Natural.addNat,left,timesOne]
      exact combine ih h
  cases n with
  | ofNat k => exact many k
  | negSucc k => exact negative l (many (k+1))

private theorem decompose (p : D) :
    p+p = (copies p.val.w 1 + copies p.val.x X) + (copies p.val.y Y + copies p.val.z Z) := by
  apply Subtype.ext
  rw [twice]
  change _ = add (add (copies _ _).val (copies _ _).val) (add (copies _ _).val (copies _ _).val)
  rw [copiesVal,copiesVal,copiesVal,copiesVal]
  let a := p.val
  change scale two a = add (add (scale a.w ⟨two,0,0,0⟩) (scale a.x ⟨0,two,0,0⟩))
    (add (scale a.y ⟨0,0,two,0⟩) (scale a.z ⟨0,0,0,two⟩))
  apply Q.eq <;> (conv => rhs; simp only [add,scale,mul_zero,zero_add,add_zero]) <;> exact mul_comm _ _

theorem forced (l : Local f) (p : D) : f p = f 1 * p := by
  have one : Shift f 1 := fun q => (l.shift q).trans (congrArg (f q + ·) (oneR (f 1)).symm)
  have x := turn one X quarterTurns.1 l.turnX
  have y := turn one Y quarterTurns.2.1 l.turnY
  rw [show ∀ u : D, 1*u = u from timesOne] at x y
  have z := turn x Y quarterTurns.2.1 l.turnY
  rw [quarterTurns.2.2.1] at z
  have d : Shift f (p+p) := by
    rw [decompose]
    exact combine (combine (repeatShift l one _) (repeatShift l x _))
      (combine (repeatShift l y _) (repeatShift l z _))
  have odd : f (opp p) = opp (f p) := by
    rw [← twiceTurn p X quarterTurns.1,l.turnX,l.turnX,twiceTurn _ _ quarterTurns.1]
  have neg : opp p+p = 0 := Subtype.ext
    (Q.eq (neg_add_self _) (neg_add_self _) (neg_add_self _) (neg_add_self _))
  have e := congrArg (f p + ·) (d (opp p))
  rw [← plusAssoc (opp p),neg,zeroL,odd,← plusAssoc,zeroSum,zeroL,right] at e
  exact Subtype.ext (scaleInject ((twice _).symm.trans
    ((congrArg Subtype.val e).trans (twice _))))

theorem classify (f : D → D) :
    Local f ↔ ∃ a, (∀ p, f p = a*p) ∧ ∀ b, (∀ p, f p = b*p) → b = a := by
  constructor
  · exact fun l => ⟨f 1,forced l,fun b h => (oneR b).symm.trans (h 1).symm⟩
  · rintro ⟨a,h,_⟩
    constructor
    · intro p; rw [h,h,h,right]
    · intro p; rw [h,h,assoc]
    · intro p; rw [h,h,assoc]

theorem additive (l : Local f) (p q : D) : f (p+q) = f p + f q := by
  rw [forced l (p+q),forced l p,forced l q,right]

theorem composition (a b p : D) : a*(b*p) = (a*b)*p := (assoc _ _ _).symm

theorem parallel (a b p : D) : a*p + b*p = (a+b)*p := (left _ _ _).symm

/-- On the additive lattice, running the instruction from zero repeats
a displacement. This connects the two classifications pointwise. -/
theorem accumulate (n : Nat) (p : D) :
    Actions.run (Natural.numeral n) D (fun q => q+p) 0 = central n * p := by
  induction n with
  | zero => exact (timesZero p).symm
  | succ n ih =>
    rw [← Natural.step,Actions.advance,ih,← Natural.addNat,left,timesOne]

theorem normAction (a p : D) :
    a*(bar a*p) = Actions.run (Actions.count a) D (fun q => q+p) 0 := by
  rw [Actions.count_eq,accumulate,composition,normIdentity]

/-- The response to the conjugate pair completely characterizes a shell. -/
theorem sameShell (a b : D) :
    (∀ p : D, a*(bar a*p) = b*(bar b*p)) ↔ weight a = weight b := by
  constructor
  · intro h
    have e := h 1
    rw [oneR,oneR,normIdentity,normIdentity] at e
    exact centreFaithful e
  · intro h p
    rw [composition,composition,normIdentity,normIdentity,h]

theorem triple (a : D) (h : weight a = 3) (p : D) : a*(bar a*p) = p+p+p := by
  rw [normAction,Actions.count_eq,h]
  change 0+p+p+p = _
  rw [zeroL]

#print axioms quarterTurns
#print axioms classify
#print axioms additive
#print axioms composition
#print axioms parallel
#print axioms normAction
#print axioms sameShell
#print axioms triple
end FTN.Turns

namespace FTN.Turns
open ToN.HurwitzReturn ToN.HurwitzReturn.Division
open Hamilton Hamilton.Scalar N.Pairing.Lattice
attribute [local instance] instAddD instMulD instZeroD instOneD

-- Signed coordinate permutations specify the input to the classification.
def rx (v : V) : V := ⟨-v.x,v.w,v.z,-v.y⟩
def ry (v : V) : V := ⟨-v.y,-v.z,v.w,v.x⟩

private theorem turnCoords (p : D) (u : V) :
    (p * embed (.integral u)).val = mul p.val u := by
  apply scaleInject
  rw [prod]
  exact scale_mul p.val u two

theorem xCoords (p : D) : (p*X).val = rx p.val := by
  unfold X
  rw [turnCoords]
  apply Q.eq <;> dsimp only [mul,i,rx] <;>
    repeat first | rw [mul_zero] | rw [mul_one] | rw [neg_zero] | rw [zero_add] | rw [add_zero]

theorem yCoords (p : D) : (p*Y).val = ry p.val := by
  unfold Y
  rw [turnCoords]
  apply Q.eq <;> dsimp only [mul,j,ry] <;>
    repeat first | rw [mul_zero] | rw [mul_one] | rw [neg_zero] | rw [zero_add] | rw [add_zero]

/-- This test only mentions addition, one, and reordering four signed entries. -/
structure Test (f : D → D) : Prop where
  shift : ∀ p, f (p+1) = f p + f 1
  x : ∀ p q : D, q.val = rx p.val → (f q).val = rx (f p).val
  y : ∀ p q : D, q.val = ry p.val → (f q).val = ry (f p).val

theorem test (f : D → D) : Test f ↔ Local f := by
  constructor
  · intro h
    exact ⟨h.shift,fun p => Subtype.ext ((h.x p _ (xCoords p)).trans (xCoords _).symm),
      fun p => Subtype.ext ((h.y p _ (yCoords p)).trans (yCoords _).symm)⟩
  · intro h
    constructor
    · exact h.shift
    · intro p q e
      rw [show q = p*X from Subtype.ext (e.trans (xCoords _).symm),h.turnX,xCoords]
    · intro p q e
      rw [show q = p*Y from Subtype.ext (e.trans (yCoords _).symm),h.turnY,yCoords]

theorem operation (f : D → D) :
    Test f ↔ ∃ a, (∀ p, f p = a*p) ∧ ∀ b, (∀ p, f p = b*p) → b = a :=
  (test f).trans (classify f)

theorem uniqueAction (a : D) : ∃ f : D → D, Test f ∧ f 1 = a ∧
    ∀ g : D → D, Test g → g 1 = a → ∀ p, g p = f p := by
  refine ⟨fun p => a*p,(operation _).mpr ⟨a,fun _ => rfl,?_⟩,oneR a,?_⟩
  · intro b h
    exact (oneR b).symm.trans ((h 1).symm.trans (oneR a))
  · intro g h e p
    exact (forced ((test g).mp h) p).trans (congrArg (· * p) e)

#print axioms operation
#print axioms uniqueAction
end FTN.Turns
