import erh.CubicPrimes
import erh.CubicIntegers

/-! The integer order in the basis 1, α, α² with α³ = 2, its quotients at
rational primes and the maximal ideals detected by the cubic factors. -/
set_option autoImplicit false
namespace RH.ERH.CubicPrimeIdeals
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

@[ext] structure Triple (R : Type) where
  a : R
  b : R
  c : R
  deriving DecidableEq

namespace Triple
variable {R : Type} [CommRing R]

def scalar (a : R) : Triple R := ⟨a,0,0⟩
def alpha : Triple R := ⟨0,1,0⟩
def plus (x y : Triple R) : Triple R := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def minus (x y : Triple R) : Triple R := ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩
def negate (x : Triple R) : Triple R := ⟨-x.a,-x.b,-x.c⟩
def times (x y : Triple R) : Triple R :=
  ⟨x.a*y.a+2*(x.b*y.c+x.c*y.b),x.a*y.b+x.b*y.a+2*x.c*y.c,x.a*y.c+x.c*y.a+x.b*y.b⟩

instance : NatCast (Triple R) := ⟨fun n => scalar n⟩
instance : IntCast (Triple R) := ⟨fun n => scalar n⟩
instance (n : Nat) : OfNat (Triple R) n := ⟨scalar (OfNat.ofNat n)⟩
instance : Add (Triple R) := ⟨plus⟩
instance : Neg (Triple R) := ⟨negate⟩
instance : Sub (Triple R) := ⟨minus⟩
instance : Mul (Triple R) := ⟨times⟩
instance : SMul Nat (Triple R) := ⟨fun n x => times (scalar n) x⟩
instance : SMul Int (Triple R) := ⟨fun n x => times (scalar n) x⟩
private def natPower (x : Triple R) : Nat → Triple R
  | 0 => 1
  | n+1 => times (natPower x n) x
instance : HPow (Triple R) Nat (Triple R) := ⟨natPower⟩

@[local simp] private law plus_a (x y : Triple R) : (x+y).a=x.a+y.a
@[local simp] private law plus_b (x y : Triple R) : (x+y).b=x.b+y.b
@[local simp] private law plus_c (x y : Triple R) : (x+y).c=x.c+y.c
@[local simp] private law minus_a (x y : Triple R) : (x-y).a=x.a-y.a
@[local simp] private law minus_b (x y : Triple R) : (x-y).b=x.b-y.b
@[local simp] private law minus_c (x y : Triple R) : (x-y).c=x.c-y.c
@[local simp] private law negate_a (x : Triple R) : (-x).a=-x.a
@[local simp] private law negate_b (x : Triple R) : (-x).b=-x.b
@[local simp] private law negate_c (x : Triple R) : (-x).c=-x.c
@[local simp] private law times_a (x y : Triple R) : (x*y).a=x.a*y.a+2*(x.b*y.c+x.c*y.b)
@[local simp] private law times_b (x y : Triple R) : (x*y).b=x.a*y.b+x.b*y.a+2*x.c*y.c
@[local simp] private law times_c (x y : Triple R) : (x*y).c=x.a*y.c+x.c*y.a+x.b*y.b
@[local simp] private law zero_a  : (0 : Triple R).a=0
@[local simp] private law zero_b  : (0 : Triple R).b=0
@[local simp] private law zero_c  : (0 : Triple R).c=0
@[local simp] private law one_a  : (1 : Triple R).a=1
@[local simp] private law one_b  : (1 : Triple R).b=0
@[local simp] private law one_c  : (1 : Triple R).c=0
@[local simp] private law scalar_a (x : R) : (scalar x).a=x
@[local simp] private law scalar_b (x : R) : (scalar x).b=0
@[local simp] private law scalar_c (x : R) : (scalar x).c=0
@[local simp] private law alpha_a  : (alpha : Triple R).a=0
@[local simp] private law alpha_b  : (alpha : Triple R).b=1
@[local simp] private law alpha_c  : (alpha : Triple R).c=0

local macro "coords" : tactic => `(tactic| (apply Triple.ext <;> simp <;> grind only))

instance : CommRing (Triple R) where
  add_zero _ := by coords
  add_comm _ _ := by coords
  add_assoc _ _ _ := by coords
  mul_assoc _ _ _ := by coords
  mul_one _ := by coords
  zero_mul _ := by coords
  mul_comm _ _ := by coords
  one_mul _ := by coords
  mul_zero _ := by coords
  right_distrib _ _ _ := by coords
  left_distrib _ _ _ := by coords
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change scalar (OfNat.ofNat (n+1):R) = scalar (OfNat.ofNat n:R) + scalar 1
    rw [Semiring.ofNat_succ]; coords
  ofNat_eq_natCast n := congrArg scalar (Semiring.ofNat_eq_natCast (α:=R) n)
  zsmul_natCast_eq_nsmul n x := by change scalar (((n:Nat):Int):R)*x = scalar (n:R)*x; rw [Ring.intCast_natCast]
  intCast_ofNat n := congrArg scalar (Ring.intCast_ofNat (α:=R) n)
  neg_add_cancel _ := by coords
  sub_eq_add_neg _ _ := by coords
  neg_zsmul n x := by change scalar ((-n:Int):R)*x = -(scalar (n:R)*x); rw [Ring.intCast_neg]; coords
  intCast_neg n := by change scalar ((-n:Int):R) = -(scalar (n:R)); rw [Ring.intCast_neg]; coords

theorem power_basis (x : Triple R) : x=scalar x.a + scalar x.b*alpha + scalar x.c*(alpha : Triple R)^2 := by
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  coords

end Triple

/-- The integral-coordinate model is precisely the ring of integers of the
embedded field ℚ(∛2). -/
def toCubicField (x : Triple Int) : NonCM.PureCubic := NonCM.PureCubic.ofInts x.a x.b x.c

theorem toCubicField_injective {x y : Triple Int} (h : toCubicField x=toCubicField y) : x=y := by
  apply Triple.ext
  · exact Rat.intCast_inj.mp (congrArg NonCM.PureCubic.a h)
  · exact Rat.intCast_inj.mp (congrArg NonCM.PureCubic.b h)
  · exact Rat.intCast_inj.mp (congrArg NonCM.PureCubic.c h)

theorem toCubicField_add (x y : Triple Int) :
    toCubicField (x+y) = toCubicField x + toCubicField y := by
  change toCubicField (Triple.plus x y) = NonCM.PureCubic.add _ _
  simp only [toCubicField,Triple.plus,NonCM.PureCubic.ofInts,NonCM.PureCubic.add,Rat.intCast_add]

theorem toCubicField_mul (x y : Triple Int) :
    toCubicField (x*y) = toCubicField x * toCubicField y := by
  change toCubicField (Triple.times x y) = NonCM.PureCubic.mul _ _
  simp only [toCubicField,Triple.times,NonCM.PureCubic.ofInts,NonCM.PureCubic.mul,
    NonCM.PureCubic.mk.injEq,Rat.intCast_add,Rat.intCast_mul]
  grind only

law toCubicField_one : toCubicField 1=1

theorem toCubicField_image (x : NonCM.PureCubic) :
    (∃ t : Triple Int, toCubicField t=x) ↔ NonCM.PureCubic.IsAlgebraicInteger x := by
  rw [NonCM.PureCubic.ring_of_integers]
  exact ⟨fun ⟨t,e⟩ => ⟨t.a,t.b,t.c,e.symm⟩,fun ⟨a,b,c,e⟩ => ⟨⟨a,b,c⟩,e.symm⟩⟩

/-- An ideal represented by its elements. -/
structure Ideal (A : Type) [CommRing A] where
  mem : A → Prop
  zero_mem : mem 0
  sub_mem : ∀ {x y}, mem x → mem y → mem (x-y)
  mul_mem : ∀ a {x}, mem x → mem (a*x)

namespace Ideal
variable {A : Type} [CommRing A]

theorem add_mem (I : Ideal A) {x y} (hx : I.mem x) (hy : I.mem y) : I.mem (x+y) := by
  have h := I.sub_mem hx (I.sub_mem I.zero_mem hy)
  rwa [show x-(0-y)=x+y by grind only] at h

@[ext] theorem ext {I J : Ideal A} (eq : ∀ x, I.mem x ↔ J.mem x) : I=J := by
  cases I; cases J; congr; funext x; exact propext (eq x)

def Maximal (I : Ideal A) := ¬ I.mem 1 ∧ ∀ J : Ideal A, (∀ x, I.mem x → J.mem x) →
  ¬ J.mem 1 → I=J

theorem prime_of_maximal {I : Ideal A} (h : I.Maximal) {x y : A} (mul : I.mem (x*y)) :
    I.mem x ∨ I.mem y := by
  by_cases hx : I.mem x
  · exact .inl hx
  · let J : Ideal A := {
      mem := fun z => ∃ a, I.mem (z-a*x)
      zero_mem := ⟨0,by simpa only [Semiring.zero_mul,AddCommGroup.sub_self] using I.zero_mem⟩
      sub_mem := by
        rintro u v ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨a-b,(show u-v-(a-b)*x=(u-a*x)-(v-b*x) by grind only) ▸ I.sub_mem ha hb⟩
      mul_mem := by
        rintro t u ⟨a,ha⟩; exact ⟨t*a,(show t*u-(t*a)*x=t*(u-a*x) by grind only) ▸ I.mul_mem t ha⟩ }
    have le (z) (hz : I.mem z) : J.mem z := ⟨0,by rwa [show z-0*x=z by grind only]⟩
    have Jx : J.mem x := ⟨1,(show x-1*x=0 by grind only) ▸ I.zero_mem⟩
    obtain ⟨a,one⟩ := (show J.mem 1 from Classical.byContradiction (fun no => hx ((h.2 J le no) ▸ Jx)))
    have l := I.mul_mem y one
    have r := I.mul_mem a mul
    have result := I.add_mem l r
    change I.mem (y*(1-a*x)+a*(x*y)) at result
    rw [show y*(1-a*x)+a*(x*y)=y by grind only] at result; exact .inr result
/-- A proper ideal with the usual product test. -/
def Prime (I : Ideal A) := ¬I.mem 1 ∧ ∀ {x y : A}, I.mem (x*y) → I.mem x ∨ I.mem y

theorem Maximal.prime {I : Ideal A} (h : I.Maximal) : I.Prime := ⟨h.1,prime_of_maximal h⟩
end Ideal

/-- Surjective description of residue classes. The last field gives a lift of the
multiplicative inverse of every nonzero class. Equality of classes means divisibility
of their difference by the kernel ideal. -/
structure ResidueMap (A B : Type) [CommRing A] where
  project : A → B
  zero : B
  onto : ∀ b, ∃ x, project x=b
  zero_map : project 0=zero
  proper : project 1≠zero
  sub_zero : ∀ x y, project (x-y)=zero ↔ project x=project y
  absorbs : ∀ t x, project x=zero → project (t*x)=zero
  invert : ∀ x, project x≠zero → ∃ t, project (t*x)=project 1

namespace ResidueMap
variable {A B : Type} [CommRing A]
def kernel (f : ResidueMap A B) : Ideal A where
  mem x := f.project x=f.zero
  zero_mem := f.zero_map
  sub_mem {x y} hx hy := (f.sub_zero x y).mpr (hx.trans hy.symm)
  mul_mem := f.absorbs

theorem maximal (f : ResidueMap A B) : f.kernel.Maximal := by
  refine ⟨f.proper,fun J le proper => Ideal.ext fun x => ⟨le x,fun hx => ?_⟩⟩
  apply Classical.byContradiction; intro nonzero
  obtain ⟨t,inv⟩ := f.invert x nonzero
  have diff := le _ ((f.sub_zero 1 (t*x)).mpr inv.symm)
  have one := J.add_mem diff (J.mul_mem t hx)
  exact proper ((show 1-t*x+t*x=1 by grind only) ▸ one)
end ResidueMap

open Triple
attribute [local simp] Triple.plus_a Triple.plus_b Triple.plus_c Triple.minus_a Triple.minus_b Triple.minus_c Triple.negate_a Triple.negate_b Triple.negate_c Triple.times_a Triple.times_b Triple.times_c Triple.zero_a Triple.zero_b Triple.zero_c Triple.one_a Triple.one_b Triple.one_c Triple.scalar_a Triple.scalar_b Triple.scalar_c Triple.alpha_a Triple.alpha_b Triple.alpha_c
variable {p : Nat} [NeZero p]

/-- Componentwise reduction of the integer power basis. -/
def reduce (p : Nat) [NeZero p] (x : Triple Int) : Triple (Fin p) := ⟨x.a,x.b,x.c⟩
def lift (x : Triple (Fin p)) : Triple Int := ⟨x.a.val,x.b.val,x.c.val⟩

@[simp] theorem reduce_lift (x : Triple (Fin p)) : reduce p (lift x)=x := by
  apply Triple.ext <;> dsimp [reduce,lift] <;> rw [Ring.intCast_natCast] <;> exact Fin.ofNat_val_eq_self _

@[simp] law reduce_zero : reduce p 0=0
@[simp] law reduce_one : reduce p 1=1
@[simp] theorem reduce_mul (x y : Triple Int) : reduce p (x*y)=reduce p x*reduce p y := by
  apply Triple.ext <;> simp [reduce,Ring.intCast_add,Ring.intCast_mul,show ((2:Int):Fin p)=2 by rfl]
@[simp] theorem reduce_sub (x y : Triple Int) : reduce p (x-y)=reduce p x-reduce p y := by
  apply Triple.ext <;> simp [reduce,Ring.intCast_sub]

def integralKernelMap {B : Type} (f : ResidueMap (Triple (Fin p)) B) : ResidueMap (Triple Int) B where
  project x := f.project (reduce p x)
  zero := f.zero
  onto b := by obtain ⟨u,h⟩ := f.onto b; exact ⟨lift u,by simpa using h⟩
  zero_map := by simpa using f.zero_map
  proper := by simpa using f.proper
  sub_zero x y := by rw [reduce_sub,f.sub_zero]
  absorbs t x h := by rw [reduce_mul]; exact f.absorbs _ _ h
  invert x h := by obtain ⟨t,ht⟩ := f.invert _ h; exact ⟨lift t,by simpa using ht⟩

private def fpInv (x : Fin p) : Fin p := if x=0 then 0 else x^(p-2)
@[instance_reducible] private def fpField (hp : Near.IsPrime p) : Field (Fin p) := by
  letI : Inv (Fin p) := ⟨fpInv⟩
  apply RH.GRH.fieldOfInverse
  · intro e; have a := congrArg Fin.val e; change 0=1%p at a
    rw [Nat.mod_eq_of_lt hp.1] at a; contradiction
  · change fpInv 0=0; simp [fpInv]
  · intro x hx; change x*fpInv x=1
    have pp := hp.1
    have ferm := CubicPrimes.fermat hp hx
    rw [← show p-2+1=p-1 by omega,Semiring.pow_succ] at ferm
    rw [fpInv,ite_eq_right hx]; grind only

section FieldResidues
variable {F : Type} [Field F]

def linearEval (r : F) (x : Triple F) : F := x.a+x.b*r+x.c*r^2

private theorem linear_mul {r : F} (hr : r^3=2) (x y : Triple F) :
    linearEval r (x*y)=linearEval r x*linearEval r y := by
  simp only [linearEval,Triple.times_a,Triple.times_b,Triple.times_c]; grind only

def linearResidue {r : F} (hr : r^3=2) : ResidueMap (Triple F) F where
  project := linearEval r
  zero := 0
  onto a := ⟨scalar a,by simp [linearEval]; grind only⟩
  zero_map := by simp [linearEval]; grind only
  proper := by simp [linearEval]; grind only
  sub_zero x y := by simp [linearEval]; grind only
  absorbs t x h := by rw [linear_mul hr,h,Semiring.mul_zero]
  invert x h := by
    refine ⟨scalar (linearEval r x)⁻¹,?_⟩
    rw [linear_mul hr]; simp [linearEval] at h ⊢
    have := Field.inv_mul_cancel h; grind only

/-- Coordinates in F[t]/(t²+rt+r²). -/
def quadEval (r : F) (x : Triple F) : F × F := (x.a-r^2*x.c,x.b-r*x.c)
def quadMul (r : F) (u v : F × F) : F × F :=
  (u.1*v.1-r^2*u.2*v.2,u.1*v.2+u.2*v.1-r*u.2*v.2)

private theorem quad_mul {r : F} (hr : r^3=2) (x y : Triple F) :
    quadEval r (x*y) = quadMul r (quadEval r x) (quadEval r y) := by
  apply Prod.ext <;> simp only [quadEval,quadMul,Triple.times_a,Triple.times_b,Triple.times_c] <;> grind only

private theorem quadratic_norm_ne {r a b : F} (no : ∀ x : F, x^2+r*x+r^2≠0) (nz : (a,b)≠(0,0)) :
    a*a-r*a*b+r^2*b*b≠0 := by
  intro norm
  by_cases z : b=0
  · subst b; simp only [Semiring.mul_zero] at norm
    have h : a*a=0 := by grind only
    exact nz (Prod.ext ((Field.of_mul_eq_zero h).elim id id) rfl)
  have cancel := Field.mul_inv_cancel z
  apply no (-a*b⁻¹)
  have eq := congrArg (·*(b⁻¹*b⁻¹)) norm; grind only

def quadraticResidue {r : F} (hr : r^3=2) (no : ∀ x : F, x^2+r*x+r^2≠0) :
    ResidueMap (Triple F) (F × F) where
  project := quadEval r
  zero := (0,0)
  onto v := ⟨⟨v.1,v.2,0⟩,by apply Prod.ext <;> simp [quadEval] <;> grind only⟩
  zero_map := by apply Prod.ext <;> simp [quadEval] <;> grind only
  proper h := Field.zero_ne_one (α:=F) (by have eq := congrArg Prod.fst h; simp [quadEval] at eq; grind only)
  sub_zero x y := by simp [quadEval,Prod.mk.injEq]; grind only
  absorbs t x hx := by rw [quad_mul hr,hx]; apply Prod.ext <;> simp [quadMul] <;> grind only
  invert x hx := by
    let u := quadEval r x
    let n := u.1*u.1-r*u.1*u.2+r^2*u.2*u.2
    have hn := quadratic_norm_ne no hx
    change n≠0 at hn
    refine ⟨⟨(u.1-r*u.2)*n⁻¹,-u.2*n⁻¹,0⟩,?_⟩
    rw [quad_mul hr]
    change quadMul r (quadEval r _) u = quadEval r 1
    have i := Field.mul_inv_cancel hn
    dsimp only [n] at i
    apply Prod.ext <;> simp [quadEval,quadMul] <;> grind only

def cubicNorm (x : Triple F) : F := x.a^3+2*x.b^3+4*x.c^3-6*x.a*x.b*x.c
def adjugate (x : Triple F) : Triple F :=
  ⟨x.a*x.a-2*x.b*x.c,2*x.c*x.c-x.a*x.b,x.b*x.b-x.a*x.c⟩

theorem adjugate_mul (x : Triple F) : adjugate x*x=scalar (cubicNorm x) := by
  apply Triple.ext <;> simp [adjugate,cubicNorm] <;> grind only

private law cube_zero {z : F} (h : z^3=0) : z=0

private law cube_ratio {a b : F} (nonzero : b≠0) (h : a^3=2*b^3) :
    (a*b⁻¹)^3=2

/-- The resultant identity rules out norm-zero vectors when t³−2 has no linear
factor. D=b²−ac and E=2c²−ab satisfy E³−2D³ = (2c³−b³) Norm(x). -/
theorem norm_ne_of_no_root (no : ∀ t : F, t^3≠2) {x : Triple F} (nz : x≠0) : cubicNorm x≠0 := by
  intro h
  let D := x.b^2-x.a*x.c
  let E := 2*x.c^2-x.a*x.b
  have id : E^3-2*D^3 = (2*x.c^3-x.b^3)*cubicNorm x := by
    dsimp [E,D,cubicNorm]; grind only
  rw [h,Semiring.mul_zero] at id
  have cd : E^3=2*D^3 := by grind only
  by_cases d : D=0
  · rw [d] at cd
    have e : E=0 := cube_zero (by simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.mul_zero] using cd)
    dsimp [E] at e; dsimp [D] at d
    by_cases c : x.c=0
    · rw [c,Semiring.mul_zero] at d
      have b := Field.of_pow_eq_zero x.b 2 (show x.b^2=0 by grind only)
      apply nz; apply Triple.ext
      · apply cube_zero; unfold cubicNorm at h; rw [b,c] at h; grind only
      · simpa using b
      · simpa using c
    · apply no (x.b*x.c⁻¹); apply cube_ratio c; grind only
  · exact no (E*D⁻¹) (cube_ratio d cd)

def inertResidue (no : ∀ x : F, x^3≠2) : ResidueMap (Triple F) (Triple F) where
  project := id
  zero := 0
  onto b := ⟨b,rfl⟩
  zero_map := rfl
  proper h := Field.zero_ne_one (α:=F) (by have := congrArg Triple.a h; simp at this; grind only)
  sub_zero _ _ := by simp only [id_eq]; grind only
  absorbs t x h := by change x=0 at h; change t*x=0; rw [h,Semiring.mul_zero]
  invert x h := by
    change x≠0 at h
    have nz := norm_ne_of_no_root no h
    refine ⟨scalar (cubicNorm x)⁻¹ * adjugate x,?_⟩
    change (_*_)*x=1
    rw [Semiring.mul_assoc,adjugate_mul]
    have := Field.inv_mul_cancel nz
    apply Triple.ext <;> simp <;> grind only
end FieldResidues

private theorem cast_int_emod (z : Int) : ((z%p:Int):Fin p)=(z:Fin p) := by
  have h := congrArg (fun x : Int => (x:Fin p)) (Int.emod_add_ediv_mul z p)
  have zero : (p:Fin p)=0 := Fin.ext (Nat.mod_self p)
  simpa only [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_natCast,zero,Semiring.mul_zero,Semiring.add_zero] using h

private theorem dvd_of_cast_zero {z : Int} (h : (z:Fin p)=0) : (p:Int) ∣ z := by
  have pp := Nat.pos_of_ne_zero (NeZero.ne p)
  have lo := Int.emod_nonneg z (show (p:Int)≠0 by omega)
  have hi := Int.emod_lt_of_pos z (show (0:Int)<p by omega)
  let t := (z%p).toNat
  have ts : (t:Int)=z%p := Int.toNat_of_nonneg lo
  have zero := (cast_int_emod z (p:=p)).trans h
  rw [←ts,Ring.intCast_natCast] at zero
  have data := congrArg Fin.val zero; change t%p=0 at data
  rw [Nat.mod_eq_of_lt (by omega)] at data
  exact Int.dvd_of_emod_eq_zero (by omega)

/-- The kernel of coordinate reduction is exactly the principal ideal (p). -/
theorem reduce_zero_iff (x : Triple Int) : reduce p x=0 ↔
    ∃ y : Triple Int, x=y*scalar (p:Int) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := dvd_of_cast_zero (p:=p) (show (x.a:Fin p)=0 from congrArg Triple.a h)
    obtain ⟨b,hb⟩ := dvd_of_cast_zero (p:=p) (show (x.b:Fin p)=0 from congrArg Triple.b h)
    obtain ⟨c,hc⟩ := dvd_of_cast_zero (p:=p) (show (x.c:Fin p)=0 from congrArg Triple.c h)
    exact ⟨⟨a,b,c⟩,by apply Triple.ext <;> simp <;> grind only⟩
  · rintro ⟨y,rfl⟩
    have sc : reduce p (scalar (p:Int))=0 := by
      apply Triple.ext
      · change ((p:Int):Fin p)=0; rw [Ring.intCast_natCast]; exact Fin.ext (Nat.mod_self p)
      · rfl
      · rfl
    rw [reduce_mul,sc,Semiring.mul_zero]

private theorem same_membership {I : Ideal (Triple Int)} (over : I.mem (scalar (p:Int)))
    {x y : Triple Int} (same : reduce p x=reduce p y) : I.mem x ↔ I.mem y := by
  have zz : reduce p (x-y)=0 := by rw [reduce_sub,same,AddCommGroup.sub_self]
  obtain ⟨t,e⟩ := (reduce_zero_iff _).mp zz
  have diff : I.mem (x-y) := e ▸ I.mul_mem t over
  exact ⟨fun hx => by have h := I.sub_mem hx diff; rwa [show x-(x-y)=y by grind only] at h,
    fun hy => by have h := I.add_mem diff hy; rwa [show x-y+y=x by grind only] at h⟩

def reducedIdeal (I : Ideal (Triple Int)) (over : I.mem (scalar (p:Int))) : Ideal (Triple (Fin p)) where
  mem x := I.mem (lift x)
  zero_mem := (same_membership over (x:=lift 0) (y:=0) (by simp)).mpr I.zero_mem
  sub_mem {x y} hx hy := (same_membership over (x:=lift (x-y)) (y:=lift x-lift y) (by simp)).mpr (I.sub_mem hx hy)
  mul_mem t {x} hx := (same_membership over (x:=lift (t*x)) (y:=lift t*lift x) (by simp)).mpr (I.mul_mem _ hx)

private theorem reduced_mem {I : Ideal (Triple Int)} (over : I.mem (scalar (p:Int))) (x : Triple Int) :
    (reducedIdeal I over).mem (reduce p x) ↔ I.mem x := same_membership over (reduce_lift _)

private theorem reduced_prime {I : Ideal (Triple Int)} (over : I.mem (scalar (p:Int))) (prime : I.Prime)
    {x y : Triple (Fin p)} (hm : (reducedIdeal I over).mem (x*y)) :
    (reducedIdeal I over).mem x ∨ (reducedIdeal I over).mem y := by
  rw [← show reduce p (lift x*lift y) = x*y by simp] at hm
  exact prime.2 ((reduced_mem over _).mp hm)

section Factors
variable {F : Type} [Field F]

def linearFactor (r : F) : Triple F := ⟨-r,1,0⟩
def quadFactor (r : F) : Triple F := ⟨r^2,r,1⟩

private theorem linear_contained (J : Ideal (Triple F)) {r : F} (gen : J.mem (linearFactor r))
    {x : Triple F} (h : linearEval r x=0) : J.mem x := by
  let q : Triple F := ⟨x.b+r*x.c,x.c,0⟩
  have e : x=q*linearFactor r := by
    dsimp [linearEval] at h
    apply Triple.ext <;> simp [q,linearFactor] <;> grind only
  exact e ▸ J.mul_mem q gen

private theorem quad_contained (J : Ideal (Triple F)) {r : F} (gen : J.mem (quadFactor r))
    {x : Triple F} (h : quadEval r x=(0,0)) : J.mem x := by
  have a := congrArg Prod.fst h; have b := congrArg Prod.snd h
  simp only [quadEval] at a b
  have e : x=scalar x.c*quadFactor r := by apply Triple.ext <;> simp [quadFactor] <;> grind only
  exact e ▸ J.mul_mem _ gen

private theorem mixed_zero {r : F} (hr : r^3=2) : linearFactor r * quadFactor r = 0 := by
  apply Triple.ext <;> simp [linearFactor,quadFactor] <;> grind only

private theorem split_zero {r u v : F} (hr : r^3=2) (hu : u^3=2) (hv : v^3=2)
    (ru : r≠u) (rv : r≠v) (uv : u≠v) : linearFactor r * linearFactor u * linearFactor v = 0 := by
  have eq (x : F) (hx : x^3=2) (ne : r≠x) : x^2+r*x+r^2=0 := by
    have h : (r-x)*(x^2+r*x+r^2)=0 := by grind only
    exact (Field.of_mul_eq_zero h).resolve_left (fun h => ne (by grind only))
  have a := eq u hu ru; have b := eq v hv rv
  have diff : (u-v)*(u+v+r)=0 := by grind only
  have sum := (Field.of_mul_eq_zero diff).resolve_left (fun h => uv (by grind only))
  apply Triple.ext <;> simp [linearFactor] <;> grind only
end Factors

/-- The residue algebra is coordinatized by one, two, or three independent
elements of the prime field. -/
inductive Degree where | one | two | three deriving DecidableEq
def Degree.size : Degree → Nat | .one => 1 | .two => 2 | .three => 3
def Degree.carrier (p : Nat) : Degree → Type
  | .one => Fin p | .two => Fin p × Fin p | .three => Triple (Fin p)

/-- Numbering residue classes by an initial segment, with both inverse laws. -/
structure Numbering (A : Type) (n : Nat) where
  encode : A → Fin n
  decode : Fin n → A
  decode_encode : ∀ a, decode (encode a)=a
  encode_decode : ∀ i, encode (decode i)=i

private def indexPair {m n : Nat} (a : Fin m) (b : Fin n) : Fin (n*m) :=
  ⟨a.val+b.val*m,calc
    a.val+b.val*m < m+b.val*m := Nat.add_lt_add_right a.isLt _
    _ = (b.val+1)*m := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    _ ≤ n*m := Nat.mul_le_mul_right m b.isLt⟩

private def unindexPair {m n : Nat} (h : 0<m) (v : Fin (n*m)) : Fin m × Fin n :=
  (⟨v.val%m,Nat.mod_lt _ h⟩,⟨v.val/m,(Nat.div_lt_iff_lt_mul h).mpr v.isLt⟩)

private theorem unindex_index {m n : Nat} (h : 0<m) (a : Fin m) (b : Fin n) :
    unindexPair h (indexPair a b)=(a,b) := by
  apply Prod.ext <;> apply Fin.ext
  · exact (Nat.add_mul_mod_self_right ..).trans (Nat.mod_eq_of_lt a.isLt)
  · change (a.val+b.val*m)/m=b.val
    rw [Nat.add_mul_div_right _ _ h,Nat.div_eq_of_lt a.isLt,Nat.zero_add]

private theorem index_unindex {m n : Nat} (h : 0<m) (v : Fin (n*m)) :
    indexPair (unindexPair h v).1 (unindexPair h v).2=v := by
  apply Fin.ext
  exact Nat.mod_add_div' ..

/-- A residue field of degree f has exactly p^f elements. -/
def Degree.numbering (d : Degree) (p : Nat) [NeZero p] : Numbering (d.carrier p) (p^d.size) := by
  have positive := Nat.pos_of_ne_zero (NeZero.ne p)
  cases d with
  | one =>
    change Numbering (Fin p) (p^1)
    rw [Nat.pow_one]; exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  | two =>
    change Numbering (Fin p × Fin p) (p^2)
    rw [show p^2=p*p by grind only]
    exact ⟨fun x => indexPair x.1 x.2,unindexPair positive,fun x => unindex_index positive x.1 x.2,
      index_unindex positive⟩
  | three =>
    change Numbering (Triple (Fin p)) (p^3)
    rw [show p^3=(p*p)*p by grind only]
    refine ⟨fun x => indexPair x.a (indexPair x.b x.c),fun i =>
      let q := unindexPair positive i
      let s := unindexPair positive q.2
      ⟨q.1,s.1,s.2⟩,?_,?_⟩
    · intro x; simp only [unindex_index]
    · intro i; simp only [index_unindex]

structure Place (p : Nat) [NeZero p] where
  degree : Degree
  residue : ResidueMap (Triple (Fin p)) (degree.carrier p)

def Place.ideal (P : Place p) := (integralKernelMap P.residue).kernel

/-- Equality of classes modulo the actual integer ideal. -/
def Place.congruence (P : Place p) : Setoid (Triple Int) where
  r x y := P.ideal.mem (x-y)
  iseqv := by
    let f := integralKernelMap P.residue
    exact ⟨fun x => (f.sub_zero x x).mpr rfl,fun {x y} h => (f.sub_zero y x).mpr ((f.sub_zero x y).mp h).symm,
      fun {x y z} h k => (f.sub_zero x z).mpr (((f.sub_zero x y).mp h).trans ((f.sub_zero y z).mp k))⟩

/-- Exact ideal norm: the cosets of the maximal order modulo P are in
bijection with the integers from 0 to p^f−1. -/
noncomputable def Place.residueNumbering (P : Place p) :
    Numbering (Quotient P.congruence) (p^P.degree.size) := by
  let f := integralKernelMap P.residue
  let n := P.degree.numbering p
  let take : Quotient P.congruence → P.degree.carrier p :=
    Quotient.lift f.project (fun a b h => (f.sub_zero a b).mp h)
  let pick (b : P.degree.carrier p) := Classical.choose (f.onto b)
  have spec (b) : f.project (pick b)=b := Classical.choose_spec (f.onto b)
  refine ⟨fun q => n.encode (take q),fun i => Quotient.mk P.congruence (pick (n.decode i)),?_,?_⟩
  · intro q; induction q using Quotient.ind with
    | _ x =>
      change Quotient.mk P.congruence (pick (n.decode (n.encode (f.project x))))=Quotient.mk _ x
      rw [n.decode_encode]
      exact Quotient.sound ((f.sub_zero _ _).mpr (spec _))
  · intro i; change n.encode (f.project (pick (n.decode i)))=i
    rw [spec,n.encode_decode]

theorem Place.above (P : Place p) : P.ideal.Maximal ∧ P.ideal.mem (scalar (p:Int)) := by
  refine ⟨(integralKernelMap P.residue).maximal,?_⟩
  change P.residue.project (reduce p (scalar (p:Int)))=P.residue.zero
  rw [(reduce_zero_iff _).mpr ⟨1,(Semiring.one_mul _).symm⟩,P.residue.zero_map]

def linearPlace (hp : Near.IsPrime p) (r : Fin p) (hr : r^3=2) : Place p := by
  letI := fpField hp
  exact ⟨.one,linearResidue hr⟩

def quadPlace (hp : Near.IsPrime p) (r : Fin p) (hr : r^3=2) (no : ∀ x : Fin p, x^2+r*x+r^2≠0) :
    Place p := by
  letI := fpField hp
  exact ⟨.two,quadraticResidue hr no⟩

def inertPlace (hp : Near.IsPrime p) (no : ∀ x : Fin p, x^3≠2) : Place p := by
  letI := fpField hp
  exact ⟨.three,inertResidue no⟩

private theorem identify {I : Ideal (Triple Int)} (P : Place p) (prime : I.Prime)
    (over : I.mem (scalar (p:Int)))
    (inc : ∀ x, P.residue.project x=P.residue.zero → (reducedIdeal I over).mem x) : I=P.ideal :=
  (P.above.1.2 I (fun x hx => (reduced_mem over x).mp (inc _ hx)) prime.1).symm

private theorem linear_ne_linear (hp : Near.IsPrime p) {r u : Fin p} (hr : r^3=2) (hu : u^3=2)
    (neq : r≠u) : (linearPlace hp r hr).ideal ≠ (linearPlace hp u hu).ideal := by
  letI := fpField hp
  intro same
  let w := lift (linearFactor r)
  have hw : (linearPlace hp r hr).ideal.mem w := by
    change linearEval r (reduce p (lift _))=0
    rw [reduce_lift]; simp [linearEval,linearFactor]; grind only
  rw [same] at hw
  change linearEval u (reduce p (lift _))=0 at hw
  rw [reduce_lift] at hw; simp [linearEval,linearFactor] at hw; exact neq (by grind only)

private theorem linear_ne_quad (hp : Near.IsPrime p) {r : Fin p} (hr : r^3=2)
    (no : ∀ x : Fin p, x^2+r*x+r^2≠0) : (linearPlace hp r hr).ideal ≠ (quadPlace hp r hr no).ideal := by
  letI := fpField hp
  intro same
  let w := lift (linearFactor r)
  have hw : (linearPlace hp r hr).ideal.mem w := by
    change linearEval r (reduce p (lift _))=0
    rw [reduce_lift]; simp [linearEval,linearFactor]; grind only
  rw [same] at hw
  change quadEval r (reduce p (lift _))=(0,0) at hw
  rw [reduce_lift] at hw; have h := congrArg Prod.snd hw
  exact Field.zero_ne_one (α:=Fin p) (by simp [quadEval,linearFactor] at h; grind only)

private theorem identify_linear (hp : Near.IsPrime p) {I : Ideal (Triple Int)} (prime : I.Prime)
    (over : I.mem (scalar (p:Int))) {r : Fin p} (hr : r^3=2)
    (gen : (reducedIdeal I over).mem (⟨-r,1,0⟩ : Triple (Fin p))) : I=(linearPlace hp r hr).ideal := by
  letI := fpField hp
  exact identify _ prime over (fun _ h => linear_contained _ gen h)

private theorem identify_quad (hp : Near.IsPrime p) {I : Ideal (Triple Int)} (prime : I.Prime)
    (over : I.mem (scalar (p:Int))) {r : Fin p} (hr : r^3=2) (no : ∀ x : Fin p, x^2+r*x+r^2≠0)
    (gen : (reducedIdeal I over).mem (⟨r^2,r,1⟩ : Triple (Fin p))) : I=(quadPlace hp r hr no).ideal := by
  letI := fpField hp
  exact identify _ prime over (fun _ h => quad_contained _ gen h)

private theorem ramified_unique (hp : Near.IsPrime p) {r : Fin p} (hr : r^3=2)
    (nil : let t : Triple (Fin p) := ⟨-r,1,0⟩; t*t*t=0) {I : Ideal (Triple Int)}
    (prime : I.Prime) (over : I.mem (scalar (p:Int))) : I=(linearPlace hp r hr).ideal := by
  letI := fpField hp
  change linearFactor r*linearFactor r*linearFactor r=0 at nil
  have h := reduced_prime over prime (nil ▸ (reducedIdeal I over).zero_mem)
  exact identify_linear hp prime over hr (h.elim (fun hh => (reduced_prime over prime hh).elim id id) id)

private theorem mixed_injective {F : Type} [Field F] {r : F} (no : ∀ z : F, z^2+r*z+r^2≠0)
    {x : Triple F} (hl : linearEval r x=0) (hq : quadEval r x=(0,0)) : x=0 := by
  have a := congrArg Prod.fst hq; have b := congrArg Prod.snd hq
  simp only [quadEval] at a b; dsimp [linearEval] at hl
  have eq : (r^2+r*r+r^2)*x.c=0 := by grind only
  have c := (Field.of_mul_eq_zero eq).resolve_left (no r)
  apply Triple.ext <;> simp <;> grind only

private theorem split_injective {F : Type} [Field F] {r u v : F} (ru : r≠u) (rv : r≠v) (uv : u≠v)
    {x : Triple F} (a : linearEval r x=0) (b : linearEval u x=0) (c : linearEval v x=0) : x=0 := by
  dsimp [linearEval] at a b c
  have h1 : (r-u)*(x.b+x.c*(r+u))=0 := by grind only
  have h2 : (r-v)*(x.b+x.c*(r+v))=0 := by grind only
  have eq1 := (Field.of_mul_eq_zero h1).resolve_left (fun h => ru (by grind only))
  have eq2 := (Field.of_mul_eq_zero h2).resolve_left (fun h => rv (by grind only))
  have h3 : (u-v)*x.c=0 := by grind only
  have z := (Field.of_mul_eq_zero h3).resolve_left (fun h => uv (by grind only))
  apply Triple.ext <;> simp <;> grind only

/-- Distinct maximal ideals above p, each with an explicit field of residue
classes. For p>3 their intersection is precisely (p). -/
structure Decomposition (p : Nat) [NeZero p] where
  places : List (Place p)
  degrees : (places.map fun v => v.degree.size)=CubicPrimes.factorDegrees p
  distinct : (places.map Place.ideal).Nodup
  exhaustive : ∀ I : Ideal (Triple Int), I.Prime → I.mem (scalar (p:Int)) → I∈places.map Place.ideal
  unramified : 3<p → ∀ x, (∀ v ∈ places, v.ideal.mem x) → reduce p x=0

theorem Decomposition.mem_iff (D : Decomposition p) (I : Ideal (Triple Int)) :
    I∈D.places.map Place.ideal ↔ I.Maximal ∧ I.mem (scalar (p:Int)) := by
  refine ⟨?_,fun ⟨h,k⟩ => D.exhaustive I h.prime k⟩
  rintro h; obtain ⟨v,_,rfl⟩ := List.mem_map.mp h; exact v.above

theorem Decomposition.mem_iff_prime (D : Decomposition p) (I : Ideal (Triple Int)) :
    I∈D.places.map Place.ideal ↔ I.Prime ∧ I.mem (scalar (p:Int)) :=
  ⟨fun h => ⟨((D.mem_iff I).mp h).1.prime,((D.mem_iff I).mp h).2⟩,fun ⟨h,k⟩ => D.exhaustive I h k⟩

private def repeated (hp : Near.IsPrime p) (small : p=2 ∨ p=3) (r : Fin p) (hr : r^3=2)
    (nil : let t : Triple (Fin p) := ⟨-r,1,0⟩; t*t*t=0) : Decomposition p where
  places := [linearPlace hp r hr]
  degrees := by simp [CubicPrimes.factorDegrees,small,linearPlace,Degree.size]
  distinct := by simp [List.nodup_cons]
  exhaustive I prime over := by
    simp only [List.map_cons,List.map_nil,List.mem_singleton]
    exact ramified_unique hp hr nil prime over
  unramified := by omega

private def mixed (hp : Near.IsPrime p) (deg : CubicPrimes.factorDegrees p=[1,2])
    (r : Fin p) (hr : r^3=2) (no : ∀ x : Fin p, x^2+r*x+r^2≠0) : Decomposition p := by
  letI := fpField hp
  refine ⟨[linearPlace hp r hr,quadPlace hp r hr no],deg.symm,?_,?_,?_⟩
  · simpa only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_singleton,List.not_mem_nil,
      not_false_eq_true,List.nodup_nil,and_self,and_true] using linear_ne_quad hp hr no
  · intro I prime over
    have h := reduced_prime over prime ((mixed_zero hr) ▸ (reducedIdeal I over).zero_mem)
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    exact h.imp (identify_linear hp prime over hr) (identify_quad hp prime over hr no)
  · intro _ x h
    exact mixed_injective no (h (linearPlace hp r hr) (.head _)) (h (quadPlace hp r hr no) (.tail _ (.head _)))

private def inert (hp : Near.IsPrime p) (deg : CubicPrimes.factorDegrees p=[3])
    (no : ∀ x : Fin p, x^3≠2) : Decomposition p := by
  letI := fpField hp
  refine ⟨[inertPlace hp no],deg.symm,by simp [List.nodup_cons],?_,?_⟩
  · intro I prime over
    simp only [List.map_cons,List.map_nil,List.mem_singleton]
    apply identify _ prime over
    intro x hx; change x=0 at hx; exact hx ▸ (reducedIdeal I over).zero_mem
  · intro _ x h; exact h _ (.head _)

private def split (hp : Near.IsPrime p) (deg : CubicPrimes.factorDegrees p=[1,1,1])
    (r u v : Fin p) (hr : r^3=2) (hu : u^3=2) (hv : v^3=2) (ru : r≠u) (rv : r≠v) (uv : u≠v) :
    Decomposition p := by
  letI := fpField hp
  let R := linearPlace hp r hr; let U := linearPlace hp u hu; let V := linearPlace hp v hv
  refine ⟨[R,U,V],deg.symm,?_,?_,?_⟩
  · have a := linear_ne_linear hp hr hu ru; have b := linear_ne_linear hp hr hv rv
    have c := linear_ne_linear hp hu hv uv
    simp [List.nodup_cons,R,U,V,a,b,c]
  · intro I prime over
    have h := reduced_prime over prime ((split_zero hr hu hv ru rv uv) ▸ (reducedIdeal I over).zero_mem)
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    rcases h with h|h
    · exact (reduced_prime over prime h).elim (fun e => .inl (identify_linear hp prime over hr e))
        (fun e => .inr (.inl (identify_linear hp prime over hu e)))
    · exact .inr (.inr (identify_linear hp prime over hv h))
  · intro _ x h
    exact split_injective ru rv uv (h _ (.head _)) (h _ (.tail _ (.head _))) (h _ (.tail _ (.tail _ (.head _))))

private law exceptional_two : ((0:Fin 2)^3=2) ∧ (let t : Triple (Fin 2) := ⟨-0,1,0⟩; t*t*t=0)
private law exceptional_three : ((2:Fin 3)^3=2) ∧ (let t : Triple (Fin 3) := ⟨-2,1,0⟩; t*t*t=0)

/-- For every prime, the computed polynomial degrees are exactly the residue
degrees of all maximal ideals of ℤ[∛2] above p. The two ramified primes each
give a single ideal with residue field Fp. -/
theorem prime_ideal_classification (hp : Near.IsPrime p) : Nonempty (Decomposition p) := by
  by_cases small : p=2 ∨ p=3
  · rcases small with rfl|rfl
    · exact ⟨repeated hp (.inl rfl) 0 exceptional_two.1 exceptional_two.2⟩
    · exact ⟨repeated hp (.inr rfl) 2 exceptional_three.1 exceptional_three.2⟩
  have big : 3<p := by have := hp.1; omega
  rcases CubicPrimes.classify hp big with ⟨deg,r,fac,no⟩ | ⟨deg,no⟩ | ⟨deg,r,u,v,ru,rv,uv,_,roots⟩
  · have h := fac r; rw [AddCommGroup.sub_self,Semiring.zero_mul] at h
    exact ⟨mixed hp deg r (by grind only) no⟩
  · exact ⟨inert hp deg no⟩
  · exact ⟨split hp deg r u v ((roots r).mpr (.inl rfl)) ((roots u).mpr (.inr (.inl rfl)))
      ((roots v).mpr (.inr (.inr rfl))) ru rv uv⟩

#print axioms prime_ideal_classification

namespace Ideal
variable {A : Type} [CommRing A]

/-- The ordinary product is the smallest ideal containing all pairwise products. -/
def product (I J : Ideal A) : Ideal A where
  mem x := ∀ K : Ideal A, (∀ a b, I.mem a → J.mem b → K.mem (a*b)) → K.mem x
  zero_mem K _ := K.zero_mem
  sub_mem hx hy K h := K.sub_mem (hx K h) (hy K h)
  mul_mem z {_} hx K h := K.mul_mem z (hx K h)

theorem product_pair (I J : Ideal A) {a b : A} (ha : I.mem a) (hb : J.mem b) :
    (product I J).mem (a*b) := fun _ h => h a b ha hb

def whole : Ideal A where
  mem _ := True
  zero_mem := True.intro
  sub_mem _ _ := True.intro
  mul_mem _ {_} _ := True.intro

def listProduct : List (Ideal A) → Ideal A
  | [] => whole
  | I::t => product I (listProduct t)

private theorem comaximal {I J : Ideal A} (mi : I.Maximal) (mj : J.Maximal) (neq : I≠J) :
    ∃ y, J.mem y ∧ I.mem (1-y) := by
  let S : Ideal A := {
    mem := fun x => ∃ y, J.mem y ∧ I.mem (x-y)
    zero_mem := ⟨0,J.zero_mem,by simpa only [AddCommGroup.sub_self] using I.zero_mem⟩
    sub_mem := by
      rintro x y ⟨a,ja,ia⟩ ⟨b,jb,ib⟩; exact ⟨a-b,J.sub_mem ja jb,
        (show x-y-(a-b)=(x-a)-(y-b) by grind only) ▸ I.sub_mem ia ib⟩
    mul_mem := by
      rintro t x ⟨a,ja,ia⟩
      exact ⟨t*a,J.mul_mem t ja,(show t*x-t*a=t*(x-a) by grind only) ▸ I.mul_mem t ia⟩ }
  have si (x) (hx : I.mem x) : S.mem x := ⟨0,J.zero_mem,by rwa [show x-0=x by grind only]⟩
  have sj (x) (hx : J.mem x) : S.mem x := ⟨x,hx,by simpa only [AddCommGroup.sub_self] using I.zero_mem⟩
  exact Classical.byContradiction (fun no : ¬S.mem 1 => neq ((mi.2 S si no).trans (mj.2 S sj no).symm))

private theorem avoid (I : Ideal A) (mi : I.Maximal) (L : List (Ideal A))
    (good : ∀ J∈L, J.Maximal ∧ I≠J) : ∃ y, (listProduct L).mem y ∧ I.mem (1-y) := by
  induction L with
  | nil => exact ⟨1,True.intro,by simpa only [AddCommGroup.sub_self] using I.zero_mem⟩
  | cons J t ih =>
    obtain ⟨mj,neq⟩ := good J (.head _)
    obtain ⟨u,ju,iu⟩ := comaximal mi mj neq
    obtain ⟨v,tv,iv⟩ := ih (fun K h => good K (.tail _ h))
    exact ⟨u*v,product_pair _ _ ju tv,
      (show 1-u*v=(1-u)+u*(1-v) by grind only) ▸ I.add_mem iu (I.mul_mem _ iv)⟩

/-- Pairwise distinct maximal ideals are comaximal, so their ordinary product
equals their intersection. -/
theorem listProduct_iff (L : List (Ideal A)) (distinct : L.Nodup) (maximal : ∀ I∈L, I.Maximal) (x : A) :
    (listProduct L).mem x ↔ ∀ I∈L, I.mem x := by
  induction L with
  | nil => simp [listProduct,whole]
  | cons I t ih =>
    have ⟨notin,tail⟩ := List.nodup_cons.mp distinct
    have mt := fun J (h : J∈t) => maximal J (.tail _ h)
    have eq := ih tail mt
    constructor
    · intro h J j
      rcases List.mem_cons.mp j with rfl | member
      · exact h _ (fun a b ha _ => (CommSemiring.mul_comm a b) ▸ J.mul_mem b ha)
      · exact eq.mp (h _ (fun a _ _ hb => (listProduct t).mul_mem a hb)) J member
    · intro h
      have hi := h I (.head _)
      have ht := eq.mpr (fun J hJ => h J (.tail _ hJ))
      obtain ⟨u,tu,iu⟩ := avoid I (maximal I (.head _)) t (fun J hJ =>
        ⟨mt J hJ,fun e => notin (e ▸ hJ)⟩)
      have sum := (product I (listProduct t)).add_mem (product_pair _ _ hi tu) (product_pair _ _ iu ht)
      exact (show x*u+(1-u)*x=x by grind only) ▸ sum
end Ideal

/-- At every unramified rational prime, the product of the listed distinct
maximal ideals, each with exponent one, equals the principal ideal (p). -/
theorem unramified_factorization (D : Decomposition p) (big : 3<p) (x : Triple Int) :
    (Ideal.listProduct (D.places.map Place.ideal)).mem x ↔ ∃ y, x=y*scalar (p:Int) := by
  rw [←reduce_zero_iff,Ideal.listProduct_iff _ D.distinct (fun I h => ((D.mem_iff I).mp h).1)]
  refine ⟨fun h => D.unramified big x (fun v hv => h v.ideal (List.mem_map.mpr ⟨v,hv,rfl⟩)),?_⟩
  rintro z I hI
  obtain ⟨y,hy⟩ := (reduce_zero_iff x).mp z
  exact hy ▸ I.mul_mem y ((D.mem_iff I).mp hI).2

#print axioms unramified_factorization

namespace Ideal
variable {A : Type} [CommRing A]
def principal (s : A) : Ideal A where
  mem x := ∃ y, x=y*s
  zero_mem := ⟨0,(Semiring.zero_mul _).symm⟩
  sub_mem := by rintro a b ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x-y,by grind only⟩
  mul_mem := by rintro t a ⟨x,rfl⟩; exact ⟨t*x,(Semiring.mul_assoc ..).symm⟩

theorem principal_product (u v : A) : product (principal u) (principal v) = principal (u*v) := by
  apply Ideal.ext; intro x
  constructor
  · intro h; apply h; rintro a b ⟨y,rfl⟩ ⟨z,rfl⟩; exact ⟨y*z,by grind only⟩
  · rintro ⟨t,rfl⟩
    rw [←Semiring.mul_assoc]
    exact product_pair _ _ ⟨t,rfl⟩ ⟨1,(Semiring.one_mul _).symm⟩

theorem principal_unit (a u v : A) (hu : u*v=1) : principal (a*u) = principal a := by
  apply Ideal.ext; intro x
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨t*u,by grind only⟩
  · rintro ⟨t,rfl⟩; exact ⟨t*v,by grind only⟩
end Ideal

private theorem image_principal (u x : Triple Int) :
    (Ideal.principal u).mem x ↔ NonCM.PureCubic.principalIdeal (toCubicField u) (toCubicField x) := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨toCubicField t,⟨t.a,t.b,t.c,rfl⟩,by rw [toCubicField_mul,CommSemiring.mul_comm]⟩
  · rintro ⟨z,⟨a,b,c,rfl⟩,h⟩
    refine ⟨⟨a,b,c⟩,toCubicField_injective ?_⟩
    rwa [toCubicField_mul,CommSemiring.mul_comm]

private theorem cast_zero_iff (z : Int) : (z:Fin p)=0 ↔ (p:Int) ∣ z := by
  refine ⟨dvd_of_cast_zero,?_⟩
  rintro ⟨t,rfl⟩
  rw [Ring.intCast_mul,Ring.intCast_natCast,show (p:Fin p)=0 from Fin.ext (Nat.mod_self p),Semiring.zero_mul]

def placeTwo : Place 2 := linearPlace (by decide) 0 exceptional_two.1
def placeThree : Place 3 := linearPlace (by decide) 2 exceptional_three.1

theorem placeTwo_principal : placeTwo.ideal=Ideal.principal (alpha : Triple Int) := by
  apply Ideal.ext; intro x
  rw [image_principal,show toCubicField (alpha : Triple Int) = NonCM.PureCubic.alpha by decide]
  change _ ↔ NonCM.PureCubic.principalIdeal NonCM.PureCubic.alpha (NonCM.PureCubic.ofInts x.a x.b x.c)
  rw [NonCM.PureCubic.alpha_ideal_coordinates]
  change (x.a:Fin 2)+(x.b:Fin 2)*0+(x.c:Fin 2)*0^2=0 ↔ _
  apply Iff.trans _ (cast_zero_iff (p:=2) x.a); grind only

theorem placeThree_principal : placeThree.ideal=Ideal.principal (1+(alpha : Triple Int)) := by
  apply Ideal.ext; intro x
  rw [image_principal,toCubicField_add,toCubicField_one,show toCubicField (alpha : Triple Int) = NonCM.PureCubic.alpha by decide]
  change _ ↔ NonCM.PureCubic.principalIdeal (1+NonCM.PureCubic.alpha) (NonCM.PureCubic.ofInts x.a x.b x.c)
  rw [NonCM.PureCubic.shifted_ideal_coordinates]
  apply Iff.trans _ (cast_zero_iff (p:=3) (x.a-x.b+x.c))
  rw [Ring.intCast_add,Ring.intCast_sub]
  change (x.a:Fin 3)+(x.b:Fin 3)*2+(x.c:Fin 3)*2^2=0 ↔ _
  have neg : (2:Fin 3) = -1 := by decide
  rw [neg]; grind only

/-- Each exceptional prime is the cube of its unique prime ideal. -/
theorem ramified_factorizations :
    Ideal.product (Ideal.product placeTwo.ideal placeTwo.ideal) placeTwo.ideal=Ideal.principal (scalar (2:Int)) ∧
    Ideal.product (Ideal.product placeThree.ideal placeThree.ideal) placeThree.ideal=Ideal.principal (scalar (3:Int)) := by
  rw [placeTwo_principal,placeThree_principal]
  repeat rw [Ideal.principal_product]
  constructor
  · rfl
  · let u : Triple Int := ⟨1,1,1⟩
    let v : Triple Int := ⟨-1,1,0⟩
    have e : (1+alpha)*(1+alpha)*(1+alpha)=scalar (3:Int)*u := by decide +revert
    exact e ▸ Ideal.principal_unit (scalar (3:Int)) u v (by decide +revert)

theorem unique_over_two (I : Ideal (Triple Int)) :
    I.Prime ∧ I.mem (scalar (2:Int)) ↔ I=placeTwo.ideal :=
  ⟨fun ⟨prime,over⟩ => ramified_unique (by decide) exceptional_two.1 exceptional_two.2 prime over,
    fun e => e ▸ ⟨placeTwo.above.1.prime,placeTwo.above.2⟩⟩

theorem unique_over_three (I : Ideal (Triple Int)) :
    I.Prime ∧ I.mem (scalar (3:Int)) ↔ I=placeThree.ideal :=
  ⟨fun ⟨prime,over⟩ => ramified_unique (by decide) exceptional_three.1 exceptional_three.2 prime over,
    fun e => e ▸ ⟨placeThree.above.1.prime,placeThree.above.2⟩⟩

#print axioms ramified_factorizations
end RH.ERH.CubicPrimeIdeals
