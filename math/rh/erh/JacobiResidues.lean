import erh.EisensteinRay
import erh.CubicPrimes

/-! The integer-coordinate congruences of a cubic Jacobi sum. Pairing x with
1−x isolates its middle term modulo two. All calculations take place in the
actual Eisenstein integer coordinates. -/

set_option autoImplicit false
namespace RH.ERH
open Lean.Grind Std Kernel.Operators

attribute [local instance] Semiring.natCast Ring.intCast

/-- The exponent records a cubic character on nonzero residues. Its value
at field zero is treated separately when forming Eisenstein sums. -/
structure CubicResidueCharacter (p : Nat) [NeZero p] where
  exponent : Fin p → Fin 3
  atZero : exponent 0 = 0
  atOne : exponent 1 = 0
  mapMul : ∀ {a b}, a ≠ 0 → b ≠ 0 → exponent (a*b) = exponent a + exponent b

def rootOfExponent (t : Fin 3) : Eisenstein :=
  match t.val with
  | 0 => Eisenstein.one
  | 1 => Eisenstein.omegaElt
  | _ => ⟨-1,-1⟩

law rootOfExponent_add : ∀ a b : Fin 3,
    Eisenstein.mul (rootOfExponent a) (rootOfExponent b) = rootOfExponent (a+b)

namespace CubicResidueCharacter
variable {p : Nat} [NeZero p] (χ : CubicResidueCharacter p)

def value (x : Fin p) : Eisenstein := if x = 0 then Eisenstein.zero else rootOfExponent (χ.exponent x)

def term (x : Fin p) : Eisenstein := Eisenstein.mul (χ.value x) (χ.value (1-x))

end CubicResidueCharacter

def eisensteinJacobi {p : Nat} [NeZero p] (χ : CubicResidueCharacter p) : Eisenstein :=
  ⟨listSum (fun x => (χ.term x).a) (List.finRange p),listSum (fun x => (χ.term x).b) (List.finRange p)⟩

private theorem involution_perm {p : Nat} (f : Fin p → Fin p) (inv : ∀ x, f (f x) = x) :
    ((List.finRange p).map f).Perm (List.finRange p) := by
  have inj {a b : Fin p} (h : f a = f b) : a = b := (inv a).symm.trans ((congrArg f h).trans (inv b))
  apply (List.perm_ext_iff_of_nodup
    (List.pairwise_map.mpr ((List.nodup_finRange p).imp fun h e => h (inj e))) (List.nodup_finRange p)).mpr
  intro x
  simp only [List.mem_finRange, iff_true, List.mem_map]
  exact ⟨f x,True.intro,inv x⟩

private theorem single_sum {I : Type} [DecidableEq I] (i : I) (a : Int) (xs : List I) (hd : xs.Nodup) :
    listSum (fun j => if j=i then a else 0) xs = if i ∈ xs then a else 0 := by
  induction xs with
  | nil => simp [listSum]
  | cons j xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hd
    rw [listSum, ih tail]
    by_cases e : j=i
    · subst j; simp [fresh]
    · simp [e,Ne.symm e]

private theorem reflected_sum_mod_two {p : Nat} (f : Fin p → Int) (r : Fin p → Fin p)
    (inv : ∀ x, r (r x) = x) (symm : ∀ x, f (r x) = f x) (mid : Fin p)
    (unique : ∀ x, r x=x ↔ x=mid) : listSum f (List.finRange p) % 2 = f mid % 2 := by
  let g (x : Fin p) : Int := if x.val < (r x).val then f x else 0
  let h (x : Fin p) : Int := if x=mid then f mid else 0
  have terms (x : Fin p) : f x = (g x + g (r x)) + h x := by
    simp only [g,h,inv,symm]
    by_cases e : x=mid
    · rw [(unique x).mpr e,e]; simp
    · have ne := mt (unique x).mp e
      have va : (r x).val ≠ x.val := fun he => ne (Fin.ext he)
      by_cases lt : x.val < (r x).val
      · simp [lt,show ¬(r x).val < x.val by omega,e]
      · simp [lt,show (r x).val < x.val by omega,e]
  let xs := List.finRange p
  have perm : listSum (fun x => g (r x)) xs = listSum g xs :=
    (listSum_map _ _ _).symm.trans (listSum_perm _ (involution_perm r inv))
  have fixed : listSum h xs = f mid := by
    rw [show listSum h xs = _ from single_sum mid (f mid) xs (List.nodup_finRange _),
      ite_eq_left (List.mem_finRange _)]
  have hs := listSum_congr_on (xs:=xs) (fun x _ => terms x)
  rw [listSum_add,listSum_add,perm,fixed] at hs
  change listSum f xs % 2 = _
  omega

/-- Modulo 2 the Jacobi sum J(χ,χ) is χ(2), including its actual
Eisenstein coordinates. This follows from the unique fixed point of x↦1−x. -/
theorem jacobi_mod_two {p : Nat} [NeZero p] (hp : Near.IsPrime p) (odd : p%2=1)
    (χ : CubicResidueCharacter p) :
    (eisensteinJacobi χ).a % 2 = (χ.value 2).a % 2 ∧
    (eisensteinJacobi χ).b % 2 = (χ.value 2).b % 2 := by
  let t : Fin p := (((p+1)/2 : Nat) : Fin p)
  have htwo : (2:Fin p)*t = 1 := by
    have eq := congrArg (fun n : Nat => (n:Fin p)) (show 2*((p+1)/2)=p+1 by omega)
    have pp : (p:Fin p)=0 := Fin.ext (Nat.mod_self _)
    simpa only [t,Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_one,
      show ((2:Nat):Fin p)=2 from rfl,pp,AddCommMonoid.zero_add] using eq
  have ne : (1:Fin p) ≠ 0 := fun e => by
    have h := congrArg Fin.val e; change 1%p=0 at h; rw [Nat.mod_eq_of_lt hp.1] at h; contradiction
  have nt : t ≠ 0 := fun e => ne (htwo.symm.trans (by rw [e,Semiring.mul_zero]))
  have n2 : (2:Fin p) ≠ 0 := fun e => ne (htwo.symm.trans (by rw [e,Semiring.zero_mul]))
  have uniq (x : Fin p) : 1-x=x ↔ x=t := by
    constructor
    · intro h
      have eq : 2*x=1 := by grind only
      have mul := congrArg (t * ·) eq
      grind only
    · rintro rfl; grind only
  have e := χ.mapMul n2 nt
  rw [htwo,χ.atOne] at e
  have ex : χ.exponent t + χ.exponent t = χ.exponent 2 := by
    have rule : ∀ a b : Fin 3, 0 = a+b → b+b = a := by decide
    exact rule _ _ e
  have m : χ.term t = χ.value 2 := by
    rw [CubicResidueCharacter.term,(uniq t).mpr rfl]
    simp only [CubicResidueCharacter.value,ite_eq_right nt,ite_eq_right n2,rootOfExponent_add,ex]
  have coord (f : Eisenstein → Int) :
      listSum (fun x => f (χ.term x)) (List.finRange p) % 2 = f (χ.value 2) % 2 := by
    rw [← m]
    apply reflected_sum_mod_two _ (fun x => 1-x) (fun _ => by grind only) _ t uniq
    intro x
    unfold CubicResidueCharacter.term
    rw [show (1-(1-x):Fin p)=x by grind only,Eisenstein.mul_comm]
  exact ⟨coord Eisenstein.a,coord Eisenstein.b⟩

/-- Inversion pairs the exponents of all nonzero residues with their
negatives; their sum in the cyclic group of order three is zero. -/
theorem exponent_sum_zero {p : Nat} [NeZero p] (hp : Near.IsPrime p) (χ : CubicResidueCharacter p) :
    listSum χ.exponent (List.finRange p) = 0 := by
  let inv (x : Fin p) := if x=0 then 0 else x^(p-2)
  have one_ne : (1:Fin p) ≠ 0 := fun eq => by
    have h := congrArg Fin.val eq; change 1%p=0 at h; rw [Nat.mod_eq_of_lt hp.1] at h; contradiction
  have hi {x : Fin p} (nz : x ≠ 0) : inv x*x=1 := by
    rw [show inv x=x^(p-2) from ite_eq_right nz, ← Semiring.pow_succ,
      show p-2+1 = p-1 by have := hp.1; omega]
    exact CubicPrimes.fermat hp nz
  have inv_nz {x : Fin p} (nz : x≠0) : inv x≠0 := fun h => one_ne <| (hi nz).symm.trans (by rw [h,Semiring.zero_mul])
  have invol (x : Fin p) : inv (inv x)=x := by
    by_cases nz : x=0
    · simp [nz,inv]
    · have h := hi nz
      have m := hi (inv_nz nz)
      calc _ = inv (inv x)*(inv x*x) := by rw [h,Semiring.mul_one]
           _ = x := by rw [←Semiring.mul_assoc,m,Semiring.one_mul]
  have neg (x : Fin p) : χ.exponent x+χ.exponent (inv x) = 0 := by
    by_cases nz : x=0
    · simp [nz,inv,χ.atZero]
    · rw [show χ.exponent x + χ.exponent (inv x) = χ.exponent (inv x) + χ.exponent x by grind only,←χ.mapMul (inv_nz nz) nz,hi nz,χ.atOne]
  let xs := List.finRange p
  have perm : listSum (fun x => χ.exponent (inv x)) xs = listSum χ.exponent xs :=
    (listSum_map _ _ _).symm.trans (listSum_perm _ (involution_perm inv invol))
  have e := listSum_congr_on (xs:=xs) (fun x _ => neg x)
  rw [listSum_add,perm,listSum_zero] at e
  exact (show ∀ x : Fin 3, x+x=0 → x=0 by decide) _ e

private theorem coord_three (a b : Fin 3) :
    let z := Eisenstein.mul (rootOfExponent a) (rootOfExponent b)
    (z.a : Fin 3) = 1-(a+b) ∧ (z.b : Fin 3)=a+b := by
  have h : ∀ a b : Fin 3, let z := Eisenstein.mul (rootOfExponent a) (rootOfExponent b)
      (z.a : Fin 3) = 1-(a+b) ∧ (z.b : Fin 3)=a+b := by decide
  exact h a b

/-- For p ≡ 1 mod 3 the Jacobi sum has coordinates −1,0 modulo
three. Thus its primary associate is fixed up to the specified sign. -/
theorem jacobi_primary {p : Nat} [NeZero p] (hp : Near.IsPrime p) (cls : p%3=1)
    (χ : CubicResidueCharacter p) :
    ((eisensteinJacobi χ).a : Fin 3) = -1 ∧ ((eisensteinJacobi χ).b : Fin 3) = 0 := by
  let xs := List.finRange p
  let d (n x : Fin p) : Int := if x=n then 1 else 0
  let support (x : Fin p) : Int := 1 + -(d 0 x) + -(d 1 x)
  let exp (x : Fin p) := χ.exponent x + χ.exponent (1-x)
  have one_ne : (1:Fin p)≠0 := fun eq => by
    have h := congrArg Fin.val eq; change 1%p=0 at h; rw [Nat.mod_eq_of_lt hp.1] at h; contradiction
  have vals (x : Fin p) :
      ((χ.term x).a : Fin 3) = (support x : Fin 3) + -(exp x) ∧ ((χ.term x).b : Fin 3) = exp x := by
    by_cases e : x=0
    · subst x
      simp only [exp,support,d,CubicResidueCharacter.term,CubicResidueCharacter.value,
        show (1-0:Fin p)=1 by grind only,ite_eq_right one_ne,ite_eq_right (Ne.symm one_ne),
        χ.atZero,χ.atOne,Eisenstein.mul,Eisenstein.zero]
      decide
    by_cases o : x=1
    · subst x
      simp only [exp,support,d,CubicResidueCharacter.term,CubicResidueCharacter.value,
        AddCommGroup.sub_self,ite_eq_right one_ne,χ.atZero,χ.atOne,Eisenstein.mul,Eisenstein.zero]
      decide
    have n : 1-x ≠ 0 := fun h => o (by grind only)
    have h := coord_three (χ.exponent x) (χ.exponent (1-x))
    unfold CubicResidueCharacter.term CubicResidueCharacter.value
    rw [ite_eq_right e,ite_eq_right n]
    simpa only [d,support,ite_eq_right e,ite_eq_right o,exp,Int.neg_zero,Int.add_zero,Ring.intCast_one,
      AddCommGroup.sub_eq_add_neg] using h
  have perm : listSum (fun x => χ.exponent (1-x)) xs = listSum χ.exponent xs :=
    (listSum_map _ _ _).symm.trans (listSum_perm _ (involution_perm (fun x => 1-x) (fun _ => by grind only)))
  have nt : listSum exp xs = 0 := by
    unfold exp
    rw [listSum_add,perm,exponent_sum_zero hp χ,AddCommMonoid.zero_add]
  have negSum {A : Type} [CommRing A] (f : Fin p → A) :
      listSum (fun i => -(f i)) xs = -(listSum f xs) := by
    have e := listSum_congr_on (xs:=xs) (fun i _ => show f i + -(f i) = 0 by grind only)
    rw [listSum_add,listSum_zero] at e
    grind only
  have hd (n : Fin p) : listSum (d n) xs = 1 :=
    (single_sum n 1 xs (List.nodup_finRange _)).trans (ite_eq_left (List.mem_finRange _))
  have supportSum : listSum support xs = (p:Int)-2 := by
    unfold support
    rw [listSum_add,listSum_add,negSum,negSum,hd,hd,listSum_const,List.length_finRange]
    grind only
  have cast (f : Fin p → Int) : ((listSum f xs : Int) : Fin 3) = listSum (fun x => (f x : Fin 3)) xs :=
    (listSum_hom (fun z : Int => (z : Fin 3)) Ring.intCast_zero Ring.intCast_add f xs).symm
  have sm : ((p : Nat) : Fin 3) = 1 := Fin.ext cls
  change ((listSum (fun x => (χ.term x).a) xs : Int) : Fin 3) = -1 ∧ _
  constructor
  · rw [cast,listSum_congr_on (fun x _ => (vals x).1),listSum_add,negSum,nt,←cast,supportSum,
      Ring.intCast_sub,Ring.intCast_natCast,sm]
    decide
  · change ((listSum (fun x => (χ.term x).b) xs : Int) : Fin 3) = 0
    rw [cast,listSum_congr_on (fun x _ => (vals x).2),nt]

/-- Cubic reciprocity at the fixed numerator 2 on a primary Jacobi
generator. Both sides are defined independently, by a ray congruence
modulo six and by the multiplicative character over F_p. -/
theorem jacobi_ray_at_two {p : Nat} [NeZero p] (hp : Near.IsPrime p) (cls : p%3=1)
    (odd : p%2=1) (χ : CubicResidueCharacter p) :
    Eisenstein.rayChar (eisensteinJacobi χ) = χ.exponent 2 := by
  obtain ⟨a,b⟩ := jacobi_primary hp cls χ
  have eq3 : Eisenstein.reduce 3 (eisensteinJacobi χ) = (-1,0) := Prod.ext a b
  obtain ⟨ha,hb⟩ := jacobi_mod_two hp odd χ
  have cast {x y : Int} (h : x % 2 = y % 2) : (x : Fin 2) = (y : Fin 2) := by
    rw [← IsCharP.intCast_emod (p:=2) (x:=x), ← IsCharP.intCast_emod (p:=2) (x:=y)]
    exact congrArg (fun z : Int => (z : Fin 2)) h
  have two : (2:Fin p) ≠ 0 := fun h => by
    have e := congrArg Fin.val h
    change 2 % p = 0 at e
    have hp3 : 2 < p := by have := hp.1; omega
    rw [Nat.mod_eq_of_lt hp3] at e; contradiction
  have eq2 : Eisenstein.reduce 2 (eisensteinJacobi χ) = Eisenstein.reduce 2 (χ.value 2) :=
    Prod.ext (cast ha) (cast hb)
  rw [Eisenstein.rayChar,eq2,eq3,CubicResidueCharacter.value,ite_eq_right two]
  generalize χ.exponent 2 = t
  revert t
  decide

end RH.ERH
