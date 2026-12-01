import erh.EisensteinRay

/-! Euclidean division and principal ideals in ℤ[ω]. -/

set_option autoImplicit false
namespace RH.ERH.Eisenstein

open Lean.Grind Std

private theorem nearest (x d : Int) (pos : 0<d) :
    ∃ t : Int, -d ≤ 2*(x-d*t) ∧ 2*(x-d*t) ≤ d := by
  let k := x / d
  let r := x % d
  have div : d*k+r=x := Int.mul_ediv_add_emod x d
  have lo : 0≤r := Int.emod_nonneg x (by omega)
  have hi : r<d := Int.emod_lt_of_pos x pos
  by_cases small : 2*r≤d
  · exact ⟨k,by omega,by omega⟩
  · refine ⟨k+1,?_,?_⟩ <;> rw [Int.mul_add,Int.mul_one] <;> omega

private law rounded_norm (d x y : Int) (hx : -d ≤ 2*x ∧ 2*x ≤ d)
    (hy : -d ≤ 2*y ∧ 2*y ≤ d) : 4*(x*x-x*y+y*y) ≤ 3*(d*d)

/-- Rounding each coordinate of z conjugate(w)/N(w) supplies an
Eisenstein quotient q with 4 N(z−qw) ≤ 3 N(w). -/
theorem euclidean_division (z w : Eisenstein) (nw : w ≠ zero) :
    ∃ q : Eisenstein, 4*norm (sub z (mul q w)) ≤ 3*norm w := by
  let d := norm w
  let u := mul z (conj w)
  have pos : 0<d := norm_pos nw
  obtain ⟨s,slo,shi⟩ := nearest u.a d pos
  obtain ⟨t,tlo,thi⟩ := nearest u.b d pos
  let q : Eisenstein := ⟨s,t⟩
  let r := sub z (mul q w)
  have transfer : norm r * d =
      (u.a-d*s)*(u.a-d*s)-(u.a-d*s)*(u.b-d*t)+(u.b-d*t)*(u.b-d*t) := by
    dsimp [r,q,u,d,norm,sub,mul,conj]
    grind only
  have bound := rounded_norm d (u.a-d*s) (u.b-d*t) ⟨slo,shi⟩ ⟨tlo,thi⟩
  rw [← transfer] at bound
  refine ⟨q,Int.le_of_mul_le_mul_right (a:=d) ?_ pos⟩
  change 4*norm r*d ≤ 3*d*d
  grind only

/-- An integral ideal, expressed as its carrier and the three ideal laws. -/
structure Ideal where
  mem : Eisenstein → Prop
  zero_mem : mem zero
  sub_mem : ∀ {x y}, mem x → mem y → mem (sub x y)
  mul_mem : ∀ x {y}, mem y → mem (mul x y)

namespace Ideal

/-- The multiples of a are exactly the elements of the ideal. -/
def GeneratedBy (I : Ideal) (a : Eisenstein) : Prop :=
  ∀ x, I.mem x ↔ ∃ k, x = mul k a

/-- Every nonzero ideal of ℤ[ω] is principal. Minimizing its positive
integer norm and dividing any other ideal element forces the remainder
to vanish. -/
theorem exists_generator (I : Ideal) (nonzero : ∃ x, I.mem x ∧ x ≠ zero) :
    ∃ a, a ≠ zero ∧ I.GeneratedBy a := by
  have descend (n : Nat) (a : Eisenstein) (ha : I.mem a) (nz : a ≠ zero)
      (size : (norm a).toNat = n) : ∃ g, g ≠ zero ∧ I.GeneratedBy g := by
    induction n using Nat.strongRecOn generalizing a with
    | ind n ih =>
      by_cases divides : ∀ x, I.mem x → ∃ k, x = mul k a
      · exact ⟨a,nz,fun x => ⟨divides x,fun ⟨k,e⟩ => e ▸ I.mul_mem k ha⟩⟩
      · apply Classical.byContradiction; intro none
        apply divides
        intro x hx
        obtain ⟨q,sm⟩ := euclidean_division x a nz
        let r := sub x (mul q a)
        have inside : I.mem r := I.sub_mem hx (I.mul_mem q ha)
        by_cases rez : r=zero
        · refine ⟨q,?_⟩
          have h₁ := congrArg Eisenstein.a rez
          have h₂ := congrArg Eisenstein.b rez
          change x.a - (mul q a).a = 0 at h₁
          change x.b - (mul q a).b = 0 at h₂
          exact Eisenstein.ext (by omega) (by omega)
        · have rp := norm_pos rez
          have ap := norm_pos nz
          change 4*norm r ≤ 3*norm a at sm
          exact (none (ih (norm r).toNat (by omega) r inside rez rfl)).elim
  obtain ⟨x,hx,nz⟩ := nonzero
  exact descend _ x hx nz rfl

/-- Equality of ideals is equality of membership predicates. -/
@[ext] theorem ext {I J : Ideal} (eq : ∀ z, I.mem z ↔ J.mem z) : I = J := by
  cases I; cases J
  congr
  funext x
  exact propext (eq x)

/-- The integral ideal (a), including a=0. -/
def principal (a : Eisenstein) : Ideal where
  mem z := ∃ k, z = mul k a
  zero_mem := ⟨zero,by ext <;> simp [zero,mul]⟩
  sub_mem := by
    rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩
    exact ⟨sub k l,by ext <;> dsimp [sub,mul] <;> grind only⟩
  mul_mem := by
    rintro x _ ⟨k,rfl⟩
    exact ⟨mul x k,(mul_assoc ..).symm⟩

@[ton_law] theorem principal_generated (a : Eisenstein) : (principal a).GeneratedBy a :=
  fun _ => Iff.rfl

theorem GeneratedBy.eq_principal {I : Ideal} {a : Eisenstein} (gen : I.GeneratedBy a) :
    I = principal a := Ideal.ext gen

theorem GeneratedBy.mem {I : Ideal} {a : Eisenstein} (gen : I.GeneratedBy a) : I.mem a :=
  (gen a).mpr ⟨one,(one_mul a).symm⟩

/-- Product of ideals from its universal property. It is the smallest ideal
containing every pairwise product of an element of I and an element of J. -/
def product (I J : Ideal) : Ideal where
  mem x := ∀ K : Ideal, (∀ i, I.mem i → ∀ j, J.mem j → K.mem (mul i j)) → K.mem x
  zero_mem K _ := K.zero_mem
  sub_mem x y K le := K.sub_mem (x K le) (y K le)
  mul_mem := by intro x z hz K pair; exact K.mul_mem x (hz K pair)

theorem GeneratedBy.product {I J : Ideal} {a b : Eisenstein}
    (ha : I.GeneratedBy a) (hb : J.GeneratedBy b) : (product I J).GeneratedBy (mul a b) := by
  intro z
  constructor
  · intro member
    apply member (principal (mul a b))
    intro x hx y hy
    obtain ⟨k,rfl⟩ := (ha x).mp hx
    obtain ⟨l,rfl⟩ := (hb y).mp hy
    exact ⟨mul k l,by simp only [mul_assoc]; rw [← mul_assoc a l,mul_comm a l,mul_assoc]⟩
  · rintro ⟨k,rfl⟩ K pairs
    exact K.mul_mem k (pairs a ha.mem b hb.mem)

/-- All generators of the same nonzero ideal differ by one of the six
global units. The divisibility in both directions forces the intervening
norms to multiply to one. -/
theorem associate_generators {I : Ideal} {a b : Eisenstein} (az : a≠zero)
    (ha : I.GeneratedBy a) (hb : I.GeneratedBy b) :
    ∃ u : Fin 6, b = mul (unitOf u) a := by
  obtain ⟨c,hc⟩ := (ha b).mp hb.mem
  obtain ⟨d,hd⟩ := (hb a).mp ha.mem
  have pa := norm_pos az
  have ec := congrArg norm hc
  have ed := congrArg norm hd
  rw [norm_mul] at ec ed
  have cnz : c ≠ zero := by
    intro h; rw [h] at ec
    change norm b = 0*norm a at ec
    grind only
  have dnz : d ≠ zero := by
    intro h; rw [h] at ed
    change norm a = 0*norm b at ed
    grind only
  have pc := norm_pos cnz
  have pd := norm_pos dnz
  have cd : norm c * norm d = 1 := Int.eq_of_mul_eq_mul_left (show norm a≠0 by omega)
    (show norm a*(norm c*norm d) = norm a*1 by rw [ec] at ed; grind only)
  have c1 : norm c = 1 := by
    have le := Int.mul_le_mul_of_nonneg_left (show 1≤norm d by omega) (show 0≤norm c by omega)
    rw [Int.mul_one,cd] at le
    omega
  obtain ⟨u,eq⟩ := norm_one_unit c1
  exact ⟨u,eq ▸ hc⟩

/-- Ideals generated by an element coprime to six. This condition
in particular excludes the zero ideal. -/
def PrimeToSix (I : Ideal) : Prop := ∃ z, I.GeneratedBy z ∧ CoprimeSix z

private theorem primeToSix_ne_zero {z : Eisenstein} (prime : CoprimeSix z) : z ≠ zero := by
  intro eq; subst z
  exact prime.1 (by decide)

theorem primeToSix_principal {a : Eisenstein} (ha : CoprimeSix a) : (principal a).PrimeToSix :=
  ⟨a,principal_generated a,ha⟩

theorem primeToSix_product {I J : Ideal} (hi : I.PrimeToSix) (hj : J.PrimeToSix) :
    (product I J).PrimeToSix := by
  obtain ⟨a,ha,ca⟩ := hi
  obtain ⟨b,hb,cb⟩ := hj
  exact ⟨mul a b,ha.product hb,(coprimeSix_mul_iff a b).mpr ⟨ca,cb⟩⟩

/-- Bezout's criterion I+(6)=(1), written without choosing a generator. -/
def CoprimeModulus (I : Ideal) : Prop :=
  ∃ x, I.mem x ∧ ∃ k, add x (mul ⟨6,0⟩ k) = one

/-- Coprimality of a generator norm to 6 gives exactly the usual
ideal-theoretic coprimality to the principal modulus (6). -/
theorem primeToSix_iff_bezout (I : Ideal) : I.PrimeToSix ↔ I.CoprimeModulus := by
  constructor
  · rintro ⟨a,gen,prime⟩
    obtain ⟨p₂,p₃⟩ := prime
    have rem := Int.emod_add_ediv_mul (norm a) 6
    have eg : ∃ s t : Int, s*norm a + 6*t=1 := by
      by_cases r : norm a % 6 = 1
      · exact ⟨1,-(norm a / 6),by omega⟩
      · exact ⟨-1,norm a / 6+1,by omega⟩
    obtain ⟨s,t,bez⟩ := eg
    refine ⟨mul (mul ⟨s,0⟩ (conj a)) a,I.mul_mem _ gen.mem,⟨t,0⟩,?_⟩
    apply Eisenstein.ext <;> dsimp [add,mul,one,conj,norm] at * <;> grind only
  · rintro ⟨x,hx,k,bez⟩
    have a := congrArg Eisenstein.a bez
    have b := congrArg Eisenstein.b bez
    dsimp [add,mul,one] at a b
    have unitMod (r : Int) (hr : r=2 ∨ r=3) : norm x % r ≠ 0 := by
      have h₁ : x.a % r = 1 := by rcases hr with rfl|rfl <;> omega
      have h₂ : x.b % r = 0 := by rcases hr with rfl|rfl <;> omega
      unfold norm
      simp only [Int.add_emod,Int.sub_emod,Int.mul_emod,h₁,h₂,Int.mul_one,Int.mul_zero,
        Int.zero_emod,Int.sub_zero,Int.add_zero,Int.emod_emod]
      rcases hr with rfl|rfl <;> decide
    have cx : CoprimeSix x := ⟨unitMod 2 (.inl rfl),unitMod 3 (.inr rfl)⟩
    obtain ⟨a,_,gen⟩ := exists_generator I ⟨x,hx,primeToSix_ne_zero cx⟩
    obtain ⟨u,eq⟩ := (gen x).mp hx
    exact ⟨a,gen,((coprimeSix_mul_iff u a).mp (eq ▸ cx)).2⟩

/-- Cubic ray character on integral ideals prime to (6), in additive
coordinates on ℤ/3. The computation may use any generator. -/
noncomputable def idealRayChar (I : Ideal) (h : I.PrimeToSix) : Fin 3 := rayChar h.choose

theorem idealRayChar_of_generator {I : Ideal} (h : I.PrimeToSix) {a : Eisenstein}
    (gen : I.GeneratedBy a) (ca : CoprimeSix a) : idealRayChar I h = rayChar a := by
  obtain ⟨u,eq⟩ := associate_generators (primeToSix_ne_zero ca) gen h.choose_spec.1
  rw [idealRayChar,eq,rayChar_unit_mul u ca]

@[ton_fold] theorem idealRayChar_principal (a : Eisenstein) (ca : CoprimeSix a) :
    idealRayChar (principal a) (primeToSix_principal ca) = rayChar a :=
  idealRayChar_of_generator _ (principal_generated a) ca

theorem idealRayChar_product {I J : Ideal} (hi : I.PrimeToSix) (hj : J.PrimeToSix) :
    idealRayChar (product I J) (primeToSix_product hi hj) = idealRayChar I hi + idealRayChar J hj := by
  rw [idealRayChar_of_generator _ (hi.choose_spec.1.product hj.choose_spec.1)
    ((coprimeSix_mul_iff ..).mpr ⟨hi.choose_spec.2,hj.choose_spec.2⟩)]
  exact rayChar_mul hi.choose_spec.2 hj.choose_spec.2

/-- Ray equivalence in the ideal monoid. Clearing denominators gives
(a)I=(b)J with a,b coprime to 6 and a congruent to b modulo 6. -/
def RayEquivalent (I J : Ideal) : Prop :=
  ∃ a b, CoprimeSix a ∧ CoprimeSix b ∧ CongruentSix a b ∧
    product (principal a) I = product (principal b) J

/-- The ideal character is constant on the cleared-denominator ray relation. -/
theorem idealRayChar_congr {I J : Ideal} (hi : I.PrimeToSix) (hj : J.PrimeToSix)
    (equiv : RayEquivalent I J) : idealRayChar I hi = idealRayChar J hj := by
  obtain ⟨a,b,ca,cb,ab,eq⟩ := equiv
  have left := idealRayChar_product (primeToSix_principal ca) hi
  have right := idealRayChar_product (primeToSix_principal cb) hj
  have same (X Y : Ideal) (cx : X.PrimeToSix) (cy : Y.PrimeToSix) (e : X=Y) :
      idealRayChar X cx = idealRayChar Y cy := by subst Y; rfl
  have both := same _ _ (primeToSix_product (primeToSix_principal ca) hi) (primeToSix_product (primeToSix_principal cb) hj) eq
  rw [left,right,idealRayChar_principal a ca,idealRayChar_principal b cb,rayChar_congr ab] at both
  grind only

/-- On a principal ray generator a≡1 mod 6, the exponent is zero. -/
theorem idealRayChar_ray_one {a : Eisenstein} (ca : CoprimeSix a) (eq : CongruentSix a one) :
    idealRayChar (principal a) (primeToSix_principal ca)=0 := by
  rw [idealRayChar_principal a ca,rayChar_congr eq]
  decide

theorem product_comm (I J : Ideal) : product I J = product J I := by
  apply Ideal.ext
  intro z
  constructor <;> intro h K pairs <;>
    apply h K <;> intro x hx y hy <;> rw [mul_comm] <;> exact pairs y hy x hx

private theorem principal_unit_mul (i : Fin 6) (y : Eisenstein) :
    principal (mul (unitOf i) y) = principal y := by
  have inverse : mul (conj (unitOf i)) (unitOf i) = one := by
    rw [mul_comm,mul_conj,unit_norm]; rfl
  apply Ideal.ext
  intro x
  constructor
  · rintro ⟨k,rfl⟩; exact ⟨mul k (unitOf i),(mul_assoc ..).symm⟩
  · rintro ⟨k,rfl⟩
    refine ⟨mul k (conj (unitOf i)),?_⟩
    rw [mul_assoc,← mul_assoc (conj (unitOf i)),inverse,one_mul]

/-- The character detects the entire ray relation, including equality
after multiplication by principal ideals with congruent generators. -/
theorem idealRayChar_eq_iff {I J : Ideal} (hi : I.PrimeToSix) (hj : J.PrimeToSix) :
    idealRayChar I hi = idealRayChar J hj ↔ RayEquivalent I J := by
  refine ⟨?_,idealRayChar_congr hi hj⟩
  intro eq
  let a := hi.choose
  let b := hj.choose
  have ca : CoprimeSix a := hi.choose_spec.2
  have cb : CoprimeSix b := hj.choose_spec.2
  obtain ⟨i,con⟩ := (rayChar_eq_iff cb ca).mp eq.symm
  refine ⟨b,mul (unitOf i) a,cb,(coprimeSix_mul_iff ..).mpr ⟨coprime_unit i,ca⟩,con,?_⟩
  rw [principal_unit_mul,show I = principal a from hi.choose_spec.1.eq_principal,
    show J = principal b from hj.choose_spec.1.eq_principal,product_comm]

abbrev RayIdeal := { I : Ideal // I.PrimeToSix }

/-- The congruence quotient of all integral ideals coprime to (6). -/
def raySetoid : Setoid RayIdeal where
  r I J := RayEquivalent I.val J.val
  iseqv := ⟨fun I => (idealRayChar_eq_iff I.property I.property).mp rfl,
    fun {I J} h => (idealRayChar_eq_iff J.property I.property).mp ((idealRayChar_eq_iff _ _).mpr h).symm,
    fun {I J K} ij jk => (idealRayChar_eq_iff I.property K.property).mp
      (((idealRayChar_eq_iff _ J.property).mpr ij).trans ((idealRayChar_eq_iff _ _).mpr jk))⟩

abbrev RayClass := Quotient raySetoid

/-- Labels on the ray quotient, normalized by giving (3+ω) label 1. -/
noncomputable def rayClassValue : RayClass → Fin 3 :=
  Quotient.lift (fun I : RayIdeal => idealRayChar I.val I.property)
    (fun I J h => idealRayChar_congr I.property J.property h)

/-- There are exactly three ideal ray classes modulo (6). -/
theorem rayClassValue_bijective :
    (∀ x y : RayClass, rayClassValue x = rayClassValue y → x = y) ∧
    (∀ c : Fin 3, ∃ x : RayClass, rayClassValue x = c) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun I J same => ?_)
    exact Quotient.sound ((idealRayChar_eq_iff I.property J.property).mp same)
  · intro c
    obtain ⟨a,ca,value⟩ := rayChar_onto c
    refine ⟨Quotient.mk raySetoid ⟨principal a,primeToSix_principal ca⟩,?_⟩
    exact (idealRayChar_principal a ca).trans value

/-- Product in the ray quotient is represented by the ordinary ideal
product. Its character labels add modulo three. -/
noncomputable def rayProduct : RayClass → RayClass → RayClass :=
  Quotient.lift₂ (fun I J : RayIdeal => Quotient.mk raySetoid
    ⟨product I.val J.val,primeToSix_product I.property J.property⟩)
    (fun I J K L e₁ e₂ => Quotient.sound ((idealRayChar_eq_iff _ _).mp (by
      rw [idealRayChar_product,idealRayChar_product,idealRayChar_congr I.property K.property e₁,
        idealRayChar_congr J.property L.property e₂])))

@[ton_fold] theorem rayClassValue_product (x y : RayClass) :
    rayClassValue (rayProduct x y) = rayClassValue x + rayClassValue y := by
  refine Quotient.inductionOn₂ x y (fun I J => ?_)
  exact idealRayChar_product I.property J.property

/-- Character norm obstruction, expressed on ideals: agreement on all
principal ideals with a function of the generator norm already fails. -/
theorem idealRayChar_not_norm (f : Int → Fin 3) :
    ¬ ∀ (a : Eisenstein) (ca : CoprimeSix a),
      f (norm a) = idealRayChar (principal a) (primeToSix_principal ca) := by
  intro h; apply rayChar_not_norm f
  exact fun a ca => (h a ca).trans (idealRayChar_principal a ca)

end Ideal
end RH.ERH.Eisenstein
