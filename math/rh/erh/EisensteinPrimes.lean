import erh.EisensteinIdeals
import erh.CubicPrimes

/-! Prime ideal decomposition and residue degrees in the Eisenstein integers. -/

set_option autoImplicit false
namespace RH.ERH.Eisenstein.Ideal
open Lean.Grind Std

/-- The image of a rational integer in the Eisenstein lattice. -/
def rationalElt (n : Int) : Eisenstein := ⟨n,0⟩

/-- A proper ideal detecting zero products in its residue ring. -/
def IsPrimeIdeal (I : Ideal) : Prop :=
  ¬ I.mem one ∧ ∀ x y, I.mem (mul x y) → I.mem x ∨ I.mem y

private def Maximal (I : Ideal) : Prop := ¬ I.mem one ∧
  ∀ J : Ideal, (∀ x, I.mem x → J.mem x) → ¬J.mem one → J = I

private theorem maximal_prime {I : Ideal} (h : Maximal I) : IsPrimeIdeal I := by
  refine ⟨h.1,fun x y hxy => ?_⟩
  by_cases hy : I.mem y
  · exact .inr hy
  · let J : Ideal := {
      mem := fun t => I.mem (mul t y)
      zero_mem := by rw [show mul zero y=zero by ext <;> simp [mul,zero]]; exact I.zero_mem
      sub_mem := fun {a b} ha hb => by
        rw [show mul (sub a b) y = sub (mul a y) (mul b y) by ext <;> dsimp [sub,mul] <;> grind only]
        exact I.sub_mem ha hb
      mul_mem := fun a {b} hb => by rw [mul_assoc]; exact I.mul_mem a hb }
    have sub (z : Eisenstein) (hz : I.mem z) : J.mem z := by
      change I.mem (mul z y); rw [mul_comm]; exact I.mul_mem _ hz
    have proper : ¬J.mem one := fun z => hy (one_mul y ▸ z)
    have eq := h.2 J sub proper
    exact .inl (eq ▸ (show J.mem x from hxy))

private theorem inverse_of_norm_one {x : Eisenstein} (h : norm x=1) : mul (conj x) x=one := by
  rw [mul_comm,mul_conj,h]; rfl

private theorem nonneg_norm (z : Eisenstein) : 0≤norm z := by
  by_cases h : z=zero
  · rw [h]; decide
  · exact Int.le_of_lt (norm_pos h)

private theorem maximal_of_factors {z : Eisenstein} (nz : z ≠ zero) (big : 1 < norm z)
    (factors : ∀ x y, z = mul x y → norm x=1 ∨ norm y=1) : Maximal (principal z) := by
  constructor
  · rintro ⟨k,eq⟩
    have e := congrArg norm eq
    rw [norm_mul] at e
    change 1=norm k*norm z at e
    have le := Int.le_of_dvd (by decide : (0:Int)<1) (show norm z∣1 from ⟨_,e.trans (Int.mul_comm ..)⟩)
    omega
  · intro J contains proper
    have zj : J.mem z := contains _ (principal_generated z).mem
    obtain ⟨a,_,gen⟩ := exists_generator J ⟨z,zj,nz⟩
    obtain ⟨k,fac⟩ := (gen z).mp zj
    rcases factors k a fac with unit|unit
    · have div : a = mul (conj k) z := by rw [fac,←mul_assoc,inverse_of_norm_one unit,one_mul]
      apply Ideal.ext; intro x
      constructor
      · intro hx; obtain ⟨l,eq⟩ := (gen x).mp hx
        exact ⟨mul l (conj k),by rw [eq,div,mul_assoc]⟩
      · exact contains x
    · exact (proper (inverse_of_norm_one unit ▸ J.mul_mem (conj a) gen.mem)).elim

private theorem integer_prime_product {p : Nat} (hp : Near.IsPrime p) {x y : Int}
    (h : (p:Int) ∣ x*y) : (p:Int) ∣ x ∨ (p:Int) ∣ y := by
  rw [Int.ofNat_dvd_left,Int.natAbs_mul] at h
  simpa only [Int.ofNat_dvd_left] using Near.prime_dvd_mul hp h

private theorem factor_of_prime_norm {p : Nat} (hp : Near.IsPrime p) {x y : Eisenstein}
    (fac : (p:Int)=norm x*norm y) : norm x=1 ∨ norm y=1 := by
  have ppos := hp.1
  have xp := nonneg_norm x
  have yp := nonneg_norm y
  have div : (norm x).natAbs ∣ p := ⟨(norm y).natAbs,by
    have e := congrArg Int.natAbs fac
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using e⟩
  rcases hp.2 _ div with h|h
  · exact .inl (by omega)
  · have ex : norm x=(p:Int) := by omega
    rw [ex] at fac
    exact .inr (Int.eq_of_mul_eq_mul_left (by omega : (p:Int)≠0)
      (show (p:Int)*norm y=(p:Int)*1 by rw [←fac,Int.mul_one]))

private theorem maximal_prime_norm {p : Nat} (hp : Near.IsPrime p) {z : Eisenstein}
    (nz : norm z=(p:Int)) : Maximal (principal z) := by
  have pp := hp.1
  apply maximal_of_factors (fun e => by rw [e] at nz; change 0=(p:Int) at nz; omega) (by omega)
  intro x y eq
  exact factor_of_prime_norm hp (nz.symm.trans ((congrArg norm eq).trans (norm_mul x y)))

/-- A generator of rational-prime norm generates a maximal and prime ideal. -/
theorem prime_of_prime_norm {p : Nat} (hp : Near.IsPrime p) {z : Eisenstein}
    (hz : norm z=(p:Int)) : IsPrimeIdeal (principal z) := maximal_prime (maximal_prime_norm hp hz)

/-- The rational principal ideal of the norm factors into the generator
ideal and its conjugate. -/
theorem norm_ideal_product (z : Eisenstein) :
    product (principal z) (principal (conj z)) = principal (rationalElt (norm z)) := by
  rw [((principal_generated z).product (principal_generated (conj z))).eq_principal,mul_conj]
  rfl

private theorem coordinate_test (p : Nat) (x : Eisenstein) :
    (principal (rationalElt p)).mem x ↔ (p:Int)∣x.a ∧ (p:Int)∣x.b := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨⟨q.a,by dsimp [mul,rationalElt];grind only⟩,⟨q.b,by dsimp [mul,rationalElt];grind only⟩⟩
  · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
    exact ⟨⟨s,t⟩,by ext <;> dsimp [mul,rationalElt] <;> grind only⟩

/-- A generator of norm p has second coordinate prime to p. -/
private theorem second_primitive {p : Nat} (hp : Near.IsPrime p) {z : Eisenstein}
    (hz : norm z=(p:Int)) : ¬(p:Int)∣z.b := by
  intro db
  obtain ⟨t,bt⟩ := db
  have da : (p:Int)∣z.a*z.a := ⟨1+z.a*t-(p:Int)*t*t,by
    change z.a*z.a-z.a*z.b+z.b*z.b=(p:Int) at hz
    rw [bt] at hz; grind only⟩
  have both := (integer_prime_product hp da).elim id id
  obtain ⟨q,eq⟩ := (coordinate_test p z).mpr ⟨both,⟨t,bt⟩⟩
  rw [eq,norm_mul] at hz
  have pp := hp.1
  change norm q*((p:Int)*p - p*0+0*0)=(p:Int) at hz
  have bad : (p:Int) ∣ 1 := ⟨norm q,Int.eq_of_mul_eq_mul_left (by omega : (p:Int)≠0)
    (show (p:Int)*1=p*(p*norm q) by grind only)⟩
  have := Int.le_of_dvd (by decide : (0:Int)<1) bad
  omega

private theorem different_conjugates {p : Nat} (hp : Near.IsPrime p) (big : 3<p) {z : Eisenstein}
    (hz : norm z=(p:Int)) : principal z ≠ principal (conj z) := by
  intro same
  have cz : (principal z).mem (conj z) := same ▸ (principal_generated (conj z)).mem
  obtain ⟨q,eq⟩ := (principal z).sub_mem (principal_generated z).mem cz
  have ne := congrArg norm eq
  rw [norm_mul,hz] at ne
  have ds : norm (sub z (conj z)) = 3*(z.b*z.b) := by dsimp [norm,sub,conj]; grind only
  rw [ds] at ne
  have div : (p:Int)∣3*(z.b*z.b) := ⟨norm q,ne.trans (Int.mul_comm ..)⟩
  rcases integer_prime_product hp div with three|b
  · have := Int.le_of_dvd (by decide : (0:Int)<3) three; omega
  · exact second_primitive hp hz ((integer_prime_product hp b).elim id id)

/-- For any norm-p generator at a split prime, its ideal and conjugate
are distinct and form the complete list of primes above (p). -/
theorem split_prime_decomposition {p : Nat} (hp : Near.IsPrime p) (cls : p%3=1)
    (z : Eisenstein) (hz : norm z=(p:Int)) :
    IsPrimeIdeal (principal z) ∧ IsPrimeIdeal (principal (conj z)) ∧
    principal z ≠ principal (conj z) ∧
    product (principal z) (principal (conj z)) = principal (rationalElt p) ∧
    ∀ J : Ideal, IsPrimeIdeal J → J.mem (rationalElt p) →
      J = principal z ∨ J = principal (conj z) := by
  have pp := hp.1
  have cz := (norm_conj z).trans hz
  refine ⟨prime_of_prime_norm hp hz,prime_of_prime_norm hp cz,different_conjugates hp (by omega) hz,
    hz ▸ norm_ideal_product z,?_⟩
  intro J prime mem
  have both : J.mem (mul z (conj z)) := by rw [mul_conj,hz]; exact mem
  rcases prime.2 _ _ both with h|h
  · exact .inl ((maximal_prime_norm hp hz).2 J (by rintro _ ⟨k,rfl⟩; exact J.mul_mem k h) prime.1)
  · exact .inr ((maximal_prime_norm hp cz).2 J (by rintro _ ⟨k,rfl⟩; exact J.mul_mem k h) prime.1)

attribute [local instance] Semiring.natCast Ring.intCast

private theorem residue_zero_iff {p : Nat} [NeZero p] (z : Int) :
    (z:Fin p)=0 ↔ (p:Int)∣z :=
  (IsCharP.intCast_eq_zero_iff (α:=Fin p) p z).trans ⟨Int.dvd_of_emod_eq_zero,Int.emod_eq_zero_of_dvd⟩

private theorem residue_zero_product {p : Nat} [NeZero p] (hp : Near.IsPrime p) {x y : Fin p}
    (eq : x*y=0) : x=0 ∨ y=0 := by
  have div := congrArg Fin.val eq
  change x.val*y.val%p=0 at div
  rcases Near.prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero div) with h|h
  · exact .inl (Fin.ext (by have v := Nat.mod_eq_zero_of_dvd h; rwa [Nat.mod_eq_of_lt x.isLt] at v))
  · exact .inr (Fin.ext (by have v := Nat.mod_eq_zero_of_dvd h; rwa [Nat.mod_eq_of_lt y.isLt] at v))

private theorem inert_anisotropic {p : Nat} [NeZero p] (hp : Near.IsPrime p) (cls : p%3=2)
    (a b : Fin p) (h : a*a-a*b+b*b=0) : a=0 ∧ b=0 := by
  have cubed : a^3=(-b)^3 := by
    have e := congrArg (fun t => (a+b)*t) h
    change (a+b)*(a*a-a*b+b*b)=(a+b)*0 at e
    rw [show a^3=a*a*a by rw [Semiring.pow_succ,Semiring.pow_two],
      show (-b)^3=(-b)*(-b)*(-b) by rw [Semiring.pow_succ,Semiring.pow_two]]
    grind only
  have swapped := congrArg (fun t : Fin p => t^((2*p-1)/3)) cubed
  change (a^3)^((2*p-1)/3)=((-b)^3)^((2*p-1)/3) at swapped
  rw [CubicPrimes.cube_inverse hp cls,CubicPrimes.cube_inverse hp cls] at swapped
  rw [swapped] at h
  have div := residue_zero_product hp (show (3:Fin p)*(b*b)=0 by grind only)
  have three : (3:Fin p) ≠ 0 := fun e => by
    have d := congrArg Fin.val e
    change 3%p=0 at d
    have pr := hp.1
    by_cases two : p=2
    · rw [two] at d; contradiction
    · rw [Nat.mod_eq_of_lt (by omega)] at d; contradiction
  have bz := (residue_zero_product hp (div.resolve_left three)).elim id id
  exact ⟨by rw [swapped,bz]; exact AddCommGroup.neg_zero,bz⟩

/-- For an inert prime the norm of an Eisenstein integer vanishes modulo
p exactly when both coordinates vanish modulo p. -/
theorem inert_divides_norm {p : Nat} (hp : Near.IsPrime p) (cls : p%3=2) (x : Eisenstein) :
    (p:Int) ∣ norm x ↔ (principal (rationalElt p)).mem x := by
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  constructor
  · intro h
    have hn := (residue_zero_iff (p:=p) _).mpr h
    have rel : (x.a:Fin p)*(x.a:Fin p)-(x.a:Fin p)*(x.b:Fin p)+(x.b:Fin p)*(x.b:Fin p)=0 := by
      simpa only [norm,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul] using hn
    obtain ⟨a,b⟩ := inert_anisotropic hp cls _ _ rel
    exact (coordinate_test p x).mpr ⟨(residue_zero_iff _).mp a,(residue_zero_iff _).mp b⟩
  · rintro ⟨k,rfl⟩
    refine ⟨norm k*(p:Int),?_⟩
    rw [norm_mul]
    dsimp [norm,rationalElt]; grind only

private theorem unit_if_divisible_factor {p : Nat} (hp : Near.IsPrime p) {x y : Eisenstein}
    (fac : rationalElt p=mul x y) (div : (principal (rationalElt p)).mem x) : norm y=1 := by
  obtain ⟨k,hx⟩ := div
  let P := norm (rationalElt p)
  have pr := hp.1
  have pp : 0<P := norm_pos (fun e => by have h := congrArg Eisenstein.a e; change (p:Int)=0 at h; omega)
  have f := congrArg norm fac
  rw [hx,norm_mul,norm_mul] at f
  change P=norm k*P*norm y at f
  have val : norm k*norm y=1 := Int.eq_of_mul_eq_mul_left (by omega : P≠0)
    (show P*(norm k*norm y)=P*1 by grind only)
  have yd := Int.le_of_dvd (by decide : (0:Int)<1) (show norm y∣1 from ⟨_,val.symm.trans (Int.mul_comm ..)⟩)
  have yn := nonneg_norm y
  have nz : norm y ≠ 0 := fun h => by rw [h,Int.mul_zero] at val; contradiction
  omega

/-- For p ≡ 2 (mod 3) the rational principal ideal is itself prime,
and it is the unique prime ideal containing p. This includes p=2. -/
theorem inert_prime_decomposition {p : Nat} (hp : Near.IsPrime p) (cls : p%3=2) :
    IsPrimeIdeal (principal (rationalElt p)) ∧ ∀ J : Ideal, IsPrimeIdeal J →
      J.mem (rationalElt p) → J=principal (rationalElt p) := by
  have big := hp.1
  have proper : Maximal (principal (rationalElt p)) := by
    refine maximal_of_factors (fun e => by have h := congrArg Eisenstein.a e; change (p:Int)=0 at h; omega) ?_ ?_
    · dsimp [rationalElt,norm]
      have m := Int.mul_le_mul_of_nonneg_right (show (2:Int)≤p by omega) (show (0:Int)≤p by omega)
      grind only
    · intro x y fac
      have prod : (p:Int)∣norm x*norm y := by
        rw [←norm_mul,←fac]
        exact ⟨p,by dsimp [norm,rationalElt];grind only⟩
      rcases integer_prime_product hp prod with xdiv | ydiv
      · exact .inr (unit_if_divisible_factor hp fac ((inert_divides_norm hp cls x).mp xdiv))
      · exact .inl (unit_if_divisible_factor hp (fac.trans (mul_comm x y)) ((inert_divides_norm hp cls y).mp ydiv))
  exact ⟨maximal_prime proper,fun J h mem => proper.2 J (by rintro _ ⟨k,rfl⟩; exact J.mul_mem k mem) h.1⟩

/-- Evaluation of integer coordinates under ω ↦ t in the prime field. -/
def evaluate {p : Nat} [NeZero p] (t : Fin p) (x : Eisenstein) : Fin p :=
  (x.a:Fin p) + t*(x.b:Fin p)

private theorem evaluate_mul {p : Nat} [NeZero p] {t : Fin p} (rt : t*t+t+1=0) (x y : Eisenstein) :
    evaluate t (mul x y) = evaluate t x * evaluate t y := by
  simp only [evaluate,mul,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul]
  grind only

private theorem evaluate_sub {p : Nat} [NeZero p] (t : Fin p) (x y : Eisenstein) :
    evaluate t (sub x y)=evaluate t x-evaluate t y := by
  simp only [evaluate,sub,Ring.intCast_sub]; grind only

private theorem reduce_nat {p : Nat} [NeZero p] (x : Fin p) : ((x.val:Nat):Fin p)=x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem finite_one_ne_zero {p : Nat} [NeZero p] (hp : Near.IsPrime p) : (1:Fin p) ≠ 0 := by
  intro e; have v := congrArg Fin.val e
  change 1%p=0 at v
  have pp := hp.1
  rw [Nat.mod_eq_of_lt (by omega)] at v
  contradiction

/-- An explicit surjective residue map for (z), when N(z)=p. Its fibres
are exactly the cosets, so the residue field has p elements. -/
theorem residue_degree_one {p : Nat} [NeZero p] (hp : Near.IsPrime p)
    (z : Eisenstein) (hz : norm z=(p:Int)) :
    ∃ t : Fin p, t*t+t+1=0 ∧
      (∀ a : Fin p, ∃ x : Eisenstein, evaluate t x = a) ∧
      (∀ x y : Eisenstein, (principal z).mem (sub x y) ↔ evaluate t x=evaluate t y) ∧
      (∀ x y : Eisenstein, evaluate t (mul x y)=evaluate t x*evaluate t y) := by
  let a : Fin p := z.a
  let b : Fin p := z.b
  have bn : b≠0 := fun h => second_primitive hp hz ((residue_zero_iff z.b).mp h)
  have pp := hp.1
  let inv := b^(p-2)
  have bi : inv*b=1 := by
    rw [show inv*b=b^(p-1) from ((Semiring.pow_succ b (p-2)).symm.trans
      (congrArg (b^·) (show p-2+1=p-1 by omega))),CubicPrimes.fermat hp bn]
  let t := -a*inv
  have tb : t*b= -a := by dsimp [t]; rw [Semiring.mul_assoc,bi,Semiring.mul_one]
  have vanish := (residue_zero_iff (p:=p) (norm z)).mpr (hz ▸ Int.dvd_refl _)
  change ((z.a*z.a-z.a*z.b+z.b*z.b:Int):Fin p)=0 at vanish
  simp only [Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul] at vanish
  change a*a-a*b+b*b=0 at vanish
  have prod : (t*t+t+1)*(b*b)=0 := by
    rw [show (t*t+t+1)*(b*b)=(t*b)*(t*b)+(t*b)*b+b*b by grind only,tb]
    grind only
  have rt := (residue_zero_product hp prod).resolve_right (fun zero => bn ((residue_zero_product hp zero).elim id id))
  let K : Ideal := {
    mem := fun x => evaluate t x=0
    zero_mem := by simp [evaluate,zero,Ring.intCast_zero,Semiring.mul_zero,Semiring.add_zero]
    sub_mem := fun {x y} hx hy => by rw [evaluate_sub,hx,hy,AddCommGroup.sub_self]
    mul_mem := fun x {y} hy => by rw [evaluate_mul rt,hy,Semiring.mul_zero] }
  have zroot : K.mem z := by change a+t*b=0; rw [tb]; grind only
  have proper : ¬ K.mem one := by
    change ¬evaluate t one=0
    simpa only [evaluate,one,Ring.intCast_zero,Ring.intCast_one,Semiring.mul_zero,Semiring.add_zero]
      using finite_one_ne_zero hp
  have eq := (maximal_prime_norm hp hz).2 K (by rintro _ ⟨c,rfl⟩; exact K.mul_mem c zroot) proper
  refine ⟨t,rt,fun i => ⟨rationalElt i.val,?_⟩,?_,evaluate_mul rt⟩
  · simp only [evaluate,rationalElt,Ring.intCast_natCast,Ring.intCast_zero,Semiring.mul_zero,
      Semiring.add_zero,reduce_nat]
  · intro x y
    rw [←eq]; change evaluate t (sub x y)=0 ↔ _
    rw [evaluate_sub]; constructor <;> intro h <;> grind only

/-- The quotient by (p) has residue representatives F_p × F_p,
multiplying by the usual Eisenstein product. For p≡2 modulo 3 this
quotient is a field by the inert decomposition and maximality argument. -/
theorem residue_degree_two {p : Nat} [NeZero p] :
    (∀ r : Residue p, ∃ x : Eisenstein, reduce p x=r) ∧
    (∀ x y : Eisenstein, (principal (rationalElt p)).mem (sub x y) ↔ reduce p x=reduce p y) ∧
    (∀ x y : Eisenstein, reduce p (mul x y)=resMul (reduce p x) (reduce p y)) := by
  refine ⟨?_,?_,reduce_mul p⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨a.val,b.val⟩,by simp only [reduce,Ring.intCast_natCast,reduce_nat]⟩
  · intro x y
    rw [coordinate_test,←residue_zero_iff,←residue_zero_iff]
    simp only [sub,reduce,Prod.mk.injEq,Ring.intCast_sub]
    constructor <;> intro h <;> obtain ⟨a,b⟩ := h <;> exact ⟨by grind only,by grind only⟩

/-- Every element of norm p at a split prime is a unit multiple of the
chosen generator z or of its conjugate. -/
theorem split_norm_associate {p : Nat} (hp : Near.IsPrime p) (cls : p%3=1)
    (z : Eisenstein) (hz : norm z=(p:Int)) (x : Eisenstein) (hx : norm x=(p:Int)) :
    (∃ u : Fin 6, x=mul (unitOf u) z) ∨ (∃ u : Fin 6, x=mul (unitOf u) (conj z)) := by
  have contains : (principal x).mem (rationalElt p) := ⟨conj x,by
    rw [mul_comm,mul_conj,hx]; rfl⟩
  have nz {v : Eisenstein} (h : norm v=(p:Int)) : v≠zero := by
    intro e; rw [e] at h; change 0=(p:Int) at h; have := hp.1; omega
  rcases (split_prime_decomposition hp cls z hz).2.2.2.2
    (principal x) (prime_of_prime_norm hp hx) contains with h|h
  · exact .inl (associate_generators (nz hz) (principal_generated z) (h ▸ principal_generated x))
  · exact .inr (associate_generators (nz ((norm_conj z).trans hz))
      (principal_generated (conj z)) (h ▸ principal_generated x))

/-- The prime over three, generated by 1−ω. -/
def ramifiedGenerator : Eisenstein := ⟨1,-1⟩

/-- The ramified ideal has degree one, squares to (3), and is the only
prime containing three. Its residue map is supplied by residue_degree_one. -/
theorem ramified_prime_decomposition :
    norm ramifiedGenerator=3 ∧ IsPrimeIdeal (principal ramifiedGenerator) ∧
    product (principal ramifiedGenerator) (principal ramifiedGenerator)=principal (rationalElt 3) ∧
    ∀ J : Ideal, IsPrimeIdeal J → J.mem (rationalElt 3) → J=principal ramifiedGenerator := by
  have hp : Near.IsPrime 3 := by decide
  have hn : norm ramifiedGenerator=(3:Nat) := rfl
  have eq : principal (conj ramifiedGenerator)=principal ramifiedGenerator := by
    apply Ideal.ext; intro x; constructor
    · rintro ⟨u,rfl⟩; exact ⟨mul u (unitOf 5),by rw [mul_assoc]; rfl⟩
    · rintro ⟨u,rfl⟩; exact ⟨mul u (unitOf 3),by rw [mul_assoc]; rfl⟩
  have prod := norm_ideal_product ramifiedGenerator
  rw [eq,hn] at prod
  refine ⟨hn,prime_of_prime_norm hp hn,prod,?_⟩
  intro J hj mem
  have divides : J.mem (mul ramifiedGenerator (conj ramifiedGenerator)) := by
    rw [mul_conj,hn]; exact mem
  have contains := (hj.2 _ _ divides).elim id (fun c =>
    (show ramifiedGenerator=mul (unitOf 3) (conj ramifiedGenerator) by rfl) ▸ J.mul_mem (unitOf 3) c)
  exact (maximal_prime_norm hp hn).2 J (by rintro _ ⟨k,rfl⟩; exact J.mul_mem k contains) hj.1

end RH.ERH.Eisenstein.Ideal
