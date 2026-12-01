import erh.PureCubicField

/-! The integral closure of ℤ in ℚ(∛2). Integrality means annihilation by a
positive-degree monic polynomial over ℤ, in the established power-basis field. -/

set_option autoImplicit false
namespace RH.ERH.NonCM.PureCubic
open Lean.Grind Std Kernel.Operators

def ofInts (a b c : Int) : PureCubic := ⟨a,b,c⟩
def IntegralCoordinates (x : PureCubic) : Prop := ∃ a b c : Int, x = ofInts a b c
def RationalInteger (q : Rat) : Prop := ∃ z : Int, q = (z : Rat)

/-- The displayed equation is the monic relation X^n−∑bᵢXⁱ=0, n>0. -/
def IsAlgebraicInteger (x : PureCubic) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∃ b : Fin n → Int,
    x^n = listSum (fun i : Fin n => scalar (b i) * x^i.val) (List.finRange n)

private theorem int_add {x y : PureCubic} (hx : IntegralCoordinates x) (hy : IntegralCoordinates y) :
    IntegralCoordinates (x+y) := by
  obtain ⟨a,b,c,rfl⟩ := hx
  obtain ⟨s,t,u,rfl⟩ := hy
  exact ⟨a+s,b+t,c+u,by simp [ofInts,show ∀ x y : PureCubic, x+y=add x y from fun _ _ => rfl,add,Rat.intCast_add]⟩

private theorem int_mul {x y : PureCubic} (hx : IntegralCoordinates x) (hy : IntegralCoordinates y) :
    IntegralCoordinates (x*y) := by
  obtain ⟨a,b,c,rfl⟩ := hx
  obtain ⟨d,e,f,rfl⟩ := hy
  refine ⟨a*d+2*(b*f+c*e),a*e+b*d+2*c*f,a*f+b*e+c*d,?_⟩
  change mul _ _ = _
  simp [ofInts,mul,Rat.intCast_mul,Rat.intCast_add]

private theorem int_scalar (z : Int) : IntegralCoordinates (scalar z) := ⟨z,0,0,rfl⟩
private theorem den_clears (r : Rat) : r*(r.den : Rat)=r.num := by
  rw [← Rat.div_mul_cancel (a := (r.num:Rat)) (b := (r.den:Rat)) (by exact_mod_cast r.den_nz)]
  congr 1
  exact (Rat.mkRat_eq_div r.num r.den).symm.trans (Rat.mkRat_self r) |>.symm

private theorem clear_one (x : PureCubic) : ∃ D : Int, D ≠ 0 ∧ IntegralCoordinates (scalar D*x) := by
  let A := (x.a.den:Int)
  let B := (x.b.den:Int)
  let C := (x.c.den:Int)
  have nonzero (r : Rat) : ((r.den : Nat) : Int) ≠ 0 := by exact_mod_cast r.den_nz
  refine ⟨A*B*C,Int.mul_ne_zero (Int.mul_ne_zero (nonzero _) (nonzero _)) (nonzero _),
    x.a.num*B*C,x.b.num*A*C,x.c.num*A*B,?_⟩
  have a := den_clears x.a
  have b := den_clears x.b
  have c := den_clears x.c
  change mul (scalar _) x = _
  simp only [ofInts,scalar,mul,PureCubic.mk.injEq,Rat.intCast_mul,A,B,C,Rat.intCast_natCast]
  grind only

private theorem clear_finite (xs : List PureCubic) :
    ∃ D : Int, D ≠ 0 ∧ ∀ x ∈ xs, IntegralCoordinates (scalar D*x) := by
  have scalar_mul (q r : Rat) : scalar (q*r) = scalar q * scalar r := by
    change _ = mul _ _
    simp [scalar,mul] <;> grind only
  induction xs with
  | nil => exact ⟨1,by decide,fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨a,ha,hx⟩ := clear_one x
    obtain ⟨b,hb,hs⟩ := ih
    refine ⟨a*b,Int.mul_ne_zero ha hb,fun z hz => ?_⟩
    rw [Rat.intCast_mul,scalar_mul]
    rcases List.mem_cons.mp hz with rfl|mem
    · rw [CommSemiring.mul_comm (scalar (a:Rat)),Semiring.mul_assoc]
      exact int_mul (int_scalar b) hx
    · rw [Semiring.mul_assoc]; exact int_mul (int_scalar a) (hs z mem)

private def normZ (a b c : Int) := a^3+2*b^3+4*c^3-6*a*b*c

theorem norm_mul (x y : PureCubic) : norm (x*y) = norm x * norm y := by
  change norm (mul x y) = _
  simp only [norm,mul]
  grind only

private theorem den_dvd {q : Rat} {C : Int} (integral : RationalInteger ((C:Rat)*q)) : q.den ∣ C.natAbs := by
  obtain ⟨z,eq⟩ := integral
  have mult := congrArg (fun t : Rat => t*(q.den:Rat)) eq
  have den := den_clears q
  have eqz : C * q.num = z * (q.den:Int) := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast]
    grind only
  have dvd : (q.den:Int) ∣ C*q.num := ⟨z,by grind only⟩
  exact q.reduced.symm.dvd_of_dvd_mul_right (by simpa only [Int.natAbs_mul] using Int.ofNat_dvd_left.mp dvd)

private theorem rational_integer_of_bounded_powers {q : Rat} {C : Int} (nz : C ≠ 0)
    (bound : ∀ n : Nat, RationalInteger ((C:Rat)*q^n)) : RationalInteger q := by
  let n := C.natAbs
  have div := den_dvd (bound n)
  rw [Rat.den_pow] at div
  have cover := Nat.le_of_dvd (show 0 < C.natAbs by omega) div
  have one : q.den = 1 := by
    have pos := q.den_pos
    by_cases h : q.den=1
    · exact h
    have exp := Nat.pow_le_pow_left (by omega : 2 ≤ q.den) n
    have := Nat.lt_two_pow_self (n := n)
    change q.den^n ≤ n at cover
    omega
  refine ⟨q.num,?_⟩
  have e := den_clears q
  rw [one] at e
  change q*1 = _ at e
  simpa only [Rat.mul_one] using e

/-- The finite ℤ[α]-span of the first n powers of x. -/
private inductive PowerSpan (x : PureCubic) (n : Nat) : PureCubic → Prop
  | gen (i : Nat) : i < n → PowerSpan x n (x^i)
  | zero : PowerSpan x n 0
  | add {a b} : PowerSpan x n a → PowerSpan x n b → PowerSpan x n (a+b)
  | scale {a b} : IntegralCoordinates a → PowerSpan x n b → PowerSpan x n (a*b)

/-- A monic relation makes that finite span stable under multiplication by x. -/
private theorem span_stable {x : PureCubic} {n : Nat} {b : Fin n → Int}
    (eq : x^n = listSum (fun i : Fin n => scalar (b i) * x^i.val) (List.finRange n))
    {y : PureCubic} (hy : PowerSpan x n y) : PowerSpan x n (x*y) := by
  have span_sum {I : Type} {x : PureCubic} {n : Nat} {f : I → PureCubic}
      (L : List I) (h : ∀ i, PowerSpan x n (f i)) : PowerSpan x n (listSum f L) := by
    induction L with
    | nil => exact .zero
    | cons i _ ih => exact .add (h i) ih
  induction hy with
  | gen i hi =>
    rw [CommSemiring.mul_comm,←Semiring.pow_succ]
    by_cases lt : i+1<n
    · exact .gen _ lt
    · rw [show i+1=n by omega,eq]
      exact span_sum _ (fun i => .scale (int_scalar _) (.gen _ i.isLt))
  | zero => rw [Semiring.mul_zero]; exact .zero
  | add _ _ ih ih' => rw [Semiring.left_distrib]; exact .add ih ih'
  | @scale a b ha _ ih =>
    rw [show x*(a*b)=a*(x*b) by grind only]
    exact .scale ha ih

/-- One positive-denominator multiple clears every element in the span. -/
private theorem span_cleared (x : PureCubic) (n : Nat) :
    ∃ D : Int, D ≠ 0 ∧ ∀ t, PowerSpan x n t → IntegralCoordinates (scalar D*t) := by
  obtain ⟨D,nz,clear⟩ := clear_finite ((List.range n).map (fun i => x^i))
  refine ⟨D,nz,fun t h => ?_⟩
  induction h with
  | gen i hi => exact clear _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  | zero => rw [Semiring.mul_zero]; exact int_scalar 0
  | add _ _ ih ih' => rw [Semiring.left_distrib]; exact int_add ih ih'
  | @scale a b ha _ ih =>
    rw [show scalar (D:Rat)*(a*b)=a*(scalar (D:Rat)*b) by grind only]
    exact int_mul ha ih

theorem norm_translate_integral (x : PureCubic) (monic : IsAlgebraicInteger x)
    (z : PureCubic) (hz : IntegralCoordinates z) : RationalInteger (norm (x+z)) := by
  have norm_pow (x : PureCubic) (n : Nat) : norm (x^n) = (norm x)^n := by
    induction n with
    | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; decide +kernel
    | succ n ih => rw [Semiring.pow_succ,Semiring.pow_succ,norm_mul,ih]
  have norm_ofInts (a b c : Int) : norm (ofInts a b c) = (normZ a b c : Rat) := by
    simp only [norm,ofInts,normZ,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow]
    rfl
  obtain ⟨n,np,b,eq⟩ := monic
  obtain ⟨D,Dnz,clear⟩ := span_cleared x n
  apply rational_integer_of_bounded_powers (C:=D^3) (Int.pow_ne_zero Dnz)
  intro m
  have h : PowerSpan x n ((x+z)^m) := by
    induction m with
    | zero => simpa only [Semiring.pow_zero] using PowerSpan.gen (x:=x) (n:=n) 0 np
    | succ m ih =>
      rw [Semiring.pow_succ,CommSemiring.mul_comm,Semiring.right_distrib]
      exact .add (span_stable eq ih) (.scale hz ih)
  obtain ⟨a,b',c,H⟩ := clear _ h
  have normed := congrArg norm H
  rw [norm_mul,norm_pow,norm_ofInts] at normed
  have nscalar : norm (scalar (D:Rat)) = (D:Rat)^3 := by simp [norm,scalar] <;> grind only
  rw [nscalar] at normed
  exact ⟨normZ a b' c,by simpa only [Rat.intCast_pow] using normed⟩

private theorem six_coordinates (x : PureCubic) (monic : IsAlgebraicInteger x) :
    RationalInteger (6*x.a) ∧ RationalInteger (6*x.b) ∧ RationalInteger (6*x.c) := by
  have atShift (a b c : Int) := norm_translate_integral x monic (ofInts a b c) ⟨a,b,c,rfl⟩
  obtain ⟨z,hz⟩ := atShift 0 0 0
  obtain ⟨u,hu⟩ := atShift 1 0 0
  obtain ⟨v,hv⟩ := atShift (-1) 0 0
  obtain ⟨w,hw⟩ := atShift 0 1 0
  obtain ⟨t,ht⟩ := atShift 0 0 1
  obtain ⟨s,hs⟩ := atShift 1 1 0
  obtain ⟨r,hr⟩ := atShift 1 0 1
  simp only [show ∀ y z : PureCubic, y+z=add y z from fun _ _ => rfl, norm,add,ofInts] at hz hu hv hw ht hs hr
  refine ⟨⟨u+v-2*z,?_⟩,⟨u+t-r-z,?_⟩,⟨u+w-s-z,?_⟩⟩ <;>
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul] <;> grind only

private theorem prime_divides_cube {p : Nat} [NeZero p]
    (reduced : ∀ z : Fin p, z^3=0 → z=0) (x : Int) (h : (p:Int) ∣ x^3) : (p:Int) ∣ x := by
  have hz := (IsCharP.intCast_eq_zero_iff (α:=Fin p) p (x^3)).mpr (Int.emod_eq_zero_of_dvd h)
  rw [Ring.intCast_pow] at hz
  exact Int.dvd_of_emod_eq_zero ((IsCharP.intCast_eq_zero_iff (α:=Fin p) p x).mp (reduced _ hz))

/-- The norm filtration at the Eisenstein uniformizer α, whose norm is 2. -/
private theorem norm_eight {a b c : Int} (h : 8 ∣ normZ a b c) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  obtain ⟨k,h⟩ := h
  have step := prime_divides_cube (p:=2) (by decide +kernel)
  have ha : 2 ∣ a^3 := ⟨4*k-b^3-2*c^3+3*a*b*c,by unfold normZ at h; grind only⟩
  obtain ⟨u,rfl⟩ := step a ha
  have hb : 2 ∣ b^3 := ⟨2*k-2*u^3-c^3+3*u*b*c,by unfold normZ at h; grind only⟩
  obtain ⟨v,rfl⟩ := step b hb
  have hc : 2 ∣ c^3 := ⟨k-u^3-2*v^3+3*u*v*c,by unfold normZ at h; grind only⟩
  exact ⟨⟨u,rfl⟩,⟨v,rfl⟩,step c hc⟩

/-- The norm filtration at α+1, of norm 3. The shifted coordinates are
u=a−b+c, v=b−2c and w=c. -/
private theorem norm_twentyseven {a b c : Int} (h : 27 ∣ normZ a b c) :
    3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c := by
  obtain ⟨k,h⟩ := h
  let u := a-b+c
  let v := b-2*c
  have shifted : u^3+3*u^2*v+3*u^2*c+3*u*v^2-9*u*c^2+3*v^3+
      9*v^2*c+9*v*c^2+9*c^3 = 27*k := by unfold u v; unfold normZ at h; grind only
  have step := prime_divides_cube (p:=3) (by decide +kernel)
  have hu : 3 ∣ u^3 := ⟨9*k-u^2*v-u^2*c-u*v^2+3*u*c^2-v^3-3*v^2*c-3*v*c^2-3*c^3,by grind only⟩
  obtain ⟨U,hU⟩ := step u hu
  rw [hU] at shifted
  have hv : 3 ∣ v^3 := ⟨3*k-3*U^3-3*U^2*v-3*U^2*c-U*v^2+3*U*c^2-v^2*c-v*c^2-c^3,by grind only⟩
  obtain ⟨V,hV⟩ := step v hv
  rw [hV] at shifted
  have hc : 3 ∣ c^3 := ⟨k-U^3-3*U^2*V-U^2*c-3*U*V^2+U*c^2-3*V^3-3*V^2*c-V*c^2,by grind only⟩
  obtain ⟨W,hW⟩ := step c hc
  exact ⟨⟨U+V+W,by dsimp [u,v] at *; omega⟩,⟨V+2*W,by dsimp [v] at *; omega⟩,⟨W,hW⟩⟩

theorem integral_coordinates_of_monic {x : PureCubic} (h : IsAlgebraicInteger x) :
    IntegralCoordinates x := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := six_coordinates x h
  obtain ⟨k,hk⟩ := norm_translate_integral x h (ofInts 0 0 0) ⟨0,0,0,rfl⟩
  change norm (add x (ofInts 0 0 0)) = _ at hk
  simp only [norm,add,ofInts] at hk
  have eq : normZ a b c = 216*k := by
    apply Rat.intCast_inj.mp
    simp only [normZ,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow]
    rw [← ha,← hb,← hc]
    grind only
  obtain ⟨a2,b2,c2⟩ := norm_eight (a:=a) (b:=b) (c:=c) ⟨27*k,by omega⟩
  obtain ⟨a3,b3,c3⟩ := norm_twentyseven (a:=a) (b:=b) (c:=c) ⟨8*k,by omega⟩
  have lift (q : Rat) (z : Int) (six : 6*q=(z:Rat)) (two : 2 ∣ z) (three : 3 ∣ z) :
      q = ((z/6 : Int):Rat) := by
    have eqz : z = 6*(z/6) := by omega
    have eqr := congrArg (fun t : Int => (t:Rat)) eqz
    rw [Rat.intCast_mul] at eqr
    grind only
  refine ⟨a/6,b/6,c/6,?_⟩
  cases x
  exact PureCubic.mk.injEq .. |>.mpr ⟨lift _ _ ha a2 a3,lift _ _ hb b2 b3,lift _ _ hc c2 c3⟩

/-- Cayley–Hamilton in the power basis gives the monic cubic for every
integral coordinate triple. -/
theorem monic_of_integral_coordinates {x : PureCubic} (h : IntegralCoordinates x) :
    IsAlgebraicInteger x := by
  obtain ⟨a,b,c,rfl⟩ := h
  let x := ofInts a b c
  let coeff (i : Fin 3) : Int := if i=0 then normZ a b c else if i=1 then 6*b*c-3*a^2 else 3*a
  refine ⟨3,by decide,coeff,?_⟩
  change x^3 = scalar (normZ a b c)*x^0 +
    (scalar ((6*b*c-3*a^2:Int):Rat)*x^1 + (scalar ((3*a:Int):Rat)*x^2 + 0))
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,Semiring.mul_one,Semiring.add_zero]
  change mul (mul x x) x = add (scalar _) (add (mul (scalar _) x) (mul (scalar _) (mul x x)))
  simp only [x,ofInts,scalar,add,mul,normZ,PureCubic.mk.injEq,Rat.intCast_sub,Rat.intCast_add,
    Rat.intCast_pow,Rat.intCast_mul]
  grind only

/-- The full ring of integers of the embedded field ℚ(∛2) is ℤ[∛2]. -/
theorem ring_of_integers (x : PureCubic) : IsAlgebraicInteger x ↔ IntegralCoordinates x :=
  ⟨integral_coordinates_of_monic,monic_of_integral_coordinates⟩

/-- The principal ideal generated by u in the maximal order, with carrier in K. -/
def principalIdeal (u x : PureCubic) : Prop := ∃ t, IntegralCoordinates t ∧ x=u*t

/-- The product of two ideals consists of finite sums of pairwise products. -/
inductive idealProduct (I J : PureCubic → Prop) : PureCubic → Prop
  | zero : idealProduct I J 0
  | pair {x y} : I x → J y → idealProduct I J (x*y)
  | add {x y} : idealProduct I J x → idealProduct I J y → idealProduct I J (x+y)

theorem product_principal (u v : PureCubic) :
    idealProduct (principalIdeal u) (principalIdeal v) = principalIdeal (u*v) := by
  funext x
  apply propext
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0,int_scalar 0,(Semiring.mul_zero _).symm⟩
    | pair hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a*b,int_mul ha hb,by grind only⟩
    | add _ _ a b =>
      obtain ⟨s,hs,rfl⟩ := a
      obtain ⟨t,ht,rfl⟩ := b
      exact ⟨s+t,int_add hs ht,by grind only⟩
  · rintro ⟨t,ht,rfl⟩
    rw [Semiring.mul_assoc]
    exact .pair ⟨1,int_scalar 1,(Semiring.mul_one _).symm⟩ ⟨t,ht,rfl⟩

private theorem associated (a u v : PureCubic) (hu : IntegralCoordinates u) (hv : IntegralCoordinates v)
    (inv : u*v=1) : principalIdeal (a*u) = principalIdeal a := by
  funext x
  apply propext
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨u*t,int_mul hu ht,Semiring.mul_assoc ..⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨v*t,int_mul hv ht,by grind only⟩

/-- The primes (α) and (1+α) are the kernels of the linear-factor reductions. -/
theorem alpha_ideal_coordinates (a b c : Int) :
    principalIdeal alpha (ofInts a b c) ↔ 2 ∣ a := by
  constructor
  · rintro ⟨t,⟨d,e,f,rfl⟩,eq⟩
    have E := congrArg PureCubic.a eq
    change (a:Rat) = 0*d + 2*(1*f+0*e) at E
    exact ⟨f,Rat.intCast_inj.mp (by rw [Rat.intCast_mul]; grind only)⟩
  · rintro ⟨f,rfl⟩
    refine ⟨ofInts b c f,⟨b,c,f,rfl⟩,?_⟩
    change _ = mul alpha _
    simp only [alpha,ofInts,mul,PureCubic.mk.injEq,Rat.intCast_mul]
    grind only

theorem shifted_ideal_coordinates (a b c : Int) :
    principalIdeal (1+alpha) (ofInts a b c) ↔ 3 ∣ a-b+c := by
  have shift : (1+alpha:PureCubic)=ofInts 1 1 0 := by decide +kernel
  rw [shift]
  constructor
  · rintro ⟨t,⟨d,e,f,rfl⟩,eq⟩
    change ofInts a b c = mul _ _ at eq
    simp only [ofInts,mul,PureCubic.mk.injEq] at eq
    exact ⟨f,Rat.intCast_inj.mp (by rw [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul]; grind only)⟩
  · rintro ⟨f,eq⟩
    refine ⟨ofInts (b-c+f) (c-f) f,⟨_,_,_,rfl⟩,?_⟩
    change _ = mul _ _
    have hq := congrArg (fun z : Int => (z:Rat)) eq
    simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul] at hq
    simp only [ofInts,mul,PureCubic.mk.injEq,Rat.intCast_add,Rat.intCast_sub]
    grind only

theorem two_totally_ramified :
    idealProduct (idealProduct (principalIdeal alpha) (principalIdeal alpha))
      (principalIdeal alpha) = principalIdeal 2 := by
  rw [product_principal,product_principal]
  exact congrArg principalIdeal (by decide +kernel : alpha*alpha*alpha=2)

theorem three_totally_ramified :
    idealProduct (idealProduct (principalIdeal (1+alpha)) (principalIdeal (1+alpha)))
      (principalIdeal (1+alpha)) = principalIdeal 3 := by
  rw [product_principal,product_principal]
  rw [show (1+alpha)*(1+alpha)*(1+alpha) = (3:PureCubic)*ofInts 1 1 1 by decide +kernel]
  exact associated _ _ (ofInts (-1) 1 0) ⟨1,1,1,rfl⟩ ⟨-1,1,0,rfl⟩ (by decide +kernel)

end RH.ERH.NonCM.PureCubic
