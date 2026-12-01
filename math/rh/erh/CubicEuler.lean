import erh.CubicCharacters
import erh.CubicJacobi
import erh.EisensteinIdeals
import erh.NonCMFrontier

/-! Prime-by-prime induction for X³−2 from the modulus-six Eisenstein ray
character. Local polynomials below are Euler denominators. -/

set_option autoImplicit false

namespace RH.ERH.CubicEuler

open RH.GRH RH.GRH.Complex RH.ERH.Eisenstein RH.ERH.Eisenstein.Ideal Lean.Grind Std

private theorem good_residues {p : Nat} (hp : Near.IsPrime p) (good : 3<p) :
    p%2=1 ∧ p%3≠0 := by
  constructor
  · by_cases z : p%2=0
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero z) with z|z <;> omega
    · omega
  · intro z
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero z) with z|z <;> omega

noncomputable def phase (t : Fin 3) : Complex := toComplex (cubicValue t)

private theorem phase_zero : phase 0=1 := toComplex_one

/-- The elementary symmetric functions of a pair of inverse character
values are independent of the chosen orientation of the split prime. -/
theorem phase_pair (t : Fin 3) (X : Complex) :
    (1-phase t*X)*(1-phase (-t)*X) = if t=0 then (1-X)^2 else 1+X+X^2 := by
  by_cases z : t=0
  · subst t
    rw [show -(0:Fin 3)=0 by decide,phase_zero,ite_eq_left rfl]
    grind only
  · have mult : ∀ c : Fin 3, mul (cubicValue c) (cubicValue (-c))=one := by decide
    have addz : ∀ c : Fin 3, c≠0 → add (add (cubicValue c) (cubicValue (-c))) one=zero := by decide
    have m := congrArg toComplex (mult t)
    have a := congrArg toComplex (addz t z)
    simp only [toComplex_add,toComplex_one,toComplex_zero] at a
    rw [toComplex_mul,toComplex_one] at m
    change phase t*phase (-t)=1 at m
    change phase t+phase (-t)+1=0 at a
    rw [ite_eq_right z]
    grind only

/-- The character is evaluated on an actual principal ideal with its
generator-independence theorem, for use in the local Hecke factor. -/
noncomputable def idealValue (x : Eisenstein) (hx : CoprimeSix x) : Complex :=
  phase (idealRayChar (principal x) (primeToSix_principal hx))

@[ton_fold] theorem idealValue_eq (x : Eisenstein) (hx : CoprimeSix x) :
    idealValue x hx = phase (rayChar x) := congrArg phase (idealRayChar_principal x hx)

section Split
variable {p : Nat} [NeZero p]

noncomputable def splitCharacter (hp : Near.IsPrime p) (cls : p%3=1) : CubicResidueCharacter p :=
  (CubicCharacters.exists_jacobi_splitting_character hp cls).choose

noncomputable def jacobiPrime (hp : Near.IsPrime p) (cls : p%3=1) : Eisenstein :=
  eisensteinJacobi (splitCharacter hp cls)

theorem jacobiPrime_norm (hp : Near.IsPrime p) (cls : p%3=1) :
    norm (jacobiPrime hp cls)=(p:Int) := by
  obtain ⟨r,_,hr⟩ := (CubicCharacters.exists_jacobi_splitting_character hp cls).choose_spec.1 1
  change (splitCharacter hp cls).exponent r=1 at hr
  exact CubicResidueCharacter.eisensteinJacobi_norm hp _ ⟨r,by rw [hr]; decide⟩

theorem jacobiPrime_coprime (hp : Near.IsPrime p) (cls : p%3=1) :
    CoprimeSix (jacobiPrime hp cls) := by
  have big : 3<p := by have := hp.1; omega
  have h := good_residues hp big
  rw [CoprimeSix,jacobiPrime_norm]
  omega

theorem conjugate_coprime {x : Eisenstein} (hx : CoprimeSix x) : CoprimeSix (conj x) := by
  simpa only [CoprimeSix,norm_conj] using hx

/-- At every split prime, the value on the chosen Jacobi prime has the
same triviality criterion as the factorization of the actual cubic. -/
theorem split_ray_criterion (hp : Near.IsPrime p) (cls : p%3=1) :
    rayChar (jacobiPrime hp cls)=0 ↔ CubicPrimes.factorDegrees p=[1,1,1] := by
  have odd := (good_residues hp (by have := hp.1; omega)).1
  rw [jacobiPrime,jacobi_ray_at_two hp cls odd]
  exact (CubicCharacters.exists_jacobi_splitting_character hp cls).choose_spec.2.2.1

noncomputable def splitRayPolynomial (hp : Near.IsPrime p) (cls : p%3=1) (X : Complex) : Complex :=
  let J := jacobiPrime hp cls
  let hJ := jacobiPrime_coprime hp cls
  (1-idealValue J hJ*X)*(1-idealValue (conj J) (conjugate_coprime hJ)*X)

theorem split_polynomial (hp : Near.IsPrime p) (cls : p%3=1) (X : Complex) :
    splitRayPolynomial hp cls X =
      if CubicPrimes.factorDegrees p=[1,1,1] then (1-X)^2 else 1+X+X^2 := by
  simp only [splitRayPolynomial,idealValue_eq,rayChar_conj (jacobiPrime_coprime hp cls),phase_pair,
    split_ray_criterion hp cls]

theorem split_cubic_factor (hp : Near.IsPrime p) (cls : p%3=1) (X : Complex) :
    (1-X)*splitRayPolynomial hp cls X =
      if CubicPrimes.factorDegrees p=[1,1,1] then (1-X)^3 else 1-X^3 := by
  rw [split_polynomial]
  split <;> grind only

end Split

def rationalGenerator (p : Nat) : Eisenstein := ⟨(p:Int),0⟩

theorem rational_coprime {p : Nat} (hp : Near.IsPrime p) (good : 3<p) :
    CoprimeSix (rationalGenerator p) := by
  obtain ⟨odd,cls⟩ := good_residues hp good
  change ((p:Int)*p-(p:Int)*0+0*0)%2≠0 ∧ ((p:Int)*p-(p:Int)*0+0*0)%3≠0
  simp only [Int.mul_zero,Int.sub_zero,Int.add_zero]
  rw [Int.mul_emod (p:Int) p 2,Int.mul_emod (p:Int) p 3]
  have c2 : (p:Int)%2=1 := by omega
  have c3 : (p:Int)%3=1 ∨ (p:Int)%3=2 := by omega
  rcases c3 with h|h <;> rw [c2,h] <;> decide

/-- A rational principal prime is fixed by conjugation, hence its
order-three ray value is trivial. At inert primes its residue degree is two. -/
theorem rational_ray_trivial {p : Nat} (hp : Near.IsPrime p) (good : 3<p) :
    idealValue (rationalGenerator p) (rational_coprime hp good)=1 := by
  have fixed : conj (rationalGenerator p)=rationalGenerator p := by
    ext <;> simp [Eisenstein.conj,rationalGenerator]
  have e := rayChar_conj (rational_coprime hp good)
  rw [fixed] at e
  have lone : ∀ t : Fin 3, t = -t → t=0 := by decide
  rw [idealValue_eq,lone _ e,phase_zero]

/-- The Hecke denominator from the two conjugate prime ideals at a split
prime, the one degree-two prime at an inert prime, or the omitted conductor factor. -/
noncomputable def rayPolynomial (p : Nat) (X : Complex) : Complex := open Classical in
  if good : Near.IsPrime p ∧ 3<p then
    letI : NeZero p := ⟨by have := good.2; omega⟩
    if cls : p%3=1 then splitRayPolynomial good.1 cls X
    else 1-idealValue (rationalGenerator p) (rational_coprime good.1 good.2)*X^2
  else 1

def localType (p : Nat) : NonCM.LocalType :=
  if p=2 ∨ p=3 then .transitiveInertia
  else if p%3=2 then .unramified .c
  else if CubicPrimes.factorDegrees p=[1,1,1] then .unramified .one else .unramified .r

theorem residue_degrees (p : Nat) (_hp : Near.IsPrime p) :
    NonCM.residueDegrees (localType p)=CubicPrimes.factorDegrees p := by
  by_cases bad : p=2 ∨ p=3
  · simp [localType,CubicPrimes.factorDegrees,bad,NonCM.residueDegrees]
  · by_cases c : p%3=2
    · simp [localType,CubicPrimes.factorDegrees,bad,c,NonCM.residueDegrees]
    · rw [localType,ite_eq_right bad,ite_eq_right c]
      simp only [CubicPrimes.factorDegrees,ite_eq_right bad,ite_eq_right c]
      split <;> decide

theorem rayPolynomial_eq (p : Nat) (hp : Near.IsPrime p) (X : Complex) :
    rayPolynomial p X=NonCM.heckePolynomial (localType p) X := by
  have pp := hp.1
  by_cases bad : p=2 ∨ p=3
  · rw [rayPolynomial,dite_eq_right (by omega : ¬(Near.IsPrime p ∧ 3<p)),localType,ite_eq_left bad]
    rfl
  · have good : 3<p := by omega
    letI : NeZero p := ⟨by omega⟩
    have nonzero := (good_residues hp good).2
    rw [rayPolynomial,dite_eq_left ⟨hp,good⟩,localType,ite_eq_right bad]
    by_cases cls : p%3=1
    · rw [dite_eq_left cls,ite_eq_right (by omega : p%3≠2),split_polynomial]
      split <;> simp only [NonCM.heckePolynomial,NonCM.induced] <;> grind only
    · rw [dite_eq_right cls,ite_eq_left (by omega : p%3=2),rational_ray_trivial hp good]
      simp only [NonCM.heckePolynomial,NonCM.induced]
      grind only

/-- The Euler polynomial formed directly from the degrees of X³−2 mod p. -/
def cubicDenominator (p : Nat) (X : Complex) : Complex :=
  ((CubicPrimes.factorDegrees p).map fun f => 1-X^f).prod

theorem local_euler_identity (p : Nat) (hp : Near.IsPrime p) (X : Complex) :
    cubicDenominator p X=(1-X)*rayPolynomial p X := by
  rw [rayPolynomial_eq p hp]
  unfold cubicDenominator
  rw [← residue_degrees p hp]
  exact NonCM.cubic_local_induction _ X

theorem bad_factors (X : Complex) :
    cubicDenominator 2 X=1-X ∧ rayPolynomial 2 X=1 ∧
    cubicDenominator 3 X=1-X ∧ rayPolynomial 3 X=1 := by
  have c (p : Nat) (h : p=2 ∨ p=3) : cubicDenominator p X=1-X ∧ rayPolynomial p X=1 := by
    simp only [cubicDenominator,CubicPrimes.factorDegrees,ite_eq_left h,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,Semiring.pow_one,Semiring.mul_one,rayPolynomial,
      dite_eq_right (by omega : ¬(Near.IsPrime p ∧ 3<p)),and_self]
  exact ⟨(c 2 (.inl rfl)).1,(c 2 (.inl rfl)).2,c 3 (.inr rfl)⟩

/-- A finite Euler product only visits the listed primes. -/
private theorem euler_congr (f g : Nat → Complex) (ps : List Nat) (h : ∀ p∈ps, f p=g p) :
    NonCM.eulerPart f ps=NonCM.eulerPart g ps := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  rw [h p hp]

/-- Truncated Euler identity for any finite list of rational primes,
including both conductor primes and all splitting types. -/
theorem finite_euler_identity (ps : List Nat) (h : ∀ p∈ps, Near.IsPrime p) (X : Nat → Complex) :
    NonCM.eulerPart (fun p => cubicDenominator p (X p)) ps =
      NonCM.eulerPart (fun p => 1-X p) ps * NonCM.eulerPart (fun p => rayPolynomial p (X p)) ps := by
  have fieldEq := euler_congr (fun p => cubicDenominator p (X p))
    (fun p => NonCM.cubicPolynomial (localType p) (X p)) ps (fun p hp =>
      congrArg (fun v : List Nat => (v.map (fun d => 1-X p^d)).prod) (residue_degrees p (h p hp)).symm)
  have rayEq := euler_congr (fun p => rayPolynomial p (X p))
    (fun p => NonCM.heckePolynomial (localType p) (X p)) ps (fun p hp => rayPolynomial_eq p (h p hp) _)
  rw [fieldEq,rayEq]; exact NonCM.cubic_finite_induction _ _ _

noncomputable def primeVariable (s : Complex) (p : Nat) : Complex := cpow (p : Real) (-s)

noncomputable def cubicPartial (s : Complex) (n : Nat) : Complex :=
  (s-1)*NonCM.eulerPart (fun p => cubicDenominator p (primeVariable s p)) (primesBelow n)
noncomputable def rationalPartial (s : Complex) (n : Nat) : Complex :=
  (s-1)*NonCM.eulerPart (fun p => 1-primeVariable s p) (primesBelow n)
noncomputable def rayPartial (s : Complex) (n : Nat) : Complex :=
  NonCM.eulerPart (fun p => rayPolynomial p (primeVariable s p)) (primesBelow n)

theorem partial_identity (s : Complex) (n : Nat) : cubicPartial s n=rationalPartial s n*rayPartial s n := by
  unfold cubicPartial rationalPartial rayPartial
  rw [finite_euler_identity _ (fun p hp => (mem_primesBelow.mp hp).2),Semiring.mul_assoc]

/-- Independent identifications of the three analytic functions with their
specific arithmetic Euler products on Re(s)>1, and regularity on Re(s)>1/2.
The field and rational zeta functions are multiplied by s−1 here. -/
structure EulerContinuations (K Q L : Complex → Complex) : Prop where
  cubic (s : Complex) (_ : 1<s.re) : SeqLimit (cubicPartial s) (K s)
  rational (s : Complex) (_ : 1<s.re) : SeqLimit (rationalPartial s) (Q s)
  ray (s : Complex) (_ : 1<s.re) : SeqLimit (rayPartial s) (L s)
  cubicHol : AnalyticOn K (fun s => 1/2<s.re)
  rationalHol : AnalyticOn Q (fun s => 1/2<s.re)
  rayHol : AnalyticOn L (fun s => 1/2<s.re)

private theorem cubicPartial_eq (s : Complex) (n : Nat) : cubicPartial s n =
    (s-1)*NonCM.eulerPart (fun p => NonCM.cubicPolynomial (localType p) (primeVariable s p)) (primesBelow n) := by
  apply congrArg ((s-1)*·)
  apply euler_congr; intro p hp
  exact congrArg (fun v : List Nat => (v.map (fun d => 1-primeVariable s p^d)).prod)
    (residue_degrees p (mem_primesBelow.mp hp).2).symm

private theorem rayPartial_eq (s : Complex) (n : Nat) : rayPartial s n =
    NonCM.eulerPart (fun p => NonCM.heckePolynomial (localType p) (primeVariable s p)) (primesBelow n) := by
  apply euler_congr; intro p hp; exact rayPolynomial_eq p (mem_primesBelow.mp hp).2 _

noncomputable def EulerContinuations.realization {K Q L : Complex → Complex} (H : EulerContinuations K Q L) :
    NonCM.CubicEulerRealization K Q L where
  localType := localType
  places := primesBelow
  variableAt := primeVariable
  cubicEuler s right := by simpa only [cubicPartial_eq] using
    (show SeqLimit (fun n => cubicPartial s n) (K s) from H.cubic s right)
  rationalEuler := H.rational
  rayEuler s right := by simpa only [rayPartial_eq] using
    (show SeqLimit (fun n => rayPartial s n) (L s) from H.ray s right)
  cubicHol := H.cubicHol
  rationalHol := H.rationalHol
  rayHol := H.rayHol

theorem factorization {K Q L : Complex → Complex} (H : EulerContinuations K Q L)
    (s : Complex) (hs : 1/2<s.re) : K s=Q s*L s :=
  NonCM.cubic_artin_factorization H.realization s hs

theorem nonvanishing {K Q L : Complex → Complex} (H : EulerContinuations K Q L)
    (s : Complex) (hs : 1/2<s.re) (q : Q s≠0) (ray : L s≠0) : K s≠0 := by
  rw [factorization H s hs]
  exact fun z => (Field.of_mul_eq_zero z).elim q ray

end RH.ERH.CubicEuler
