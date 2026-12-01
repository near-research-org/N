import grh.Arithmetic

/-! The finite ray quotient of ℤ[ω] modulo 6, where ω²+ω+1=0. -/

set_option autoImplicit false

namespace RH.ERH

@[ext] structure Eisenstein where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace Eisenstein
open Lean.Grind Std

def zero : Eisenstein := ⟨0,0⟩
def one : Eisenstein := ⟨1,0⟩
def omegaElt : Eisenstein := ⟨0,1⟩
def add (x y : Eisenstein) : Eisenstein := ⟨x.a+y.a,x.b+y.b⟩
def neg (x : Eisenstein) : Eisenstein := ⟨-x.a,-x.b⟩
def sub (x y : Eisenstein) : Eisenstein := ⟨x.a-y.a,x.b-y.b⟩
def mul (x y : Eisenstein) : Eisenstein :=
  ⟨x.a*y.a-x.b*y.b, x.a*y.b+x.b*y.a-x.b*y.b⟩
def conj (x : Eisenstein) : Eisenstein := ⟨x.a-x.b,-x.b⟩
def norm (x : Eisenstein) : Int := x.a*x.a-x.a*x.b+x.b*x.b

@[ton_law] theorem mul_assoc (x y z : Eisenstein) : mul (mul x y) z=mul x (mul y z) := by
  ext <;> dsimp [mul] <;> grind only

@[ton_law] theorem mul_comm (x y : Eisenstein) : mul x y=mul y x := by
  ext <;> dsimp [mul] <;> grind only

@[ton_fold] theorem one_mul (x : Eisenstein) : mul one x=x := by
  ext <;> dsimp [one,mul] <;> grind only

@[ton_fold] theorem norm_mul (x y : Eisenstein) : norm (mul x y)=norm x*norm y := by
  dsimp [norm,mul]; grind only

@[ton_fold] theorem conj_mul (x y : Eisenstein) : conj (mul x y)=mul (conj x) (conj y) := by
  ext <;> dsimp [conj,mul] <;> grind only

theorem norm_pos {x : Eisenstein} (nz : x≠zero) : 0<norm x := by
  have s := OrderedRing.sq_nonneg (a:=2*x.a-x.b)
  have t := OrderedRing.sq_nonneg (a:=x.b)
  by_cases b : x.b=0
  · have a : x.a≠0 := fun h => nz (Eisenstein.ext h b)
    have pos : 0<x.a*x.a := by
      by_cases p : 0<x.a
      · exact Int.mul_pos p p
      · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    dsimp [norm]; grind only
  · have pos : 0<x.b*x.b := by
      by_cases p : 0<x.b
      · exact Int.mul_pos p p
      · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    dsimp [norm]; grind only

def unitOf : Fin 6 → Eisenstein
  | 0 => ⟨1,0⟩
  | 1 => ⟨-1,0⟩
  | 2 => ⟨0,1⟩
  | 3 => ⟨0,-1⟩
  | 4 => ⟨-1,-1⟩
  | _ => ⟨1,1⟩

law unit_norm : ∀ i, norm (unitOf i)=1

theorem norm_one_unit {x : Eisenstein} (h : norm x=1) : ∃ i : Fin 6, x=unitOf i := by
  change x.a*x.a-x.a*x.b+x.b*x.b=1 at h
  have bound (t : Int) (sq : 3*(t*t) ≤ 4) : -1≤t ∧ t≤1 := by
    have p : ¬ 2≤t := fun large => by
      have v := Int.mul_nonneg (show 0 ≤ t-2 by omega) (show 0 ≤ t+2 by omega)
      grind only
    have q : ¬ t≤ -2 := fun small => by
      have v := Int.mul_nonneg_of_nonpos_of_nonpos (show t+2≤0 by omega) (show t-2≤0 by omega)
      grind only
    omega
  have a := bound x.a (by have := OrderedRing.sq_nonneg (a:=2*x.b-x.a); grind only)
  have b := bound x.b (by have := OrderedRing.sq_nonneg (a:=2*x.a-x.b); grind only)
  have ha : x.a = -1 ∨ x.a=0 ∨ x.a=1 := by omega
  have hb : x.b = -1 ∨ x.b=0 ∨ x.b=1 := by omega
  rcases x with ⟨ax,bx⟩
  change ax = -1 ∨ ax=0 ∨ ax=1 at ha
  change bx = -1 ∨ bx=0 ∨ bx=1 at hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | decide | (exfalso; revert h; decide)

def CoprimeSix (x : Eisenstein) : Prop := norm x%2≠0 ∧ norm x%3≠0


attribute [local instance] Semiring.natCast Ring.intCast

abbrev Residue (n : Nat) := Fin n × Fin n

def reduce (n : Nat) [NeZero n] (x : Eisenstein) : Residue n := (x.a,x.b)
def resMul {n : Nat} [NeZero n] (x y : Residue n) : Residue n :=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1-x.2*y.2)
def resConj {n : Nat} [NeZero n] (x : Residue n) : Residue n := (x.1-x.2,-x.2)
def resNorm {n : Nat} [NeZero n] (x : Residue n) : Fin n := x.1*x.1-x.1*x.2+x.2*x.2

@[ton_fold] theorem reduce_mul (n : Nat) [NeZero n] (x y : Eisenstein) :
    reduce n (mul x y)=resMul (reduce n x) (reduce n y) := by
  simp only [mul,reduce,resMul,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul]

@[ton_fold] theorem reduce_conj (n : Nat) [NeZero n] (x : Eisenstein) :
    reduce n (conj x)=resConj (reduce n x) := by
  simp only [conj,reduce,resConj,Ring.intCast_sub,Ring.intCast_neg]

theorem resNorm_reduce (n : Nat) [NeZero n] (x : Eisenstein) :
    resNorm (reduce n x)=((norm x : Int):Fin n) := by
  simp only [norm,reduce,resNorm,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul]

private theorem coprime_res (x : Eisenstein) : CoprimeSix x ↔
    resNorm (reduce 2 x) ≠ 0 ∧ resNorm (reduce 3 x) ≠ 0 := by
  simp only [CoprimeSix,resNorm_reduce]
  simp only [ne_eq]
  rw [IsCharP.intCast_eq_zero_iff (α:=Fin 2) 2 (norm x),IsCharP.intCast_eq_zero_iff (α:=Fin 3) 3 (norm x)]
  rfl

theorem coprimeSix_mul_iff (x y : Eisenstein) :
    CoprimeSix (mul x y) ↔ CoprimeSix x ∧ CoprimeSix y := by
  unfold CoprimeSix
  rw [norm_mul,Int.mul_emod (norm x) (norm y) 2,Int.mul_emod (norm x) (norm y) 3]
  have two (x y : Int) : ((x%2)*(y%2))%2=0 ↔ x%2=0 ∨ y%2=0 := by
    have ax : x%2=0 ∨ x%2=1 := by omega
    have by' : y%2=0 ∨ y%2=1 := by omega
    rcases ax with h|h <;> rcases by' with g|g <;> rw [h,g] <;> decide
  have three (x y : Int) : ((x%3)*(y%3))%3=0 ↔ x%3=0 ∨ y%3=0 := by
    have ax : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
    have by' : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
    rcases ax with h|h|h <;> rcases by' with g|g|g <;> rw [h,g] <;> decide
  simp only [ne_eq]
  rw [two,three]; grind only

theorem coprime_unit (i : Fin 6) : CoprimeSix (unitOf i) := by
  rw [CoprimeSix,unit_norm]; decide

/-- Discrete logarithm on F₄ˣ in the basis 1,ω. The value at zero is
unused by the multiplicativity theorem. -/
def logTwo (x : Residue 2) : Fin 3 :=
  if x.2=0 then 0 else if x.1=0 then 1 else 2

/-- The unique global unit congruent to a given unit of ℤ[ω]/(3). -/
def indexThree (s : Residue 3) : Fin 6 :=
  if s.2=0 then (if s.1=1 then 0 else 1)
  else if s.1=0 then (if s.2=1 then 2 else 3)
  else if s.1=2 then 4 else 5

theorem unique_unit_mod_three (s : Residue 3) (h : resNorm s ≠ 0) :
    reduce 3 (unitOf (indexThree s))=s ∧
      ∀ i, reduce 3 (unitOf i)=s → i=indexThree s := by
  obtain ⟨a,b⟩ := s
  revert a b
  decide

theorem logTwo_injective {s t : Residue 2} (hs : resNorm s≠0) (ht : resNorm t≠0)
    (h : logTwo s=logTwo t) : s=t := by
  obtain ⟨a,b⟩ := s
  obtain ⟨c,d⟩ := t
  revert a b c d
  decide

private theorem logTwo_mul (s t : Residue 2) (hs : resNorm s ≠ 0) (ht : resNorm t ≠ 0) :
    logTwo (resMul s t)=logTwo s+logTwo t := by
  obtain ⟨a,b⟩ := s; obtain ⟨c,d⟩ := t
  revert a b c d
  decide

private def correction (s : Residue 3) := logTwo (reduce 2 (unitOf (indexThree s)))

/-- The logarithm modulo 2 after choosing the unique primary associate
congruent to 1 modulo 3. Values are additive modulo three. -/
def rayChar (x : Eisenstein) : Fin 3 := logTwo (reduce 2 x)-correction (reduce 3 x)

theorem rayChar_mul {x y : Eisenstein} (hx : CoprimeSix x) (hy : CoprimeSix y) :
    rayChar (mul x y)=rayChar x+rayChar y := by
  have correction_mul (s t : Residue 3) (hs : resNorm s ≠ 0) (ht : resNorm t ≠ 0) :
      correction (resMul s t)=correction s+correction t := by
    obtain ⟨a,b⟩ := s; obtain ⟨c,d⟩ := t
    revert a b c d
    decide
  obtain ⟨x₂,x₃⟩ := (coprime_res x).mp hx
  obtain ⟨y₂,y₃⟩ := (coprime_res y).mp hy
  simp only [rayChar,reduce_mul,logTwo_mul _ _ x₂ y₂,correction_mul _ _ x₃ y₃]
  grind only

law rayChar_unit : ∀ i : Fin 6, rayChar (unitOf i)=0

theorem rayChar_unit_mul (i : Fin 6) {x : Eisenstein} (hx : CoprimeSix x) :
    rayChar (mul (unitOf i) x)=rayChar x := by
  rw [rayChar_mul (coprime_unit i) hx,rayChar_unit,AddCommMonoid.zero_add]

def CongruentSix (x y : Eisenstein) : Prop := (x.a-y.a)%6=0 ∧ (x.b-y.b)%6=0

theorem congruentSix_iff (x y : Eisenstein) :
    CongruentSix x y ↔ reduce 2 x=reduce 2 y ∧ reduce 3 x=reduce 3 y := by
  have cast_eq_iff (n : Nat) [NeZero n] (x y : Int) :
      (x:Fin n)=(y:Fin n) ↔ (x-y)%n=0 := by
    rw [← IsCharP.intCast_eq_zero_iff (α:=Fin n) n (x-y),Ring.intCast_sub]
    constructor <;> intro e <;> grind only
  simp only [CongruentSix,reduce,Prod.mk.injEq,cast_eq_iff]
  omega

theorem rayChar_congr {x y : Eisenstein} (h : CongruentSix x y) : rayChar x=rayChar y := by
  obtain ⟨h2,h3⟩ := (congruentSix_iff x y).mp h
  rw [rayChar,rayChar,h2,h3]


def matchingUnit (x : Eisenstein) := unitOf (indexThree (reduce 3 x))
def primary (x : Eisenstein) := mul (conj (matchingUnit x)) x

theorem norm_conj (x : Eisenstein) : norm (conj x)=norm x := by dsimp [norm,conj]; grind only

theorem mul_conj (x : Eisenstein) : mul x (conj x)=⟨norm x,0⟩ := by
  ext <;> dsimp [mul,norm,conj] <;> grind only

theorem recover_primary (x : Eisenstein) : mul (matchingUnit x) (primary x)=x := by
  rw [primary,← mul_assoc,mul_conj,matchingUnit,unit_norm]
  exact one_mul x

theorem primary_mod_three {x : Eisenstein} (hx : CoprimeSix x) : reduce 3 (primary x)=(1,0) := by
  let s := reduce 3 x
  have h := (coprime_res x).mp hx
  rw [primary,reduce_mul,reduce_conj,matchingUnit,(unique_unit_mod_three _ h.2).1]
  change resMul (resConj s) s=(1,0)
  have residueIdentity (a b : Fin 3) (hn : resNorm (a,b)≠0) : resMul (resConj (a,b)) (a,b)=(1,0) := by
    revert a b; decide
  exact residueIdentity _ _ h.2

private theorem logTwo_conj (s : Residue 2) : logTwo (resConj s)= -logTwo s := by
  obtain ⟨a,b⟩ := s; revert a b; decide

private theorem coprime_primary {x : Eisenstein} (hx : CoprimeSix x) : CoprimeSix (primary x) := by
  apply (coprimeSix_mul_iff ..).mpr
  exact ⟨by rw [CoprimeSix,norm_conj,matchingUnit,unit_norm]; decide,hx⟩

theorem log_primary {x : Eisenstein} (hx : CoprimeSix x) : logTwo (reduce 2 (primary x))=rayChar x := by
  have c : CoprimeSix (conj (matchingUnit x)) := by rw [CoprimeSix,norm_conj,matchingUnit,unit_norm]; decide
  rw [primary,reduce_mul,logTwo_mul _ _ ((coprime_res _).mp c).1 ((coprime_res _).mp hx).1,
    reduce_conj,logTwo_conj]
  dsimp only [matchingUnit,rayChar,correction]
  grind only

theorem rayChar_conj {x : Eisenstein} (hx : CoprimeSix x) : rayChar (conj x)= -rayChar x := by
  have invert (s : Residue 3) (h : resNorm s≠0) : correction (resConj s)= -correction s := by
    obtain ⟨a,b⟩ := s; revert a b; decide
  simp only [rayChar,reduce_conj,logTwo_conj,invert _ ((coprime_res x).mp hx).2]
  grind only

/-- Complete classification of the invertible residue classes modulo the
global units: two generators have the same value exactly when an associate
of one is congruent to the other modulo 6. -/
theorem rayChar_eq_iff {x y : Eisenstein} (hx : CoprimeSix x) (hy : CoprimeSix y) :
    rayChar x=rayChar y ↔ ∃ i : Fin 6, CongruentSix x (mul (unitOf i) y) := by
  have congr_left (a : Eisenstein) {x y : Eisenstein} (h : CongruentSix x y) :
      CongruentSix (mul a x) (mul a y) := by
    obtain ⟨u,v⟩ := (congruentSix_iff x y).mp h
    apply (congruentSix_iff ..).mpr
    simp only [reduce_mul,u,v,and_self]
  constructor
  · intro eq
    have h2 := logTwo_injective ((coprime_res _).mp (coprime_primary hx)).1
      ((coprime_res _).mp (coprime_primary hy)).1 ((log_primary hx).trans (eq.trans (log_primary hy).symm))
    have h3 := (primary_mod_three hx).trans (primary_mod_three hy).symm
    have lift := congr_left (matchingUnit x) ((congruentSix_iff ..).mpr ⟨h2,h3⟩)
    rw [recover_primary,primary,← mul_assoc] at lift
    obtain ⟨i,hi⟩ := norm_one_unit (x:=mul (matchingUnit x) (conj (matchingUnit y))) (by
      rw [norm_mul,norm_conj,matchingUnit,matchingUnit,unit_norm,unit_norm]; decide)
    exact ⟨i,hi ▸ lift⟩
  · rintro ⟨i,h⟩
    exact (rayChar_congr h).trans (rayChar_unit_mul i hy)

def primeSeven : Eisenstein := ⟨3,1⟩
def primeThirtyOne : Eisenstein := ⟨6,1⟩

theorem prime_values :
    norm primeSeven=7 ∧ CoprimeSix primeSeven ∧ rayChar primeSeven=1 ∧
    CoprimeSix (conj primeSeven) ∧ rayChar (conj primeSeven)=2 ∧
    norm primeThirtyOne=31 ∧ CoprimeSix primeThirtyOne ∧ rayChar primeThirtyOne=0 := by
  unfold CoprimeSix; decide

theorem rayChar_onto (c : Fin 3) : ∃ x : Eisenstein, CoprimeSix x ∧ rayChar x=c := by
  have choices : c=0 ∨ c=1 ∨ c=2 := by revert c; decide
  rcases choices with rfl|rfl|rfl
  · exact ⟨one,by unfold CoprimeSix; decide,by decide⟩
  · exact ⟨primeSeven,prime_values.2.1,prime_values.2.2.1⟩
  · exact ⟨conj primeSeven,prime_values.2.2.2.1,prime_values.2.2.2.2.1⟩

/-- Actual equal-norm generators with distinct values exclude descent
through every function of the absolute norm. -/
theorem rayChar_not_norm (f : Int → Fin 3) :
    ¬ ∀ x : Eisenstein, CoprimeSix x → f (norm x)=rayChar x := by
  intro h
  have x := h primeSeven prime_values.2.1
  have y := h (conj primeSeven) prime_values.2.2.2.1
  rw [norm_conj,prime_values.2.2.2.2.1] at y
  rw [prime_values.2.2.1] at x
  exact (by decide : (1:Fin 3)≠2) (x.symm.trans y)

/-- Realize the additive label in the three actual cube roots of unity. -/
def cubicValue : Fin 3 → Eisenstein
  | 0 => one
  | 1 => omegaElt
  | _ => ⟨-1,-1⟩

law cubicValue_add : ∀ a b : Fin 3, cubicValue (a+b)=mul (cubicValue a) (cubicValue b)

law seven_hecke_trace :
    add (cubicValue (rayChar primeSeven)) (cubicValue (rayChar (conj primeSeven)))=⟨-1,0⟩ ∧
    mul (cubicValue (rayChar primeSeven)) (cubicValue (rayChar (conj primeSeven)))=one

/-- Evaluation ω ↦ 4 at the split prime over 7. -/
def evalSeven (x : Eisenstein) : Fin 7 := (x.a : Fin 7)+4*(x.b : Fin 7)

theorem evalSeven_mul (x y : Eisenstein) : evalSeven (mul x y)=evalSeven x*evalSeven y := by
  simp only [evalSeven,mul,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_add]
  grind only

/-- The residue map has kernel (3+ω). This identifies the generator in
the trace calculation with a genuine degree-one prime ideal. -/
theorem seven_divides_iff (x : Eisenstein) :
    (∃ y : Eisenstein, x=mul primeSeven y) ↔ evalSeven x=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [evalSeven_mul,show evalSeven primeSeven=0 by decide,Semiring.zero_mul]
  · intro h
    have m : (((x.a+4*x.b : Int):Fin 7))=0 := by
      simpa only [evalSeven,Ring.intCast_add,Ring.intCast_mul,show ((4 : Int):Fin 7)=4 by decide] using h
    obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero ((IsCharP.intCast_eq_zero_iff (α:=Fin 7) 7 _).mp m)
    refine ⟨⟨2*t-x.b,x.b-t⟩,?_⟩
    ext <;> dsimp only [mul,primeSeven] <;> grind only

theorem seven_prime_ideal (x y : Eisenstein) (h : ∃ q, mul x y=mul primeSeven q) :
    (∃ r, x=mul primeSeven r) ∨ (∃ s, y=mul primeSeven s) := by
  have e := (seven_divides_iff _).mp h
  rw [evalSeven_mul] at e
  have prime : ∀ u v : Fin 7, u*v=0 → u=0 ∨ v=0 := by decide
  exact (prime _ _ e).imp (seven_divides_iff x).mpr (seven_divides_iff y).mpr

/-- Explicit inverse to simultaneous reduction modulo 2 and 3, coordinate
by coordinate. The two CRT idempotents are 3 and 4 modulo 6. -/
def crtLift (r : Residue 2) (s : Residue 3) : Eisenstein :=
  ⟨3*(r.1.val:Int)+4*s.1.val,3*(r.2.val:Int)+4*s.2.val⟩

theorem crtLift_reduces (r : Residue 2) (s : Residue 3) :
    reduce 2 (crtLift r s)=r ∧ reduce 3 (crtLift r s)=s := by
  obtain ⟨a,b⟩ := r; obtain ⟨c,d⟩ := s
  revert a b c d; decide

/-- A residue is a unit exactly when its norm is nonzero, in both local
rings used by the modulus-six character. -/
law residue_units :
    (∀ a b : Fin 2, resNorm (a,b)≠0 ↔ ∃ c d : Fin 2, resMul (a,b) (c,d)=(1,0)) ∧
    (∀ a b : Fin 3, resNorm (a,b)≠0 ↔ ∃ c d : Fin 3, resMul (a,b) (c,d)=(1,0))

/-- Modulo 2 every nonzero residue is a unit and its discrete logarithm
gives a bijection from those three units to Z/3Z. -/
law two_is_field :
    (∀ a b : Fin 2, resNorm (a,b)=0 ↔ a=0 ∧ b=0) ∧
    (∀ j : Fin 3, ∃ a b : Fin 2, resNorm (a,b)≠0 ∧ logTwo (a,b)=j)

/-- Neither removing the inert prime 2 nor lowering the ramified exponent
at 3 preserves the character. The second congruence is modulo 2(1−ω). -/
law conductor_witnesses :
    (reduce 3 primeSeven = reduce 3 (unitOf 2) ∧ rayChar primeSeven≠rayChar (unitOf 2)) ∧
    (sub primeSeven (unitOf 4) = mul (mul ⟨2,0⟩ (sub one omegaElt)) ⟨1,1⟩ ∧
      rayChar primeSeven≠rayChar (unitOf 4))

/-- The two degree-one primes at 7 are distinguished by their residue maps.
Conjugation sends one kernel to the other, so primality of the second ideal follows. -/
theorem conjugate_seven_divides_iff (x : Eisenstein) :
    (∃ y, x=mul (conj primeSeven) y) ↔ evalSeven (conj x)=0 := by
  have invol (t : Eisenstein) : conj (conj t)=t := by ext <;> dsimp [conj] <;> grind only
  rw [← seven_divides_iff]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨conj y,by rw [conj_mul,invol]⟩
  · rintro ⟨y,h⟩; exact ⟨conj y,by rw [← invol x,h,conj_mul]⟩

theorem seven_euler_split :
    mul primeSeven (conj primeSeven)=⟨7,0⟩ ∧
    ¬ (∃ z, (conj primeSeven)=mul primeSeven z) := by
  constructor
  · decide
  · rw [seven_divides_iff]; decide


end Eisenstein
end RH.ERH
