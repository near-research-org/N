import FTN

/-!
Exact port of algebra.py's Cayley–Dickson multiplication convention. Polynomial
norm identities replace its random samples through dimension eight. Explicit
nonassociativity and a dimension-sixteen zero divisor are exact counterexamples.
This does not classify all composition algebras or identify any with particles.
-/
namespace Physics.ParticleAlgebra.Cayley

abbrev CD (R : Type*) : ℕ → Type _
  | 0 => R
  | n+1 => CD R n × CD R n

variable {R : Type*} [CommRing R]

def zero : (n : ℕ) → CD R n
  | 0 => 0
  | n+1 => (zero n, zero n)

def add : (n : ℕ) → CD R n → CD R n → CD R n
  | 0, a, b => a+b
  | n+1, a, b => (add n a.1 b.1, add n a.2 b.2)

def neg : (n : ℕ) → CD R n → CD R n
  | 0, a => -a
  | n+1, a => (neg n a.1, neg n a.2)

def conj : (n : ℕ) → CD R n → CD R n
  | 0, a => a
  | n+1, a => (conj n a.1, neg n a.2)

/-- `(a,b)(c,d)=(ac-conj(d)b, da+b conj(c))`, exactly algebra.py. -/
def product : (n : ℕ) → CD R n → CD R n → CD R n
  | 0, a, b => a*b
  | n+1, a, b =>
    (add n (product n a.1 b.1) (neg n (product n (conj n b.2) a.2)),
     add n (product n b.2 a.1) (product n a.2 (conj n b.1)))

def normSq : (n : ℕ) → CD R n → R
  | 0, a => a^2
  | n+1, a => normSq n a.1 + normSq n a.2

def basis : (n i : ℕ) → CD R n
  | 0, i => if i=0 then 1 else 0
  | n+1, i => if i < 2^n then (basis n i, zero n)
    else (zero n, basis n (i-2^n))

theorem real_norm_product (a b : CD R 0) :
    normSq 0 (product 0 a b) = normSq 0 a * normSq 0 b := by
  simp [normSq, product]
  ring

theorem complex_norm_product (x y : CD R 1) :
    normSq 1 (product 1 x y) = normSq 1 x * normSq 1 y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [normSq, product, add, neg, conj]
  ring

/-- The two-coordinate level is the actual complex multiplication used by FTN. -/
def ofComplex (z : ℂ) : CD ℝ 1 := (z.re,z.im)

theorem ofComplex_mul (z w : ℂ) :
    ofComplex (z*w) = product 1 (ofComplex z) (ofComplex w) := by
  ext <;> simp [ofComplex, product, add, neg, conj, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem ofComplex_normSq (z : ℂ) : normSq 1 (ofComplex z) = Complex.normSq z := by
  simp [ofComplex, normSq, Complex.normSq_apply, pow_two]

/-- This level contains every existing FTN clock, without selecting a larger
algebra or interpreting its coordinates as particles. -/
noncomputable def clock (p : ℕ) (t : ℝ) : CD ℝ 1 := ofComplex (N.ball p t)

theorem clock_product (p : ℕ) (t u : ℝ) :
    clock p (t+u) = product 1 (clock p t) (clock p u) := by
  simp only [clock, N.ball_add, ofComplex_mul]

theorem clock_normSq (p : ℕ) (t : ℝ) : normSq 1 (clock p t) = 1 := by
  rw [clock, ofComplex_normSq, Complex.normSq_eq_norm_sq, N.norm_ball]
  norm_num

theorem quaternion_norm_product (x y : CD R 2) :
    normSq 2 (product 2 x y) = normSq 2 x * normSq 2 y := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases y with ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp [normSq, product, add, neg, conj]
  ring

set_option maxHeartbeats 1000000 in
theorem octonion_norm_product (x y : CD R 3) :
    normSq 3 (product 3 x y) = normSq 3 x * normSq 3 y := by
  rcases x with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩
  rcases y with ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,⟨⟨m,n⟩,⟨o,p⟩⟩⟩
  simp [normSq, product, add, neg, conj]
  ring

/-- A concrete nonassociative triple in the actual source convention. -/
theorem octonion_nonassociative :
    product 3 (product 3 (basis 3 1 : CD ℝ 3) (basis 3 2)) (basis 3 4) ≠
      product 3 (basis 3 1) (product 3 (basis 3 2) (basis 3 4)) := by
  norm_num [product, add, neg, conj, basis, zero]

noncomputable def sedenionA : CD ℝ 4 := add 4 (basis 4 3) (basis 4 10)
noncomputable def sedenionB : CD ℝ 4 := add 4 (basis 4 6) (neg 4 (basis 4 15))

/-- Both factors have squared norm two, while their product is zero. -/
theorem sedenion_zero_divisor :
    normSq 4 sedenionA = 2 ∧ normSq 4 sedenionB = 2 ∧
      product 4 sedenionA sedenionB = zero 4 := by
  norm_num [sedenionA, sedenionB, product, normSq, add, neg, conj, basis, zero]

theorem sedenion_norm_not_multiplicative :
    ¬ ∀ a b : CD ℝ 4, normSq 4 (product 4 a b) = normSq 4 a * normSq 4 b := by
  intro h
  obtain ⟨ha,hb,hp⟩ := sedenion_zero_divisor
  have hh := h sedenionA sedenionB
  rw [ha,hb,hp] at hh
  norm_num [normSq,zero] at hh

/-- Associative FTN composition cannot literally contain the entire octonion
product through a faithful multiplication-preserving reading. This does not
exclude octonion-derived operators or a different interpretation of composites. -/
theorem no_faithful_associative_reading {A : Type*} [Semigroup A]
    (f : CD ℝ 3 → A) (hf : Function.Injective f)
    (hm : ∀ a b, f (product 3 a b) = f a * f b) : False := by
  apply octonion_nonassociative
  apply hf
  simp only [hm, mul_assoc]

end Physics.ParticleAlgebra.Cayley
#print axioms Physics.ParticleAlgebra.Cayley.real_norm_product
#print axioms Physics.ParticleAlgebra.Cayley.complex_norm_product
#print axioms Physics.ParticleAlgebra.Cayley.clock_product
#print axioms Physics.ParticleAlgebra.Cayley.clock_normSq
#print axioms Physics.ParticleAlgebra.Cayley.quaternion_norm_product
#print axioms Physics.ParticleAlgebra.Cayley.octonion_norm_product
#print axioms Physics.ParticleAlgebra.Cayley.octonion_nonassociative
#print axioms Physics.ParticleAlgebra.Cayley.sedenion_zero_divisor
#print axioms Physics.ParticleAlgebra.Cayley.sedenion_norm_not_multiplicative
#print axioms Physics.ParticleAlgebra.Cayley.no_faithful_associative_reading
