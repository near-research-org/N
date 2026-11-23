import ParticleAlgebraCayley

/-!
Exact cross-product checks from algebra.py, using its checked Cayley–Dickson
multiplication. For pure quaternions and octonions the imaginary product is
orthogonal to both inputs and satisfies the squared-length identity. The same
construction fails that identity for an explicit pure sedenion pair.

These are identities of the selected algebras, not a classification of possible
cross products or a derivation of physical space or particle coordinates from FTN.
-/
namespace Physics.ParticleAlgebra.Cross

open Cayley

variable {R : Type*} [CommRing R]

/-- The scalar coordinate, with the same recursive coordinate ordering as the source. -/
def scalar : (n : ℕ) → CD R n → R
  | 0, a => a
  | n+1, a => scalar n a.1

/-- Clear the scalar coordinate, preserving all imaginary coordinates. -/
def imaginary : (n : ℕ) → CD R n → CD R n
  | 0, _ => 0
  | n+1, a => (imaginary n a.1, a.2)

def dot : (n : ℕ) → CD R n → CD R n → R
  | 0, a, b => a*b
  | n+1, a, b => dot n a.1 b.1 + dot n a.2 b.2

/-- Exactly the suite's `x = mul(a,b); x[0] = 0`. -/
def cross (n : ℕ) (a b : CD R n) : CD R n := imaginary n (product n a b)

/-- The imaginary product on the three pure quaternion coordinates. -/
theorem quaternion_cross (a b : CD R 2) (ha : scalar 2 a = 0)
    (hb : scalar 2 b = 0) :
    dot 2 (cross 2 a b) a = 0 ∧ dot 2 (cross 2 a b) b = 0 ∧
      normSq 2 (cross 2 a b) = normSq 2 a * normSq 2 b - (dot 2 a b)^2 := by
  rcases a with ⟨⟨a₀,a₁⟩,⟨a₂,a₃⟩⟩
  rcases b with ⟨⟨b₀,b₁⟩,⟨b₂,b₃⟩⟩
  simp only [scalar] at ha hb
  subst a₀
  subst b₀
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cross, imaginary, product, add, neg, conj, dot, normSq] <;> ring

set_option maxHeartbeats 2000000 in
/-- The imaginary product on the seven pure octonion coordinates. -/
theorem octonion_cross (a b : CD R 3) (ha : scalar 3 a = 0)
    (hb : scalar 3 b = 0) :
    dot 3 (cross 3 a b) a = 0 ∧ dot 3 (cross 3 a b) b = 0 ∧
      normSq 3 (cross 3 a b) = normSq 3 a * normSq 3 b - (dot 3 a b)^2 := by
  rcases a with ⟨⟨⟨a₀,a₁⟩,⟨a₂,a₃⟩⟩,⟨⟨a₄,a₅⟩,⟨a₆,a₇⟩⟩⟩
  rcases b with ⟨⟨⟨b₀,b₁⟩,⟨b₂,b₃⟩⟩,⟨⟨b₄,b₅⟩,⟨b₆,b₇⟩⟩⟩
  simp only [scalar] at ha hb
  subst a₀
  subst b₀
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cross, imaginary, product, add, neg, conj, dot, normSq] <;> ring

/-- The existing zero-divisor witnesses are pure and orthogonal. -/
theorem sedenion_witnesses_pure_orthogonal :
    scalar 4 sedenionA = 0 ∧ scalar 4 sedenionB = 0 ∧
      dot 4 sedenionA sedenionB = 0 := by
  norm_num [scalar, dot, sedenionA, sedenionB, add, neg, basis, zero]

/-- In fifteen imaginary coordinates the suite's squared-length identity fails:
the left side is zero and the right side is four for this pair. -/
theorem sedenion_cross_counterexample :
    normSq 4 (cross 4 sedenionA sedenionB) = 0 ∧
      normSq 4 sedenionA * normSq 4 sedenionB -
        (dot 4 sedenionA sedenionB)^2 = 4 := by
  obtain ⟨ha, hb, hp⟩ := sedenion_zero_divisor
  obtain ⟨_, _, hd⟩ := sedenion_witnesses_pure_orthogonal
  constructor
  · rw [cross, hp]
    norm_num [imaginary, zero, normSq]
  · rw [ha, hb, hd]
    norm_num

theorem sedenion_cross_identity_false :
    ¬ ∀ a b : CD ℝ 4, scalar 4 a = 0 → scalar 4 b = 0 →
      normSq 4 (cross 4 a b) = normSq 4 a * normSq 4 b - (dot 4 a b)^2 := by
  intro h
  obtain ⟨ha, hb, _⟩ := sedenion_witnesses_pure_orthogonal
  obtain ⟨hl, hr⟩ := sedenion_cross_counterexample
  have bad := h sedenionA sedenionB ha hb
  rw [hl, hr] at bad
  norm_num at bad

end Physics.ParticleAlgebra.Cross

#print axioms Physics.ParticleAlgebra.Cross.quaternion_cross
#print axioms Physics.ParticleAlgebra.Cross.octonion_cross
#print axioms Physics.ParticleAlgebra.Cross.sedenion_witnesses_pure_orthogonal
#print axioms Physics.ParticleAlgebra.Cross.sedenion_cross_counterexample
#print axioms Physics.ParticleAlgebra.Cross.sedenion_cross_identity_false
