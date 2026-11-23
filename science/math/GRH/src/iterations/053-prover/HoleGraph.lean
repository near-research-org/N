import Prover

/-! # The hole graph: equivalent and sufficient forms of the kernel

Every edge is a law (a Lean theorem). Pick the form where N's laws get the most grip.
Converse edges (RH ⇒ each bound) are in 048-littlewood (`RH_iff_walkBound`, …). -/

open NoPriors

namespace N.Holes

theorem twoSided_walk_oneSided : EpsilonBound L → OneSidedWalkBound := fun h ε hε => by
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun N hN => (le_abs_self _).trans (hC N hN)⟩

theorem twoSided_class_oneSided : EpsilonBound M → OneSidedClassBound := fun h ε hε => by
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨C, fun N hN => (le_abs_self _).trans (hC N hN)⟩

theorem noPriors_twoSided :
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N : ℕ, leftover N ≤ C * Nat.sqrt N * root_k k N) →
      EpsilonBound L := no_priors_iff_epsilon.mp

theorem power_noPriors :
    (∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ, leftover N ^ (2 * k) ≤ D * N ^ (k + 1)) →
      (∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N : ℕ, leftover N ≤ C * Nat.sqrt N * root_k k N) :=
  no_priors_iff_power.mpr

/-- Every known form of the kernel, as a derivation down to RH. The trace names the
path; the single hole names the form. -/
def fromPower : Verita RiemannHypothesis :=
  .use (.law .oneSided)
    (.use (.arith "two-sided ⇒ one-sided" twoSided_walk_oneSided)
      (.use (.arith "no-priors ⇔ ε-form (045)" noPriors_twoSided)
        (.use (.arith "power form ⇔ no-priors (045)" power_noPriors)
          (.hole "leftover^(2k) ≤ D·N^(k+1) for every k (whole numbers only)" _))))

def fromClassTwoSided : Verita RiemannHypothesis :=
  .use (.law .oneSided) (.use (.law .positiveStacking)
    (.use (.arith "two-sided ⇒ one-sided" twoSided_class_oneSided)
      (.hole "|M(N)| ≤ C·N^(1/2+ε) (class walk, both sides)" (EpsilonBound M))))

def fromWalkOneSided : Verita RiemannHypothesis :=
  .use (.law .oneSided) (.hole "L(N) ≤ C·N^(1/2+ε) (direction walk, one side)" OneSidedWalkBound)

#eval fromPower.trace
#eval fromClassTwoSided.trace
#eval fromWalkOneSided.trace
#eval kernel.trace

theorem fromWalkOneSided_reduces : OneSidedWalkBound → RiemannHypothesis :=
  fun h => fromWalkOneSided.sound ⟨trivial, h⟩

#print axioms fromWalkOneSided_reduces
#print axioms twoSided_class_oneSided

end N.Holes
