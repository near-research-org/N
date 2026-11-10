import FTN
import RHBridge

namespace Benchmarks

/-- Cancellation of the force actually computed by FTN, at every scale. -/
def SpinBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    ‖((N.tickForce n : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- This bridge is proved without assuming the benchmark or a new law of N. -/
theorem rh_of_spin_bound (h : SpinBound) : RiemannHypothesis := by
  apply LowerLeg.riemannHypothesis_of_no_zeros_right
  intro s hs hs1
  apply LowerLeg.zeta_ne_zero_of_half_lt ?_ hs hs1
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun n => ?_⟩
  simpa only [N.tickForce_eq_walk, N.walk_eq_moebius, Int.cast_sum] using hC n

/-- The usual Dirichlet GRH, including all nonzero moduli and all characters.
Only zeros in the open critical strip are claimed to lie on the critical line. -/
def GeneralizedRiemannHypothesis : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Reading the same FTN spin through a character; this is not a new rule. -/
noncomputable def twistedSpin {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, ((N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)

theorem twistedSpin_eq_moebius {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twistedSpin χ n =
      ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ (k : ZMod q) := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [N.tickSpin_eq_spin, N.spin_eq_moebius k (Finset.mem_Icc.mp hk).1]

end Benchmarks

#print axioms Benchmarks.rh_of_spin_bound
#print axioms Benchmarks.twistedSpin_eq_moebius
