import FTN
import SpinProjection
import Statements

/-!
# Finite projections of sampled return-cycle positions

The indices are pairs `(n, a)` with `a < n ≤ R` and `a.Coprime n`.
The position `ball n a` is a sample of a continuous cycle; `n` need not
be prime and is not the name of an additional prime spin. The finite sum
of pairwise real projections equals the square of the accumulated scalar
reading. Its stated growth bound implies the Riemann Hypothesis.

These are finite sums, not native angular integrals. The multiplication
used to calculate a real projection is not FTN origin-meeting composition.
The identity proved here does not establish the conversation's claimed
integral of two arbitrary prime spins. Standard axioms only.
-/

namespace N

open Finset

/-- Samples indexed by positive cycle periods n and coprime positions a < n. -/
def arrows (R : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 R).sigma fun n => (range n).filter fun a => a.Coprime n

/-- The finite position sum equals the core's accumulated integer reading. -/
theorem sum_arrows (R : ℕ) : ∑ p ∈ arrows R, ball p.1 (p.2 : ℝ) = ((walk R : ℤ) : ℂ) := by
  unfold arrows
  rw [Finset.sum_sigma]
  exact (Projection.walk_eq_sum_ball R).symm

/-- One arrow against another: the projection, the cosine of the turn between them. -/
theorem ball_mul_conj (n a m b : ℕ) :
    (ball n (a : ℝ) * (starRingEnd ℂ) (ball m (b : ℝ))).re
      = Real.cos (τ * ((a : ℝ) / n - (b : ℝ) / m)) := by
  unfold ball
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : Complex.I * (τ : ℂ) * ((a : ℝ) : ℂ) / (n : ℂ)
      + (starRingEnd ℂ) (Complex.I * (τ : ℂ) * ((b : ℝ) : ℂ) / (m : ℂ))
      = ((τ * ((a : ℝ) / n - (b : ℝ) / m) : ℝ) : ℂ) * Complex.I := by
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- **The pair projection:** over every two arrows, the projection of one on the other. -/
noncomputable def pairProjection (R : ℕ) : ℝ :=
  ∑ p ∈ arrows R, ∑ q ∈ arrows R,
    Real.cos (τ * ((p.2 : ℝ) / p.1 - (q.2 : ℝ) / q.1))

/-- The pair projection is the square of the accumulated scalar reading. This ordinary
multiplication is not the origin-meeting meaning of FTN composition. -/
theorem pairProjection_eq (R : ℕ) : pairProjection R = ((walk R : ℤ) : ℝ) ^ 2 := by
  have hprod : (∑ p ∈ arrows R, ball p.1 (p.2 : ℝ)) *
      (starRingEnd ℂ) (∑ q ∈ arrows R, ball q.1 (q.2 : ℝ))
      = ∑ p ∈ arrows R, ∑ q ∈ arrows R, ball p.1 (p.2 : ℝ) * (starRingEnd ℂ) (ball q.1 (q.2 : ℝ)) := by
    rw [map_sum, Finset.sum_mul_sum]
  have hre := congrArg Complex.re hprod
  rw [sum_arrows] at hre
  simp only [map_intCast, Complex.re_sum, ball_mul_conj] at hre
  unfold pairProjection
  rw [← hre]
  simp [sq]

/-- The growth bound on the finite projection sum, with every positive
exponent allowance and a constant independent of the endpoint. -/
def PairProjectionLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → pairProjection R ≤ C * (R : ℝ) ^ (1 + δ)

/-- **The pair law gives the Riemann Hypothesis.** -/
theorem RH_of_pairProjectionLaw (h : PairProjectionLaw) : RiemannHypothesis := by
  apply Benchmarks.rh_of_spin_bound
  intro e he
  obtain ⟨C, hC⟩ := h (2 * e) (by linarith)
  refine ⟨Real.sqrt |C|, fun n => ?_⟩
  rw [tickForce_eq_walk, Complex.norm_intCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [walk]
    positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set p : ℝ := (n : ℝ) ^ (1 / 2 + e) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn0 _
  have hpp : p ^ 2 = (n : ℝ) ^ (1 + 2 * e) := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; congr 1; push_cast; ring
  have h1 := hC n hn
  rw [pairProjection_eq] at h1
  have hbound : ((walk n : ℤ) : ℝ) ^ 2 ≤ |C| * p ^ 2 := by
    rw [hpp]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn0 _))
  have := Real.abs_le_sqrt hbound
  rwa [Real.sqrt_mul (abs_nonneg C), Real.sqrt_sq hp0] at this

end N

#print axioms N.pairProjection_eq
#print axioms N.RH_of_pairProjectionLaw
