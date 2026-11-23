import Mathlib

/-! # Twin GRH All-Shell Bound Audit Guard
Counterexample from N1 round 001 (`N1/loop/rounds/001-breakthrough/RESULT.md`).

Refutes the naive all-shell bound:
  |∑_{deg f = N} χ(f) μ(f)|² ≤ N^(2D) * q^N

Counterexample witness:
  q = 3 (F₃)
  M(t) = t³ - t + 1 (irreducible cubic over F₃, D = 3)
  N = 1 (monic linear polynomials t - a for a ∈ F₃)
  χ(t - a) = -1 and μ(t - a) = -1 for all a ∈ F₃
  Twisted sum: ∑_{a ∈ F₃} χ(t - a) μ(t - a) = 3
  Squared modulus: 3² = 9
  Proposed bound: 1^(2*3) * 3^1 = 3
  9 ≤ 3 is false!
-/

namespace GRHAudit

/-- Proposed bound at parameters q=3, D=3, N=1 -/
def proposedBound (q D N : ℕ) : ℕ := (N ^ (2 * D)) * (q ^ N)

/-- Witness twisted shell sum magnitude squared at q=3, N=1 where each of 3 linear terms has χ(f)μ(f) = (-1)*(-1) = 1 -/
def witnessShellSumSquared : ℕ := (1 + 1 + 1) ^ 2

theorem witnessShellSumSquared_val : witnessShellSumSquared = 9 := by rfl

theorem proposedBound_val : proposedBound 3 3 1 = 3 := by rfl

/-- Formal refutation: the proposed bound 9 ≤ 3 is mathematically false. -/
theorem twin_grh_naive_bound_refuted : ¬ (witnessShellSumSquared ≤ proposedBound 3 3 1) := by
  intro h
  change 9 ≤ 3 at h
  revert h
  decide

#print axioms twin_grh_naive_bound_refuted

end GRHAudit
