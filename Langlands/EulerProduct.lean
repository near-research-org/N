module

public import N
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# A single prime and its repetitions

The vertical period depends on the prime. Each local series converges for
positive real part. Mathlib takes their product to the right of one.
-/

open Complex

namespace N.EulerProduct

/-- One contribution of a prime to the Dirichlet series. -/
@[expose] public noncomputable def weight (p : {p : ℕ // Nat.Prime p}) (s : ℂ) :=
  (p : ℂ) ^ (-s)

/-- The real coordinate determines the size of each successive contribution. -/
public theorem weight_norm (p : {p : ℕ // Nat.Prime p}) (s : ℂ) :
    ‖weight p s‖ = (p : ℝ) ^ (-s.re) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.property.pos
  rw [weight, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp, neg_re]

/-- Advancing by one turn in the imaginary direction recovers the same weight. -/
public theorem periodic (p : {p : ℕ // Nat.Prime p}) :
    Function.Periodic (weight p) (↑(2 * Real.pi / Real.log (p : ℝ)) * I) := by
  intro s
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.property.one_lt
  have nz : (↑(Real.log (p : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.log_pos hp).ne'
  have pos := zero_lt_one.trans hp
  have ne : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [weight, weight, cpow_def_of_ne_zero ne, cpow_def_of_ne_zero ne,
    ← ofReal_natCast, ← ofReal_log pos.le, ofReal_div, ofReal_mul, ofReal_ofNat]
  set a : ℂ := ↑(Real.log (p : ℝ))
  rw [show a * -(s + 2 * ↑Real.pi / a * I) = a * -s + -(2 * ↑Real.pi * I) by
        field_simp
        ring,
      exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]

/-- The k-th repetition is exactly the Dirichlet weight of the prime power. -/
public theorem repetition (p : {p : ℕ // Nat.Prime p}) (s : ℂ) (k : ℕ) :
    weight p s ^ k = (↑(p.val ^ k) : ℂ) ^ (-s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, pow_succ', Nat.cast_mul, natCast_mul_cpow]
    rfl

/-- Sum over all nonnegative multiplicities of the prime. -/
@[expose] public noncomputable def factor (p : {p : ℕ // Nat.Prime p}) (s : ℂ) :=
  ∑' k : ℕ, weight p s ^ k

/-- At positive real part the successive powers contract. -/
public theorem contract (p : {p : ℕ // Nat.Prime p}) {s : ℂ} (hs : 0 < s.re) :
    ‖weight p s‖ < 1 := by
  rw [weight_norm]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt)
    (neg_lt_zero.mpr hs)

/-- The geometric sum is the local factor used by Mathlib. -/
public theorem factor_eq (p : {p : ℕ // Nat.Prime p}) {s : ℂ} (hs : 0 < s.re) :
    factor p s = (1 - weight p s)⁻¹ :=
  tsum_geometric_of_norm_lt_one (contract p hs)

/-- Subtracting one shifted copy undoes the sum over every repetition. -/
public theorem factor_roundTrip (p : {p : ℕ // Nat.Prime p}) {s : ℂ} (hs : 0 < s.re) :
    RoundTrip (fun z : ℂ ↦ factor p s * z) (fun z ↦ z - weight p s * z) Eq :=
  fun z ↦ by
    change factor p s * z - weight p s * (factor p s * z) = z
    have ne : 1 - weight p s ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      have lt := contract p hs
      rw [← h, norm_one] at lt
      exact (lt_irrefl _ lt)
    rw [← one_sub_mul, factor_eq p hs, mul_inv_cancel_left₀ ne]

/-- The product of all prime factors converges to Mathlib's zeta function. -/
public theorem product {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ factor p s) (riemannZeta s) :=
  (riemannZeta_eulerProduct_hasProd hs).congr_fun
    fun p ↦ factor_eq p (zero_lt_one.trans hs)

end N.EulerProduct
