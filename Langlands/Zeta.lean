module

public import Langlands.Moebius

/-!
# Arithmetic zeta and Möbius inversion

Dirichlet convolution with ζ accumulates values over divisors. Convolution
with μ recovers them. Both operations act on the entire arithmetic function.
-/

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace N.Zeta

variable {R : Type*} [Ring R]

/-- Accumulate an arithmetic function by convolving it with zeta. -/
@[expose] public def accumulate (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ζ * f

/-- Recover the original values by convolving with Möbius. -/
@[expose] public def recover (f : ArithmeticFunction R) : ArithmeticFunction R :=
  μ * f

/-- At n, accumulation adds the values at all positive divisors of n. -/
public theorem accumulate_apply (f : ArithmeticFunction R) (n : ℕ) :
    accumulate f n = ∑ d ∈ n.divisors, f d :=
  ArithmeticFunction.coe_zeta_mul_apply

/-- Recovery weights each factorization n = a * b by the Möbius sign of a. -/
public theorem recover_apply (f : ArithmeticFunction R) (n : ℕ) :
    recover f n = ∑ pair ∈ n.divisorsAntidiagonal, (μ pair.1 : R) * f pair.2 :=
  ArithmeticFunction.mul_apply

/-- Accumulating and then recovering preserves every value. -/
public theorem zetaRoundTrip :
    RoundTrip (accumulate (R := R)) recover Eq :=
  fun f ↦ by
    change (μ * (ζ * f) : ArithmeticFunction R) = f
    rw [← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]

/-- Recovering and then accumulating preserves every value. -/
public theorem moebiusRoundTrip :
    RoundTrip (recover (R := R)) accumulate Eq :=
  fun f ↦ by
    change (ζ * (μ * f) : ArithmeticFunction R) = f
    rw [← mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, one_mul]

/-- The divisors of every n other than one admit a complete sign-reversing
round trip. At zero Mathlib takes the divisor set to be empty. -/
public theorem paired_divisors_iff (n : ℕ) : Moebius.Paired n.divisors ↔ n ≠ 1 := by
  rw [Moebius.paired_iff_sum_zero, ← accumulate_apply μ n, accumulate,
    ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
  simp

end N.Zeta
