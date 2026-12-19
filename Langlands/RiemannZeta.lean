module

public import N
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Zeta as a reversible operation

To the right of one, the Dirichlet series of the arithmetic zeta function gives
the outward map and the series of Möbius signs gives its inverse. Elsewhere we
test reversibility directly on Mathlib's continued function.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace N.RiemannZeta

/-- Observe arithmetic zeta in its half-plane of absolute convergence. -/
public theorem arithmetic {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (ζ n : ℂ)) s = riemannZeta s :=
  LSeries_zeta_eq_riemannZeta hs

/-- Act on a complex value by the analytic zeta function. -/
@[expose] public noncomputable def scale (s z : ℂ) := riemannZeta s * z

/-- Read back a value using the Dirichlet series of the Möbius function. -/
@[expose] public noncomputable def recover (s z : ℂ) :=
  LSeries (fun n ↦ (μ n : ℂ)) s * z

/-- The two absolutely convergent series multiply to one. -/
public theorem inverse {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * LSeries (fun n ↦ (μ n : ℂ)) s = 1 :=
  (arithmetic hs) ▸ LSeries_zeta_mul_Lseries_moebius hs

/-- Every complex input survives the zeta–Möbius round trip. -/
public theorem zeta_roundTrip {s : ℂ} (hs : 1 < s.re) :
    RoundTrip (scale s) (recover s) Eq :=
  fun z ↦ by
    change recover s (scale s z) = z
    rw [recover, scale, ← mul_assoc, mul_comm _ (riemannZeta s), inverse hs, one_mul]

/-- The opposite order recovers the input as well. -/
public theorem moebius_roundTrip {s : ℂ} (hs : 1 < s.re) :
    RoundTrip (recover s) (scale s) Eq :=
  fun z ↦ by
    change scale s (recover s z) = z
    rw [recover, scale, ← mul_assoc, inverse hs, one_mul]

/-- At a zero, multiplication identifies zero and one. No decoder can undo it. -/
public theorem reversible_iff (s : ℂ) :
    (∃ read : ℂ → ℂ, RoundTrip (scale s) read Eq) ↔ riemannZeta s ≠ 0 :=
  ⟨fun ⟨_, cycle⟩ zero ↦
    zero_ne_one (cycle.injective (lhs := 0) (rhs := 1) (by simp [scale, zero])),
   fun h ↦ ⟨fun z ↦ z / riemannZeta s, fun z ↦ mul_div_cancel_left₀ z h⟩⟩

/-- Remove the pole before continuing the inverse identity. The factor s − 1
allows the product to be compared even at the pole. -/
public theorem regularized_iff {s : ℂ} (hs : s ≠ 1) (factor : ℂ) :
    RoundTrip (scale s) (fun z ↦ factor * z) Eq ↔
      riemannZeta₁ s * factor = s - 1 :=
  have formula : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs)]
  ⟨fun cycle ↦ by
    rw [formula, mul_assoc]
    have done : factor * (riemannZeta s * 1) = 1 := cycle 1
    rw [mul_one, mul_comm] at done
    rw [done, mul_one],
   fun h z ↦ by
    change factor * (riemannZeta s * z) = z
    rw [formula, mul_assoc] at h
    have inv : riemannZeta s * factor = 1 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hs) (by rw [h, mul_one])
    rw [← mul_assoc, mul_comm factor, inv, one_mul]⟩

end N.RiemannZeta
