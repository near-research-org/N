import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Classical readouts of the normalized inverse-square quaternion pair kernel.
For antiparallel unit headings the scalar part of the product is one. At
planar separation (x,h), the weighted scalar is 1/(x²+h²). Multiplying by
the measured height gives the upper-half-plane Poisson kernel up to 1/π.
The two variables here label preparations of the pair. -/

namespace QuaternionParticleMath

noncomputable section

def heightReadout (x h : ℝ) : ℝ := h / (x ^ 2 + h ^ 2)

/-- Offset h is the miss distance for a pair passing with opposite unit
headings. Its line-of-sight angle measured from the transverse normal is
arctan(x/h), with axial separation x. -/
theorem sightline_derivative (x h : ℝ) (hp : 0 < h) :
    HasDerivAt (fun t : ℝ => Real.arctan (t/h)) (heightReadout x h) x := by
  convert ((hasDerivAt_id' x).div_const h).arctan using 1
  unfold heightReadout
  field_simp
  ring

/-- Axial separation grows by two length units per unit time in the
oppositely directed pass. The actual temporal angular velocity is twice H. -/
theorem passing_pair_rate (x₀ h t : ℝ) (hp : 0 < h) :
    HasDerivAt (fun u : ℝ => Real.arctan ((2*u+x₀)/h))
      (2 * heightReadout (2*t+x₀) h) t := by
  simpa only [Function.comp_def, mul_comm (heightReadout (2*t+x₀) h)] using
    (sightline_derivative (2*t+x₀) h hp).comp t
      ((hasDerivAt_const_mul (x := t) (2 : ℝ)).add_const x₀)

private theorem square_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 2) (2*x) x := by
  simpa using hasDerivAt_pow 2 x

private theorem dx_first (x h : ℝ) (hp : 0 < h) :
    deriv (fun t => heightReadout t h) x = (-2*h)*x / (x^2+h^2)^2 := by
  have hn : x^2+h^2 ≠ 0 := by positivity
  have hx := (hasDerivAt_const x h).fun_div
    ((square_derivative x).add_const (h^2)) hn
  calc
    _ = _ := hx.deriv
    _ = _ := by ring

private theorem dh_first (x h : ℝ) (hp : 0 < h) :
    deriv (heightReadout x) h = (x^2-h^2) / (x^2+h^2)^2 := by
  have hn : x^2+h^2 ≠ 0 := by positivity
  have hh := (hasDerivAt_id' h).fun_div
    ((square_derivative h).const_add (x^2)) hn
  calc
    _ = _ := hh.deriv
    _ = _ := by ring

/-- The ordinary Laplacian of the offset-weighted scalar vanishes at every
positive height. Both second partials are Mathlib derivatives. -/
theorem heightReadout_harmonic (x h : ℝ) (hp : 0 < h) :
    deriv (fun t => deriv (fun u => heightReadout u h) t) x +
      deriv (fun t => deriv (heightReadout x) t) h = 0 := by
  have hn : (x^2+h^2)^2 ≠ 0 := by positivity
  have hx := (hasDerivAt_const_mul (-2*h)).fun_div
    (((square_derivative x).add_const (h^2)).fun_pow 2) hn
  have hh := ((square_derivative h).const_sub (x^2)).fun_div
    (((square_derivative h).const_add (x^2)).fun_pow 2) hn
  have he : (fun t => deriv (heightReadout x) t) =ᶠ[nhds h]
      (fun t => (x^2-t^2) / (x^2+t^2)^2) := by
    filter_upwards [lt_mem_nhds hp] with t ht using dh_first x t ht
  simp_rw [dx_first _ h hp]
  rw [he.deriv_eq, hx.deriv, hh.deriv]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- On a positive ray the distance-weighted inverse-square scalar is the
derivative of the ordinary logarithm. -/
theorem distance_weighted_scalar (r : ℝ) (hr : 0 < r) :
    r * (1 / r^2) = deriv Real.log r := by
  rw [Real.deriv_log]
  field_simp

end
end QuaternionParticleMath
