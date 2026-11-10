/-
Adapted from PrimeNumberTheoremAnd, Apache-2.0, by Alex Kontorovich and contributors.
Upstream baseline: c39a751132c88b6e8080b74c74023fd95b3d8be0.
Source: PrimeNumberTheoremAnd/Erdos970/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
This is a previously adapted local namespaced source, not upstream verbatim.
Source SHA256: 7a92a2aebfed9eaedaabdb4089cde4af4f85137d816790d68cc46b5cad56fbb1
Integration changes: import paths; Wiener/Consequences truncated after the needed theorem.
-/
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Erdos970

open Filter Real

theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end Erdos970

#print axioms Erdos970.Real.tendsto_pow_log_div_pow_atTop
