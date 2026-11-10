import GeometryBSDNonzero

namespace Benchmarks.BSD

/-- The original unconditional BSD target after eliminating finite analytic
order as an independent obligation. The whole remaining existence/equality
goal stays open; none of it is supplied as an assumption. -/
theorem bsd_after_finite_order : RankConjecture := by
  apply rankConjecture_iff_continuation_rank.mpr
  intro W hΔ
  -- Construct the actual continuation and identify its analytic order with
  -- the rational-point rank. Uniqueness and finite analytic order are proved.
  done

end Benchmarks.BSD

#print axioms Benchmarks.BSD.bsd_after_finite_order
