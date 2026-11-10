import BSDDefinitions
import GeometryBSDNonzero

theorem Benchmarks.birch_swinnerton_dyer : BSD.RankConjecture := by
  apply BSD.rankConjecture_iff_continuation_rank.mpr
  intro W hΔ
  -- Need a continuation of this curve's Euler product and its finite rank/order.
  done

#print axioms Benchmarks.birch_swinnerton_dyer
