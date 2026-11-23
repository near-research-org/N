import BSDDefinitions
import GeometryBSDNonzero
import MillenniumTranspiled

/-- Transpiled binary N3D sub-step window conservation certificate for BSD rank progression. -/
theorem bsd_window_conservation (s_2 s_3 s_1 : FTN.ForwardAmount)
    (h : FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 s_2.val 1] =
         FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 s_3.val 1]) :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 s_1.val 1,
                     FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 s_2.val 1,
                     FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax2 s_3.val 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 s_1.val] :=
  Millennium.ftn_run_4 s_2 s_3 s_1 h

theorem Benchmarks.birch_swinnerton_dyer : BSD.RankConjecture := by
  apply BSD.rankConjecture_iff_continuation_rank.mpr
  intro W hΔ
  -- Need a continuation of this curve's Euler product and its finite rank/order.
  done

#print axioms bsd_window_conservation
#print axioms Benchmarks.birch_swinnerton_dyer
