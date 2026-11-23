import OneSided
import Landau

/-! **One side is enough, unconditionally.** Codex's Landau lemma and Mellin holomorphy
(codex-landau/Landau.lean) discharge the two classical hypotheses of `one_sided_implies_RH`. -/

theorem landauLemma_holds : LandauLemma :=
  fun f hf hm _ hconv G _ hr hG hFG =>
    Landau.landau_extend f hf hm hconv G hr hG (by simpa [Landau.mellin1] using hFG)

theorem mellinHolomorphy_holds : MellinHolomorphy :=
  fun f hm _ hconv => by simpa [Landau.mellin1] using Landau.mellin1_differentiableOn f hm hconv

/-- **If the direction walk never rises above C·N^(1/2+ε), the Riemann hypothesis holds.** -/
theorem RH_of_oneSided_walk (h : OneSidedWalkBound) : RiemannHypothesis :=
  one_sided_implies_RH landauLemma_holds mellinHolomorphy_holds h

#print axioms RH_of_oneSided_walk
