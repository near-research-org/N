import Window
import Base

/-! **125: the step only needs to climb, not to visit every reach.** Positivity at a reach gives it
at every shorter reach, so positivity at reaches growing without bound is reflection positivity.
The step may therefore jump: PosAt L → PosAt L' for some L' > L + 1 suffices, with L' chosen freely
(for instance where the newly reached births are few). -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection

noncomputable section

/-- Positivity at a reach gives it at every shorter reach. -/
theorem posAt_mono {L L' : ℝ} (h : L ≤ L') (hL' : PosAt L') : PosAt L := by
  intro f hf hfs
  exact hL' f hf (hfs.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))

/-- **Unbounded reaches suffice.** -/
theorem reflection_of_unbounded (h : ∀ L₀ : ℝ, ∃ L ≥ L₀, PosAt L) : ReflectionPositive :=
  reflection_of_reaches fun L _ => by
    obtain ⟨L', hL', hp⟩ := h L
    exact posAt_mono hL' hp

/-- **A jumping step suffices:** from the base, if every positive reach climbs by at least one to
some positive reach, reflection positivity holds. -/
theorem reflection_of_jumps
    (hstep : ∀ L > 0, PosAt L → ∃ L' ≥ L + 1, PosAt L') : ReflectionPositive := by
  obtain ⟨L₀, hL₀, hbase⟩ := base
  have hclimb : ∀ n : ℕ, ∃ L ≥ L₀ + n, PosAt L := by
    intro n
    induction n with
    | zero => exact ⟨L₀, by simp, hbase⟩
    | succ n ih =>
      obtain ⟨L, hL, hp⟩ := ih
      obtain ⟨L', hL', hp'⟩ := hstep L (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) hp
      exact ⟨L', by push_cast; linarith, hp'⟩
  refine reflection_of_unbounded fun M => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (M - L₀)
  obtain ⟨L, hL, hp⟩ := hclimb n
  exact ⟨L, by linarith, hp⟩

#print axioms reflection_of_jumps

end
end N.Split
