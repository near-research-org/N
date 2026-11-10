import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Sequences

/-! Simultaneous return of finitely many phases to one at arbitrarily large times.
The proof uses recurrence of powers in a compact group, applied to a finite torus.
No rational independence assumption on the frequencies is needed. -/
namespace WeilPhaseRecurrence
open Filter Complex
open scoped Topology

/-- Finitely many real phases simultaneously approach one along a strictly increasing
sequence of natural times. In particular, the recurrence times are unbounded. -/
theorem exists_phase_sequence {ι : Type*} [Fintype ι] (phase : ι → ℝ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i,
      Tendsto (fun k ↦ Complex.exp (((u k : ℝ) * phase i : ℝ) * Complex.I))
        atTop (𝓝 1) := by
  let g : ι → Circle := fun i ↦ Circle.exp (phase i)
  obtain ⟨u, hmono, hu⟩ := (mapClusterPt_one_atTop_pow g).tendsto_subseq
  refine ⟨u, hmono, fun i ↦ ?_⟩
  have hc : Continuous (fun z : ι → Circle ↦ (z i : ℂ)) := by fun_prop
  have hh := (hc.tendsto (1 : ι → Circle)).comp hu
  simpa only [Function.comp_def, Pi.pow_apply, Pi.one_apply, g,
    ← Circle.exp_natCast_mul, Circle.coe_exp, Circle.coe_one] using hh

/-- Arbitrarily large integer times make every phase as close to one as prescribed. -/
theorem exists_nat_phase_return {ι : Type*} [Fintype ι] (phase : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ i,
      ‖Complex.exp (((n : ℝ) * phase i : ℝ) * Complex.I) - 1‖ < ε := by
  obtain ⟨u, hmono, hu⟩ := exists_phase_sequence phase
  have he : ∀ᶠ k in atTop, ∀ i,
      ‖Complex.exp (((u k : ℝ) * phase i : ℝ) * Complex.I) - 1‖ < ε := by
    rw [Filter.eventually_all]
    intro i
    have hh := ((hu i).sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    have := hh.eventually (gt_mem_nhds (by simpa using hε : ‖(1 : ℂ) - 1‖ < ε))
    simpa using this
  obtain ⟨k, hkN, hk⟩ := (he.and (eventually_ge_atTop N)).exists
  exact ⟨u k, (hmono.id_le k).trans' hk, hkN⟩

/-- Real-time form with a strict, arbitrary lower bound. -/
theorem exists_real_phase_return {ι : Type*} [Fintype ι] (phase : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ x : ℝ, R < x ∧ ∀ i,
      ‖Complex.exp ((x * phase i : ℝ) * Complex.I) - 1‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  obtain ⟨n, hn, hh⟩ := exists_nat_phase_return phase hε N
  exact ⟨n, hN.trans_le (by exact_mod_cast hn), hh⟩

/-- The same simultaneous recurrence, indexed by an arbitrary finite set. -/
theorem exists_phase_sequence_finset {ι : Type*} (s : Finset ι) (phase : ι → ℝ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i ∈ s,
      Tendsto (fun k ↦ Complex.exp (((u k : ℝ) * phase i : ℝ) * Complex.I))
        atTop (𝓝 1) := by
  obtain ⟨u, hm, hu⟩ := exists_phase_sequence (fun i : s ↦ phase i)
  exact ⟨u, hm, fun i hi ↦ hu ⟨i, hi⟩⟩

/-- info: 'WeilPhaseRecurrence.exists_phase_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_phase_sequence
/-- info: 'WeilPhaseRecurrence.exists_nat_phase_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_nat_phase_return
/-- info: 'WeilPhaseRecurrence.exists_real_phase_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_real_phase_return
/-- info: 'WeilPhaseRecurrence.exists_phase_sequence_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_phase_sequence_finset
end WeilPhaseRecurrence
