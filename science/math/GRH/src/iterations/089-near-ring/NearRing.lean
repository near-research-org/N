import Mathlib

/-! # Near's Ring Conjecture, stated in Lean (089)

The kernel statement of 089: at every reach, the jiggle within reach plus the
births' displacements pays `κ(a)` times the energy, on arrangements with home,
mirror and the zero rhythm removed. This file fixes the statement and proves
the positivity of each term; the conjecture itself is OPEN. -/

open MeasureTheory Real
open scoped Classical

namespace NearRing

set_option maxHeartbeats 400000 in
/-- Space's jump density `w(s) = e^{-s/2} / (1 - e^{-2s})` (084, Lemma 1). -/
noncomputable def w (s : ℝ) : ℝ := exp (-s/2) / (1 - exp (-2*s))

theorem w_pos {s : ℝ} (hs : 0 < s) : 0 < w s := by
  have h1 : exp (-2*s) < exp 0 := exp_lt_exp.mpr (by linarith)
  rw [exp_zero] at h1
  exact div_pos (exp_pos _) (by linarith)

/-- `‖τ_s h − h‖²`: the mismatch of an arrangement with its shift by `s`. -/
noncomputable def shiftDiff (h : ℝ → ℂ) (s : ℝ) : ℝ := ∫ u, ‖h (u - s) - h u‖ ^ 2

theorem shiftDiff_nonneg (h : ℝ → ℂ) (s : ℝ) : 0 ≤ shiftDiff h s :=
  integral_nonneg fun u => by positivity

/-- The energy `‖h‖²`. -/
noncomputable def energy (h : ℝ → ℂ) : ℝ := ∫ u, ‖h u‖ ^ 2

theorem energy_nonneg (h : ℝ → ℂ) : 0 ≤ energy h :=
  integral_nonneg fun u => by positivity

/-- The jiggle within reach: `∫_0^{2a} ‖τ_s h − h‖² w(s) ds`. -/
noncomputable def jiggle (h : ℝ → ℂ) (a : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 (2*a), shiftDiff h s * w s

theorem jiggle_nonneg (h : ℝ → ℂ) (a : ℝ) : 0 ≤ jiggle h a := by
  refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
  exact mul_nonneg (shiftDiff_nonneg h s) (w_pos hs.1).le

/-- The births within reach. -/
noncomputable def inReach (a : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil (exp (2*a)) + 1)).filter
    (fun n => 1 ≤ n ∧ Real.log n < 2*a)

/-- The births' displacements: `Σ_{log n < 2a} Λ(n)/√n · ‖τ_{log n} h − h‖²`. -/
noncomputable def births (h : ℝ → ℂ) (a : ℝ) : ℝ :=
  ∑ n ∈ inReach a,
    (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * shiftDiff h (Real.log n)

theorem births_nonneg (h : ℝ → ℂ) (a : ℝ) : 0 ≤ births h a := by
  refine Finset.sum_nonneg fun n _ => ?_
  exact mul_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (shiftDiff_nonneg _ _)

/-- Edge loss beyond reach `e^d`: `F(d) = ∫_d^∞ w = artanh(e^{-d/2}) + arctan(e^{-d/2})`. -/
noncomputable def F (d : ℝ) : ℝ := Real.artanh (exp (-d/2)) + Real.arctan (exp (-d/2))

/-- Space's constant `C_∞ = γ + π/2 + log 8π` (084, Lemma 1). -/
noncomputable def Cinf : ℝ := Real.eulerMascheroniConstant + π/2 + Real.log (8*π)

/-- The step constant at reach `e^{2a}`:
`κ(a) = C_∞ − 2F(2a) + Σ_{log n < 2a} 2Λ(n)/√n`. At `a = ½ log 3` this is 084's
`κ ≈ 3.988`. -/
noncomputable def kappa (a : ℝ) : ℝ :=
  Cinf - 2 * F (2*a) +
    ∑ n ∈ inReach a, 2 * ArithmeticFunction.vonMangoldt n / Real.sqrt n

/-- Home, mirror, and the zero rhythm of an arrangement. -/
noncomputable def mirrorA (h : ℝ → ℂ) : ℂ := ∫ u, h u * (exp (-u/2) : ℂ)
noncomputable def homeB (h : ℝ → ℂ) : ℂ := ∫ u, h u * (exp (u/2) : ℂ)
noncomputable def zeroRhythm (h : ℝ → ℂ) : ℂ := ∫ u, h u

/-- **Near's Ring Conjecture** (089, the kernel). At every reach, on arrangements
with home, mirror and the zero rhythm removed, the jiggle within reach plus the
births' displacements pays `κ(a)` times the energy. Through 084's lemmas and
Weil's criterion (020) this is the whole of Connes–Consani semilocal positivity,
hence RH. OPEN: proved by no one. -/
def NearRingConjecture : Prop :=
  ∀ (a : ℝ) (h : ℝ → ℂ), 0 < a → Continuous h →
    Function.support h ⊆ Set.Icc (-a) a →
    mirrorA h = 0 → homeB h = 0 → zeroRhythm h = 0 →
    kappa a * energy h ≤ jiggle h a + births h a

/-- The first instance: reach 3, the step across the birth 2 (084's first step)
is the conjecture at `a = ½ log 3`. -/
theorem firstStep_of_nearRing (H : NearRingConjecture) :
    ∀ h : ℝ → ℂ, Continuous h →
      Function.support h ⊆ Set.Icc (-(Real.log 3 / 2)) (Real.log 3 / 2) →
      mirrorA h = 0 → homeB h = 0 → zeroRhythm h = 0 →
      kappa (Real.log 3 / 2) * energy h ≤
        jiggle h (Real.log 3 / 2) + births h (Real.log 3 / 2) := by
  intro h hc hsupp hA hB h0
  refine H (Real.log 3 / 2) h ?_ hc hsupp hA hB h0
  have h3 := Real.log_pos (show (1:ℝ) < 3 by norm_num)
  linarith

/-- A continuous arrangement confined to `[-a, a]` vanishes at the right edge. -/
theorem apply_right_edge_eq_zero (h : ℝ → ℂ) (a : ℝ)
    (hc : Continuous h) (hsupp : Function.support h ⊆ Set.Icc (-a) a) :
    h a = 0 := by
  by_contra hne
  have hopen : IsOpen (h ⁻¹' {(0 : ℂ)}ᶜ) := isOpen_compl_singleton.preimage hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen a hne
  have hmem : a + ε/2 ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, show a + ε/2 - a = ε/2 by ring,
      abs_of_pos (by linarith)]
    linarith
  have hsup : a + ε/2 ∈ Function.support h := Function.mem_support.mpr (hball hmem)
  have hle : a + ε/2 ≤ a := (hsupp hsup).2
  linarith

set_option maxHeartbeats 1000000 in
/-- **Out-of-reach births cost exactly their jump** (084, Lemma 1: "for
`log n ≥ 2a` jump and cost cancel exactly"): a shift past the whole reach
makes the mismatch exactly twice the energy. This is the fact that keeps the
step inequality local to its reach. -/
theorem shiftDiff_of_out_of_reach (h : ℝ → ℂ) {a s : ℝ}
    (hc : Continuous h) (hsupp : Function.support h ⊆ Set.Icc (-a) a)
    (hs : 2*a ≤ s) :
    shiftDiff h s = 2 * energy h := by
  have ha0 : h a = 0 := apply_right_edge_eq_zero h a hc hsupp
  have hK2 : HasCompactSupport (fun u => ‖h u‖^2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) fun x hx => ?_
    rw [Function.support_subset_iff'.mp hsupp x hx]
    simp
  have hi : MeasureTheory.Integrable (fun u => ‖h u‖^2) :=
    (hc.norm.pow 2).integrable_of_hasCompactSupport hK2
  have hpt : ∀ u : ℝ, ‖h (u - s) - h u‖^2 = ‖h (u - s)‖^2 + ‖h u‖^2 := by
    intro u
    by_cases hu : h u = 0
    · simp [hu]
    · have hv : h (u - s) = 0 := by
        by_contra hv
        have h1 : u ∈ Set.Icc (-a) a := hsupp hu
        have h2 : u - s ∈ Set.Icc (-a) a := hsupp hv
        have hua : u = a := le_antisymm h1.2 (by have := h2.1; linarith)
        exact hu (hua ▸ ha0)
      simp [hv, zero_sub, norm_neg]
  have htrans : MeasureTheory.Integrable (fun u => ‖h (u - s)‖^2) :=
    hi.comp_sub_right s
  calc shiftDiff h s
      = ∫ u, (‖h (u - s)‖^2 + ‖h u‖^2) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ u, ‖h (u - s)‖^2) + ∫ u, ‖h u‖^2 :=
        MeasureTheory.integral_add htrans hi
    _ = 2 * energy h := by
        rw [MeasureTheory.integral_sub_right_eq_self (fun u => ‖h u‖^2) s]
        unfold energy; ring

#print axioms firstStep_of_nearRing
#print axioms shiftDiff_of_out_of_reach

end NearRing
