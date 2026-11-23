import Mathlib
import LowerLeg

open MeasureTheory Real

namespace NRing

/-- The jump density `w(s) = e^{-s/2} / (1 - e^{-2s})`: space's price for a
shift of size `s`. -/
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

/-- The jiggle within reach. -/
noncomputable def jiggle (h : ℝ → ℂ) (a : ℝ) : ℝ :=
  ∫ s in Set.Ioc 0 (2*a), shiftDiff h s * w s

/-- The ticks within reach. -/
noncomputable def inReach (a : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil (exp (2*a)) + 1)).filter
    (fun n => 1 ≤ n ∧ Real.log n < 2*a)

/-- The births' displacements. -/
noncomputable def births (h : ℝ → ℂ) (a : ℝ) : ℝ :=
  ∑ n ∈ inReach a,
    (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * shiftDiff h (Real.log n)

/-- Edge loss beyond reach. -/
noncomputable def F (d : ℝ) : ℝ := Real.artanh (exp (-d/2)) + Real.arctan (exp (-d/2))

/-- Space's constant `C_∞`. -/
noncomputable def Cinf : ℝ := Real.eulerMascheroniConstant + π/2 + Real.log (8*π)

/-- The step constant at reach `e^{2a}`. -/
noncomputable def kappa (a : ℝ) : ℝ :=
  Cinf - 2 * F (2*a) +
    ∑ n ∈ inReach a, 2 * ArithmeticFunction.vonMangoldt n / Real.sqrt n

/-- Home, mirror, and the zero rhythm of an arrangement. -/
noncomputable def mirrorA (h : ℝ → ℂ) : ℂ := ∫ u, h u * (exp (-u/2) : ℂ)
noncomputable def homeB (h : ℝ → ℂ) : ℂ := ∫ u, h u * (exp (u/2) : ℂ)
noncomputable def zeroRhythm (h : ℝ → ℂ) : ℂ := ∫ u, h u

/-- **The N Ring**: at every reach, on arrangements with home, mirror and the
zero rhythm removed, the jiggle within reach plus the births' displacements
pays `κ(a)` times the energy. The ring's reading of N's balance law
(translation recorded in 090/091). -/
def TheRing : Prop :=
  ∀ (a : ℝ) (h : ℝ → ℂ), 0 < a → Continuous h →
    Function.support h ⊆ Set.Icc (-a) a →
    mirrorA h = 0 → homeB h = 0 → zeroRhythm h = 0 →
    kappa a * energy h ≤ jiggle h a + births h a

/-- The lower leg, in one named statement: N's Hypothesis ⇒ the ring
(translation, 090/091, paper) ⇒ Weil positivity (paper, 084/089 E1–E4)
⇒ RH (Lean, 020). The paper stretches are why this is a named statement and
not a theorem here. -/
abbrev TheLowerLeg : Prop :=
  (∀ (q : ℕ) (χ : DirichletCharacter ℂ q), ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ ε' : ℝ, ε ≤ ε' → ∀ x : ℕ,
      ‖∑ n ∈ Finset.Icc 1 x,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q)‖
        ≤ C * (x : ℝ) ^ ((1:ℝ)/2 + ε')) → RiemannHypothesis

/-- **The lower leg, PROVED** (Littlewood direction, formalized): the balance
⇒ RiemannHypothesis. -/
theorem lowerLeg : TheLowerLeg := LowerLeg.lower_leg

end NRing
