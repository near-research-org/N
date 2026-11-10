import ClassRH
import ThetaStacking
import RationalGlyph
import OAI.NumberTheory.DirichletL.Nonvanishing

namespace LittlewoodResults

open NoPriors

theorem classBound_iff_walkBound (θ : ℝ) (hθ : 1 / 2 ≤ θ) :
    ThetaBound θ M ↔ ThetaBound θ L :=
  (ThetaStacking.walkBound_iff_classBound θ hθ).symm

theorem zeroFreeAbove_iff_walkBound (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    ZeroFreeAbove θ ↔ ThetaBound θ L :=
  (zeroFreeAbove_iff_classBound θ hθ hθ1).trans (classBound_iff_walkBound θ hθ)

theorem zeroFreeAbove_seven_eighths : ZeroFreeAbove (7 / 8) := by
  intro s hs _
  exact OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs

theorem mertens_seven_eighths : ThetaBound (7 / 8) M :=
  (zeroFreeAbove_iff_classBound (7 / 8) (by norm_num) (by norm_num)).mp
    zeroFreeAbove_seven_eighths

theorem liouville_seven_eighths : ThetaBound (7 / 8) L :=
  (classBound_iff_walkBound (7 / 8) (by norm_num)).mp mertens_seven_eighths

theorem glyph_seven_eighths :
    ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ,
      leftover N ^ (8 * k) ≤ D * N ^ (7 * k + 1) :=
  (LittlewoodGlyph.seven_eighths_epsilon_iff_power L L_zero).mp liouville_seven_eighths

theorem RH_iff_walkBound : RiemannHypothesis ↔ EpsilonBound L :=
  RH_iff_zeroFreeAbove_half.trans
    (zeroFreeAbove_iff_walkBound (1 / 2) (by norm_num) (by norm_num))

theorem RH_iff_noPriors : RiemannHypothesis ↔ IntegerScaleBound L :=
  RH_iff_walkBound.trans no_priors_iff_epsilon.symm

theorem RH_iff_powerForm :
    RiemannHypothesis ↔
      (∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ,
        leftover N ^ (2 * k) ≤ D * N ^ (k + 1)) :=
  RH_iff_walkBound.trans epsilon_iff_power

def ZerosInStrip (θ : ℝ) : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
    1 - θ ≤ s.re ∧ s.re ≤ θ

theorem walkBound_iff_zerosInStrip (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    ThetaBound θ L ↔ ZerosInStrip θ := by
  constructor
  · exact walkTheta_confines_zeros hθ hθ1
  · intro hstrip
    apply (zeroFreeAbove_iff_walkBound θ hθ hθ1).mp
    intro s hs hs1 hz
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have hre : s.re = -2 * ((n : ℝ) + 1) := by
        rw [hn]
        simp
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [hre] at hs
      linarith
    have hr := (hstrip s hz htriv hs1).2
    linarith

theorem classBound_iff_zerosInStrip (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    ThetaBound θ M ↔ ZerosInStrip θ :=
  (classBound_iff_walkBound θ hθ).trans (walkBound_iff_zerosInStrip θ hθ hθ1)

theorem zeroFreeAbove_iff_zerosInStrip (θ : ℝ) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    ZeroFreeAbove θ ↔ ZerosInStrip θ :=
  (zeroFreeAbove_iff_walkBound θ hθ hθ1).trans (walkBound_iff_zerosInStrip θ hθ hθ1)

end LittlewoodResults

#print axioms LittlewoodResults.zeroFreeAbove_iff_classBound
#print axioms LittlewoodResults.zeroFreeAbove_iff_walkBound
#print axioms LittlewoodResults.mertens_seven_eighths
#print axioms LittlewoodResults.liouville_seven_eighths
#print axioms LittlewoodResults.glyph_seven_eighths
#print axioms LittlewoodResults.RH_iff_classBound
#print axioms LittlewoodResults.RH_iff_walkBound
#print axioms LittlewoodResults.RH_iff_noPriors
#print axioms LittlewoodResults.RH_iff_powerForm
#print axioms LittlewoodResults.walkBound_iff_zerosInStrip
#print axioms LittlewoodResults.classBound_iff_zerosInStrip
#print axioms LittlewoodResults.zeroFreeAbove_iff_zerosInStrip
