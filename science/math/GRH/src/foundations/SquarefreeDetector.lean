import OAI.NumberTheory.DirichletL.Hecke.DetectorWitnessArithmetic

set_option autoImplicit false

namespace FTM.SquarefreeDetector

open OAI OAI.SevenEighths HeckeFamily
open scoped Classical

noncomputable section

local notation "O" => HeckeFamily.O

def cutoffCoefficient (V : ℝ → ℂ) (D : ℝ) (I : Ideal O) : ℂ :=
  if Squarefree I then HeckeDetectorWitnessArithmetic.cutoffCoefficient V D I else 0

theorem cutoffCoefficient_small (V : ℝ → ℂ) (D : ℝ) (hD : 0 < D)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (I : Ideal O) (hI : (Ideal.absNorm I : ℝ) ≤ D) :
    cutoffCoefficient V D I = if I = 1 then 1 else 0 := by
  unfold cutoffCoefficient
  rw [HeckeDetectorWitnessArithmetic.cutoffCoefficient_small V D hD hV I hI]
  by_cases hI1 : I = 1
  · subst I
    simp only [ite_true, ite_eq_left squarefree_one]
  · simp only [ite_eq_right hI1, ite_self]

theorem cutoffCoefficient_tail (V : ℝ → ℂ) (D : ℝ) (hD : 2 ≤ D)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0) (I : Ideal O) :
    cutoffCoefficient V D I * (1 - V (2 * (Ideal.absNorm I : ℝ) / D)) =
      cutoffCoefficient V D I - if I = 1 then 1 else 0 := by
  by_cases hI : Squarefree I
  · simpa [cutoffCoefficient, hI] using
      HeckeDetectorWitnessArithmetic.cutoffCoefficient_tail V D hD hV hVzero I
  · have hI1 : I ≠ 1 := fun h => hI (h ▸ squarefree_one)
    simp only [cutoffCoefficient, ite_eq_right hI, ite_eq_right hI1, zero_mul, sub_zero]

def exponentialTerm (χ : Character) (V : ℝ → ℂ) (D : ℝ) (s : ℂ) (Y : ℝ)
    (I : Ideal O) : ℂ :=
  cutoffCoefficient V D I * IdealEuler.weighted (idealCoeff χ) s I *
    Complex.exp (-((Ideal.absNorm I : ℝ) : ℂ) / (Y : ℂ))

theorem exponentialTerm_eq (χ : Character) (V : ℝ → ℂ) (D : ℝ) (s : ℂ)
    (Y : ℝ) (I : Ideal O) :
    exponentialTerm χ V D s Y I =
      if Squarefree I then HeckeDetectorWitnessArithmetic.exponentialTerm χ V D s Y I
      else 0 := by
  by_cases hI : Squarefree I <;>
    simp [exponentialTerm, cutoffCoefficient, HeckeDetectorWitnessArithmetic.exponentialTerm, hI]

theorem exponentialTerm_summable (χ : Character) (V : ℝ → ℂ) (D : ℝ) (s : ℂ)
    (Y : ℝ) (hsum : Summable (HeckeDetectorWitnessArithmetic.exponentialTerm χ V D s Y)) :
    Summable (exponentialTerm χ V D s Y) := by
  apply (hsum.indicator {I : Ideal O | Squarefree I}).congr
  intro I
  by_cases hI : Squarefree I
  · simp only [Set.indicator_of_mem (show I ∈ {J : Ideal O | Squarefree J} from hI),
      exponentialTerm_eq, ite_eq_left hI]
  · simp only [Set.indicator_of_notMem (show I ∉ {J : Ideal O | Squarefree J} from hI),
      exponentialTerm_eq, ite_eq_right hI]

theorem exponentialTerm_tail (χ : Character) (V : ℝ → ℂ) (D : ℝ) (hD : 2 ≤ D)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0) (s : ℂ) (Y : ℝ) (I : Ideal O) :
    exponentialTerm χ V D s Y I * (1 - V (2 * (Ideal.absNorm I : ℝ) / D)) =
      exponentialTerm χ V D s Y I - if I = 1 then Complex.exp (-1 / (Y : ℂ)) else 0 := by
  by_cases hI : Squarefree I
  · simpa only [exponentialTerm_eq, ite_eq_left hI] using
      HeckeDetectorWitnessArithmetic.exponentialTerm_tail χ V D hD hV hVzero s Y I
  · have hI1 : I ≠ 1 := fun h => hI (h ▸ squarefree_one)
    simp only [exponentialTerm_eq, ite_eq_right hI, ite_eq_right hI1, zero_mul, sub_zero]

theorem exponential_sum_tail (χ : Character) (V : ℝ → ℂ) (D : ℝ) (hD : 2 ≤ D)
    (hV : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x : ℝ, 2 ≤ x → V x = 0) (s : ℂ) (Y : ℝ)
    (hsum : Summable (exponentialTerm χ V D s Y)) :
    (∑' I : Ideal O, exponentialTerm χ V D s Y I *
      (1 - V (2 * (Ideal.absNorm I : ℝ) / D))) =
      (∑' I : Ideal O, exponentialTerm χ V D s Y I) - Complex.exp (-1 / (Y : ℂ)) := by
  simp_rw [exponentialTerm_tail χ V D hD hV hVzero s Y]
  rw [hsum.tsum_sub ((hasSum_ite_eq (1 : Ideal O)
    (Complex.exp (-1 / (Y : ℂ)))).summable)]
  simp only [tsum_ite_eq]

#print axioms cutoffCoefficient_small
#print axioms cutoffCoefficient_tail
#print axioms exponentialTerm_summable
#print axioms exponentialTerm_tail
#print axioms exponential_sum_tail

end
end FTM.SquarefreeDetector
