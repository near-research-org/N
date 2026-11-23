import OAI.NumberTheory.DirichletL.Hecke.DetectorFourierActual
import OAI.NumberTheory.DirichletL.Moments.WholeDivisorShell
import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicCutoff

set_option autoImplicit false

namespace FTM.IdealDivisorSpin

open OAI OAI.SevenEighths
open HeckeFamily
open UniqueFactorizationMonoid
open HeckeDetectorFourier

local notation "O" => OAI.ActualEisensteinCubic.O

theorem live_divisor_sixth_dvd {D A : Ideal O}
    (hμ : (moebius D : ℂ) ≠ 0) (hdiv : D ∣ A ^ 6) : D ∣ A := by
  exact ((CenteredMomentWholeDivisorShell.squarefree_of_moebius_ne_zero D hμ).dvd_pow_iff_dvd
    (by decide : (6 : ℕ) ≠ 0)).mp hdiv

theorem live_divisor_sixth_norm_le {D A : Ideal O} (hA : A ≠ 0)
    (hμ : (moebius D : ℂ) ≠ 0) (hdiv : D ∣ A ^ 6) :
    D.absNorm ≤ A.absNorm := by
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hA))
    (map_dvd Ideal.absNorm (live_divisor_sixth_dvd hμ hdiv))

/-- This is the actual OAI inverse/plain coefficient product, with its character,
zero masks, norm powers, and inverse cutoff retained. The sixth power is the
product of the two column ideals, not a Poisson frequency. -/
theorem inverse_plain_sixth_eq_zero
    (χ : Character) (V W₁ W₂ : ℝ → ℂ) (Dstar R S C : ℝ) (s : ℂ)
    (hR : 0 < R)
    (hW : ∀ I : Ideal O, W₁ ((I.absNorm : ℝ) / R) ≠ 0 → R ≤ I.absNorm)
    (I J A : Ideal O) (hA : A ≠ 0) (hprod : I * J = A ^ 6)
    (hsize : (A.absNorm : ℝ) ^ 6 ≤ C * R * S) (hgap : C * S < R ^ 5) :
    inverseCoefficient χ V W₁ Dstar R s I * plainCoefficient χ W₂ S s J = 0 := by
  by_contra hne
  have hI := (mul_ne_zero_iff.mp hne).1
  have hμ : (moebius I : ℂ) ≠ 0 := by
    intro hz
    simp [inverseCoefficient, hz] at hI
  have hWi : W₁ ((I.absNorm : ℝ) / R) ≠ 0 := by
    intro hz
    simp [inverseCoefficient, hz] at hI
  have hdiv : I ∣ A ^ 6 := ⟨J, hprod.symm⟩
  have hn : (I.absNorm : ℝ) ≤ A.absNorm := by
    exact_mod_cast live_divisor_sixth_norm_le hA hμ hdiv
  have hroot : R ≤ (A.absNorm : ℝ) := (hW I hWi).trans hn
  have hpow : R ^ 6 ≤ (A.absNorm : ℝ) ^ 6 := pow_le_pow_left₀ hR.le hroot 6
  have hlt : C * R * S < R ^ 6 := by
    have h := mul_lt_mul_of_pos_right hgap hR
    nlinarith [show R ^ 5 * R = R ^ 6 by ring]
  exact (not_lt_of_ge (hpow.trans hsize)) hlt

#print axioms live_divisor_sixth_dvd
#print axioms live_divisor_sixth_norm_le
#print axioms inverse_plain_sixth_eq_zero

open HeckeDetectorDyadicProfiles

/-- The actual dyadic window has support in `[1/4,9/4]`; its constants are
retained explicitly, rather than assuming that the inverse ideal has norm at least `R`. -/
theorem positiveAnnular_inverse_plain_sixth_eq_zero
    (χ : Character) (V : ℝ → ℂ) (Dstar R S : ℝ) (s : ℂ)
    (hR : 0 < R) (hS : 0 < S)
    (I J A : Ideal O) (hA : A ≠ 0) (hprod : I * J = A ^ 6)
    (hgap : 20736 * S < R ^ 5) :
    inverseCoefficient χ V positiveAnnular Dstar R s I *
      plainCoefficient χ positiveAnnular S s J = 0 := by
  by_contra hne
  obtain ⟨hI,hJ⟩ := mul_ne_zero_iff.mp hne
  have hμ : (moebius I : ℂ) ≠ 0 := by
    intro hz
    simp [inverseCoefficient, hz] at hI
  have hWi : positiveAnnular ((I.absNorm : ℝ) / R) ≠ 0 := by
    intro hz
    simp [inverseCoefficient, hz] at hI
  have hWj : positiveAnnular ((J.absNorm : ℝ) / S) ≠ 0 := by
    intro hz
    simp [plainCoefficient, hz] at hJ
  have hi := positiveAnnular_support hWi
  have hj := positiveAnnular_support hWj
  have hlo : R / 4 ≤ (I.absNorm : ℝ) := by
    have h := (le_div_iff₀ hR).mp hi.1
    linarith
  have hihi : (I.absNorm : ℝ) ≤ 9 * R / 4 := by
    have h := (div_le_iff₀ hR).mp hi.2
    linarith
  have hjhi : (J.absNorm : ℝ) ≤ 9 * S / 4 := by
    have h := (div_le_iff₀ hS).mp hj.2
    linarith
  have hn : (I.absNorm : ℝ) ≤ A.absNorm := by
    exact_mod_cast live_divisor_sixth_norm_le hA hμ ⟨J, hprod.symm⟩
  have hroot : R ≤ 4 * (A.absNorm : ℝ) := by linarith
  have hpow := pow_le_pow_left₀ hR.le hroot 6
  norm_num [mul_pow] at hpow
  have hnorm : (I.absNorm : ℝ) * J.absNorm = (A.absNorm : ℝ) ^ 6 := by
    have h := congrArg Ideal.absNorm hprod
    simp only [map_mul, map_pow] at h
    exact_mod_cast h
  have hupper := mul_le_mul hihi hjhi (by positivity : (0 : ℝ) ≤ J.absNorm)
    (by positivity : 0 ≤ 9 * R / 4)
  have hlt := mul_lt_mul_of_pos_right hgap hR
  nlinarith [show R ^ 5 * R = R ^ 6 by ring]

#print axioms positiveAnnular_inverse_plain_sixth_eq_zero

end FTM.IdealDivisorSpin
