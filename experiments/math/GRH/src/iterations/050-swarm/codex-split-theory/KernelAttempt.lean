import OAI.NumberTheory.DirichletL.Moments.FirstEnergy

open scoped BigOperators Classical SchwartzMap

set_option autoImplicit false

namespace DetectorMixedKernel

open OAI OAI.SevenEighths OAI.SevenEighths.HeckeFamily
open CenteredMomentHeckeExpansion CenteredMomentSourceRow CenteredMomentCanonicalFirst
open CenteredMomentFirstEnergy OAI.ConcretePrimeRowBridge

local notation "O" => OAI.ActualEisensteinCubic.O

noncomputable def productColumns (S T : Finset (Ideal O)) : Finset (Ideal O) :=
  (S ×ˢ T).image (fun p => p.1 * p.2)

noncomputable def productCoeff (S T : Finset (Ideal O))
    (f g : Ideal O → ℂ) (I : Ideal O) : ℂ :=
  ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = I), f p.1 * g p.2

theorem product_polynomial (S T : Finset (Ideal O)) (f g : Ideal O → ℂ)
    (χ : Ideal O →*₀ ℂ) :
    (∑ I ∈ productColumns S T, productCoeff S T f g I * χ I) =
      (∑ I ∈ S, f I * χ I) * (∑ J ∈ T, g J * χ J) := by
  classical
  calc
    _ = ∑ I ∈ productColumns S T,
        ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 * p.2 = I),
          (f p.1 * g p.2) * χ (p.1 * p.2) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [productCoeff, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ S ×ˢ T, (f p.1 * g p.2) * χ (p.1 * p.2) := by
      exact Finset.sum_fiberwise_of_maps_to
        (fun p hp => Finset.mem_image_of_mem (fun p : Ideal O × Ideal O => p.1 * p.2) hp) _
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro I hI
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [map_mul]
      ring

theorem mixed_energy_reduced_poisson
    (η : Character) (m A : O) (t : ℝ)
    (hmLam : goodLambda ∣ m) (hm2 : (2 : O) ∣ m)
    (S T : Finset (Ideal O)) (f g : Ideal O → ℂ)
    (W : 𝓢(ℝ, ℂ)) (K : ℝ) (hK : 0 < K) :
    (∑' z : O, ((‖(∑ I ∈ S, f I * rowWeight η m A z t I) *
        (∑ J ∈ T, g J * rowWeight η m A z t J)‖ ^ 2 : ℝ) : ℂ) *
          W (‖OAI.ConcreteTraceCRT.eisEmbedding z‖ ^ 2 / K)) =
      ∑ I : supportedColumns (productColumns S T),
        ∑ J : supportedColumns (productColumns S T),
          ((productCoeff S T f g I * rowWeight η m A 1 t I) *
            star (productCoeff S T f g J * rowWeight η m A 1 t J)) *
          reducedFirstSum I J (Finset.mem_filter.mp I.property).2
            (Finset.mem_filter.mp J.property).2 W K := by
  simp_rw [← product_polynomial S T f g]
  exact finiteHeckeEnergy_reduced_poisson η m A t hmLam hm2
    (productColumns S T) (productCoeff S T f g) W K hK

end DetectorMixedKernel

#print axioms DetectorMixedKernel.product_polynomial
#print axioms DetectorMixedKernel.mixed_energy_reduced_poisson
