import SpinCancellation
import OAI.NumberTheory.DirichletL.Detector.GramJointMean

/-!
The common-prime cancellation criterion of Xu–Sang, arXiv:2610.17675v2,
§3.4: the local exponent is c + e, where c is the common-factor valuation
and e the frequency valuation. This formalizes that known criterion for the
actual OAI `localExtension`, including its zero extensions and both-zero guard.
It does not claim exact cancellation for a non-invariant smooth amplitude.
-/

noncomputable section
open scoped BigOperators Classical

namespace FTM.CommonBlockSpin

open OAI OAI.SevenEighths OAI.CompletedGauss OAI.ConcretePrimeRowBridge
open CenteredMomentCorrelation CenteredMomentCommonSupport ProbeGramCommon
open ProbePhysical CanonicalQuadraticSieve CanonicalRowCompletion RayFourExpansion

local notation "O" => OAI.ActualEisensteinCubic.O

theorem localCorrelation_spin {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (a : Fˣ) (x y k : F) :
    localCorrelation χ ((a : F) * x) y k = χ a * localCorrelation χ x y k := by
  have h := fullCorrelation_unit_change (fun t : F => y * t)
    (fun t : F => x * t) χ χ 1 a k
  simpa only [Units.val_one, one_mul, mul_one, map_one, character_unit_inverse,
    star_star, star_one, localCorrelation, mul_assoc, mul_left_comm, mul_comm] using h

theorem localExtension_spin (P : Ideal O) [P.IsMaximal]
    (hg : goodLambda ∉ P) (c : ℕ) (a : (O ⧸ P)ˣ)
    (x x' y k : O) (hx : Ideal.Quotient.mk P x' = a * Ideal.Quotient.mk P x) :
    localExtension P hg c x' y k =
      (actualSextic P hg a) ^ c * localExtension P hg c x y k := by
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  have hm : x' ∈ P ↔ x ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hx, mul_eq_zero]
    simp only [Units.ne_zero, false_or, Ideal.Quotient.eq_zero_iff_mem]
  unfold localExtension
  rw [hm]
  split_ifs
  · simp
  · rw [hx, localCorrelation_spin, MulChar.pow_apply_coe]
    ring

/-- Raw powers are intentional: at e = 0 the frequency factor is one even at
zero; replacing it by the principal zero-extended character loses a branch. -/
def commonPrimeWeight (P : Ideal O) [P.IsMaximal] (hg : goodLambda ∉ P)
    (c e : ℕ) (k : O) (x y : O ⧸ P) : ℂ :=
  (actualSextic P hg x) ^ e * star ((actualSextic P hg y) ^ e) *
    localExtension P hg c x.out y.out k

theorem commonPrimeWeight_mk (P : Ideal O) [P.IsMaximal] (hg : goodLambda ∉ P)
    (c e : ℕ) (k x y : O) :
    commonPrimeWeight P hg c e k (Ideal.Quotient.mk P x) (Ideal.Quotient.mk P y) =
      (actualSextic P hg (Ideal.Quotient.mk P x)) ^ e *
      star ((actualSextic P hg (Ideal.Quotient.mk P y)) ^ e) *
      localExtension P hg c x y k := by
  unfold commonPrimeWeight
  congr 1
  apply localExtension_periodic
  · exact Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _)
  · exact Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out _)
  · simp

theorem commonPrimeWeight_spin (P : Ideal O) [P.IsMaximal] (hg : goodLambda ∉ P)
    (c e : ℕ) (k : O) (a : (O ⧸ P)ˣ) (x y : O ⧸ P) :
    commonPrimeWeight P hg c e k ((a : O ⧸ P) * x) y =
      (actualSextic P hg a) ^ (c + e) * commonPrimeWeight P hg c e k x y := by
  unfold commonPrimeWeight
  rw [map_mul, mul_pow, localExtension_spin P hg c a x.out
    (((a : O ⧸ P) * x).out) y.out k (by simp), pow_add]
  ring

theorem commonPrimeWeight_mean_zero (P : Ideal O) [P.IsMaximal]
    (hg : goodLambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (c e : ℕ) (hce : ¬ 6 ∣ c + e) (k : O) (d y : O ⧸ P)
    [Fintype (O ⧸ P)] :
    (∑ x : O ⧸ P, commonPrimeWeight P hg c e k (d * x) y) = 0 := by
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp
    (actualSextic_power_nonprincipal P hg hchar (c + e) hce)
  rw [MulChar.pow_apply_coe] at ha
  let spin : FTM.Spin (O ⧸ P) := {
    forward := a.mulLeft
    backward := a.mulLeft.symm
    backward_forward := a.mulLeft.symm_apply_apply
    forward_backward := a.mulLeft.apply_symm_apply }
  exact FTM.SpinCancellation.sum_eq_zero spin
    (fun x => commonPrimeWeight P hg c e k (d * x) y)
    ((actualSextic P hg a) ^ (c + e)) ha
    (fun x => by
      change commonPrimeWeight P hg c e k (d * (a * x)) y = _
      rw [mul_left_comm d (a : O ⧸ P)]
      exact commonPrimeWeight_spin P hg c e k a (d * x) y)

/-- The other-prime arithmetic coefficient is retained without a norm bound or
any positivity assumption. Coprimality is what permits an independent local spin. -/
theorem common_prime_crt_mean_zero (Q P : Ideal O) [P.IsMaximal]
    (hg : goodLambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (c e : ℕ) (hce : ¬ 6 ∣ c + e) (hcop : IsCoprime Q P)
    [Fintype (O ⧸ Q)] [Fintype (O ⧸ P)] [Fintype (O ⧸ Q * P)]
    (F : (O ⧸ Q) → (O ⧸ Q * P) → ℂ) (d k : O) :
    (∑ x : O ⧸ Q * P, ∑ y : O ⧸ Q * P,
      commonPrimeWeight P hg c e k
        (Ideal.Quotient.mk P d * (Ideal.quotientMulEquivQuotientProd Q P hcop x).2)
        (Ideal.Quotient.mk P d * (Ideal.quotientMulEquivQuotientProd Q P hcop y).2) *
      F (Ideal.quotientMulEquivQuotientProd Q P hcop x).1 y) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y _
  let E := Ideal.quotientMulEquivQuotientProd Q P hcop
  calc
    _ = ∑ p : (O ⧸ Q) × (O ⧸ P),
        commonPrimeWeight P hg c e k (Ideal.Quotient.mk P d * p.2)
          (Ideal.Quotient.mk P d * (E y).2) * F p.1 y := E.toEquiv.sum_comp _
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul, commonPrimeWeight_mean_zero P hg hchar c e hce k,
        zero_mul]
      simp

/-- A literal-element version: every composite-support coefficient and mask may
remain in F, provided its first-variable period is coprime to the spun prime. -/
theorem common_prime_mean_zero (Q P : Ideal O) [P.IsMaximal]
    (hg : goodLambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (c e : ℕ) (hce : ¬ 6 ∣ c + e) (hcop : IsCoprime Q P)
    [Fintype (O ⧸ Q)] [Fintype (O ⧸ P)] [Fintype (O ⧸ Q * P)]
    (F : O → O → ℂ) (hF : ∀ x z y, x - z ∈ Q → F x y = F z y) (d k : O) :
    (∑ x : O ⧸ Q * P, ∑ y : O ⧸ Q * P,
      (actualSextic P hg (Ideal.Quotient.mk P (d * x.out))) ^ e *
      star ((actualSextic P hg (Ideal.Quotient.mk P (d * y.out))) ^ e) *
      localExtension P hg c (d * x.out) (d * y.out) k * F x.out y.out) = 0 := by
  let E := Ideal.quotientMulEquivQuotientProd Q P hcop
  have hE (x : O ⧸ Q * P) : E x =
      (Ideal.Quotient.mk Q x.out, Ideal.Quotient.mk P x.out) := by
    conv_lhs => rw [← Ideal.Quotient.mk_out x]
    rfl
  have hf (x : O ⧸ Q * P) (y : O) : F x.out y = F (E x).1.out y := by
    apply hF
    apply Ideal.Quotient.eq.mp
    rw [Ideal.Quotient.mk_out, hE]
  have hp (x : O ⧸ Q * P) :
      Ideal.Quotient.mk P d * (E x).2 = Ideal.Quotient.mk P (d * x.out) := by
    rw [hE, map_mul]
  have hz := common_prime_crt_mean_zero Q P hg hchar c e hce hcop
    (fun x y => F x.out y.out) d k
  convert hz using 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change _ = commonPrimeWeight P hg c e k
    (Ideal.Quotient.mk P d * (E x).2) (Ideal.Quotient.mk P d * (E y).2) *
    F (E x).1.out y.out
  rw [hp, hp, commonPrimeWeight_mk, hf]

/-- The actual joint coefficient gains the common-prime test `6 ∤ c i + e`.
`Q` retains the fixed modulus, every other common prime, and the remaining
frequency ideal; its coprimality with `P i` is the precise invariance condition.
No arithmetic factors or zero extensions are discarded, even when `d ∈ P i`.
-/
theorem jointExtension_common_prime_mean_zero {ι : Type*} [Fintype ι]
    (S : Finset (Ideal O)) (hS : ∀ P ∈ S, P.IsMaximal) (σ : RayRing)
    (C k : O) (u : Oˣ) (a b : ℕ) (r : O) (hr : Supported (Ideal.span {r}))
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, goodLambda ∉ P i) (c : ι → ℕ) (i : ι)
    (J Q : Ideal O) (e : ℕ) (hfactor : Ideal.span {r} = J * P i ^ e)
    (hQ : Q ≤ jointFixedModulus S hS * (∏ j ∈ Finset.univ.erase i, P j) * J)
    (hcop : IsCoprime Q (P i)) (hchar : ringChar (O ⧸ P i) ≠ 2)
    (hce : ¬ 6 ∣ c i + e)
    [Fintype (O ⧸ Q)] [Fintype (O ⧸ P i)] [Fintype (O ⧸ Q * P i)] (d : O) :
    (∑ x : O ⧸ Q * P i, ∑ y : O ⧸ Q * P i,
      jointExtension S hS σ C k u a b r hr P hg c (d * x.out) (d * y.out)) = 0 := by
  let F : O → O → ℂ := fun x y =>
    jointFixed S hS σ C u a b r hr x y *
      (idealRowHom x J * star (idealRowHom y J)) *
      ∏ j ∈ Finset.univ.erase i, localExtension (P j) (hg j) (c j) x y k
  have hF (x z y : O) (hxz : x - z ∈ Q) : F x y = F z y := by
    have h := hQ hxz
    have hf := jointFixed_periodic S hS σ C u a b r hr x y z y
      (Ideal.mul_le_left (Ideal.mul_le_left h)) (by simp)
    have hr' := idealRowHom_congr_mod J x z (Ideal.mul_le_right h)
    have hp : (∏ j ∈ Finset.univ.erase i, localExtension (P j) (hg j) (c j) x y k) =
        ∏ j ∈ Finset.univ.erase i, localExtension (P j) (hg j) (c j) z y k := by
      apply Finset.prod_congr rfl
      intro j hj
      have hle : (∏ j ∈ Finset.univ.erase i, P j) ≤ P j :=
        Ideal.prod_le_inf.trans (Finset.inf_le hj)
      exact localExtension_periodic (P j) (hg j) (c j) x y z y k k
        (hle (Ideal.mul_le_right (Ideal.mul_le_left h))) (by simp) (by simp)
    simp only [F, hf, hr', hp]
  have hrow (x : O) : idealRowHom x (Ideal.span {r}) =
      idealRowHom x J * (actualSextic (P i) (hg i) (Ideal.Quotient.mk (P i) x)) ^ e := by
    rw [hfactor, map_mul, map_pow, idealRowHom_prime x (P i) (hg i)]
  have hsplit (x y : O) :
      jointExtension S hS σ C k u a b r hr P hg c x y =
      (actualSextic (P i) (hg i) (Ideal.Quotient.mk (P i) x)) ^ e *
      star ((actualSextic (P i) (hg i) (Ideal.Quotient.mk (P i) y)) ^ e) *
      localExtension (P i) (hg i) (c i) x y k * F x y := by
    rw [jointExtension, hrow, hrow, star_mul, globalExtension,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    dsimp only [F]
    ring
  simp_rw [hsplit]
  apply common_prime_mean_zero Q (P i) (hg i) hchar (c i) e hce hcop
    (fun x y => F (d * x) (d * y)) _ d k
  intro x z y hxz
  apply hF
  rw [← mul_sub]
  exact Q.mul_mem_left d hxz

#print axioms localExtension_spin
#print axioms commonPrimeWeight_mean_zero
#print axioms common_prime_crt_mean_zero
#print axioms common_prime_mean_zero
#print axioms jointExtension_common_prime_mean_zero

end FTM.CommonBlockSpin
