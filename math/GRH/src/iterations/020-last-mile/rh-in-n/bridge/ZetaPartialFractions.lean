import PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The partial-fraction expansion of `ζ'/ζ` over zeta's zeroes counted with multiplicity: the
statement of the IEANTN node `ZetaHadamard.v1` (teorth/IEANTN), with its vocabulary copied
verbatim, proved from the Hadamard product of `ξ` in PrimeNumberTheoremAnd. -/

namespace IEANTN

/-- The zero set of `ζ`, as a subset of `ℂ` (IEANTN vocabulary, verbatim). -/
def zetaZeroes : Set ℂ := {s : ℂ | riemannZeta s = 0}

/-- The zeroes of `ζ` in the rectangle `{Re s ∈ I, Im s ∈ J}` (IEANTN vocabulary, verbatim). -/
def zetaZeroesIn (I J : Set ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ I ∧ s.im ∈ J ∧ s ∈ zetaZeroes}

/-- The order of vanishing of `ζ` at `s` (IEANTN vocabulary, verbatim). -/
noncomputable def zetaOrder (s : ℂ) : ℤ := (meromorphicOrderAt riemannZeta s).untopD 0

end IEANTN

namespace ZetaHadamard.v1

open IEANTN

/-- The IEANTN conclusion `ZetaHadamard.v1.logDeriv_partial_fractions`, verbatim. -/
noncomputable def logDeriv_partial_fractions : Prop :=
  ∀ s w : ℂ, s ≠ 1 → w ≠ 1 → riemannZeta s ≠ 0 → riemannZeta w ≠ 0 →
    HasSum (fun ρ : zetaZeroesIn (Set.Ioo (0:ℝ) 1) Set.univ ↦
        (1 / (s - (ρ : ℂ)) - 1 / (w - (ρ : ℂ))) * (zetaOrder (ρ : ℂ) : ℂ))
      (deriv riemannZeta s / riemannZeta s - deriv riemannZeta w / riemannZeta w
        + (Complex.digamma (s / 2 + 1) - Complex.digamma (w / 2 + 1)) / 2
        + 1 / (s - 1) - 1 / (w - 1))

end ZetaHadamard.v1

namespace ZetaPartialFractions

open Complex IEANTN Complex.Hadamard

lemma Gammaℝ_ne_zero_of_zeta {u : ℂ} (hu0 : u ≠ 0) (hζ : riemannZeta u ≠ 0) : Gammaℝ u ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  rcases n with _ | n
  · exact hu0 (by simpa using hn)
  · apply hζ
    rw [hn]
    convert riemannZeta_neg_two_mul_nat_add_one n using 2
    push_cast
    ring

lemma completed_eq {u : ℂ} (hu0 : u ≠ 0) (hΓ : Gammaℝ u ≠ 0) :
    completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
  rw [riemannZeta_def_of_ne_zero hu0]
  field_simp

lemma xi_ne_zero {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) : riemannXi s ≠ 0 := by
  by_cases hs0 : s = 0
  · rw [hs0, riemannXi_zero]
    norm_num
  have hΓ := Gammaℝ_ne_zero_of_zeta hs0 hζ
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, completed_eq hs0 hΓ]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hΓ hζ))
    two_ne_zero

lemma xi_one : riemannXi 1 = 1 / 2 := by
  simpa [riemannXi_zero] using riemannXi_one_sub 0

lemma xi_zero_mem {z : ℂ} (h : riemannXi z = 0) : z ∈ zetaZeroesIn (Set.Ioo 0 1) Set.univ := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [riemannXi_zero] at h
    norm_num at h
  have hz1 : z ≠ 1 := by
    rintro rfl
    rw [xi_one] at h
    norm_num at h
  have hζ : riemannZeta z = 0 := by
    by_contra hζ
    exact xi_ne_zero hz1 hζ h
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _, hζ⟩
  · by_contra hre
    push_neg at hre
    have h1 : 1 ≤ (1 - z).re := by simp; linarith
    have hne1 : (1 - z) ≠ 1 := by
      intro h'
      apply hz0
      linear_combination -h'
    have := xi_ne_zero hne1 (riemannZeta_ne_zero_of_one_le_re h1)
    rw [riemannXi_one_sub] at this
    exact this h
  · by_contra hre
    push_neg at hre
    exact riemannZeta_ne_zero_of_one_le_re hre hζ

/-- Near a point off the pole and off zeta's zeroes, `ξ(u) = (u-1) π^{-u/2} Γ(u/2+1) ζ(u)`. -/
lemma xi_eventually_eq (s : ℂ) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    riemannXi =ᶠ[nhds s] fun u =>
      (u - 1) * ((Real.pi : ℂ) ^ (-u / 2)) * Gamma (u / 2 + 1) * riemannZeta u := by
  have hcont : ContinuousAt riemannZeta s := (differentiableAt_riemannZeta hs1).continuousAt
  have h1 : ∀ᶠ u in nhds s, riemannZeta u ≠ 0 := hcont.eventually_ne hζ
  have h2 : ∀ᶠ u in nhds s, u ≠ 1 := isOpen_ne.mem_nhds hs1
  filter_upwards [h1, h2] with u hu hu1
  by_cases hu0 : u = 0
  · subst hu0
    rw [riemannXi_zero, riemannZeta_zero]
    simp [Complex.Gamma_one]
    norm_num
  · rw [riemannXi_eq_mul_completedRiemannZeta hu0 hu1,
      completed_eq hu0 (Gammaℝ_ne_zero_of_zeta hu0 hu), Gammaℝ_def,
      Complex.Gamma_add_one (u / 2) (div_ne_zero hu0 two_ne_zero)]
    ring

/-- `ξ'/ξ = 1/(s-1) - log π / 2 + ψ(s/2+1)/2 + ζ'/ζ` off the pole and off zeta's zeroes. -/
lemma logDeriv_xi (s : ℂ) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannXi s = 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + digamma (s / 2 + 1) / 2
      + deriv riemannZeta s / riemannZeta s := by
  have hEq := xi_eventually_eq s hs1 hζ
  have hlog : logDeriv riemannXi s = logDeriv (fun u =>
      (u - 1) * ((Real.pi : ℂ) ^ (-u / 2)) * Gamma (u / 2 + 1) * riemannZeta u) s := by
    rw [logDeriv_apply, logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
  rw [hlog]
  have hm : ∀ m : ℕ, s / 2 + 1 ≠ -m := by
    intro m hm
    apply hζ
    have : s = -2 * ((m : ℂ) + 1) := by linear_combination 2 * hm
    rw [this]
    exact riemannZeta_neg_two_mul_nat_add_one m
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdlin : HasDerivAt (fun u : ℂ => -u / 2) (-1 / 2) s := by
    simpa using ((hasDerivAt_id s).neg.div_const 2)
  have hdB : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) s :=
    hdlin.const_cpow (Or.inl hπ)
  have dA : DifferentiableAt ℂ (fun u : ℂ => u - 1) s := by fun_prop
  have dB : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) s := hdB.differentiableAt
  have dC : DifferentiableAt ℂ (fun u : ℂ => Gamma (u / 2 + 1)) s :=
    (differentiableAt_Gamma _ hm).comp s (by fun_prop)
  have dD : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have nA : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have nB : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    tauto
  have nC : Gamma (s / 2 + 1) ≠ 0 := Gamma_ne_zero hm
  have step1 := logDeriv_fun_mul (f := fun u : ℂ =>
      (u - 1) * ((Real.pi : ℂ) ^ (-u / 2)) * Gamma (u / 2 + 1)) (g := riemannZeta) s
    (mul_ne_zero (mul_ne_zero nA nB) nC) hζ ((dA.mul dB).mul dC) dD
  have step2 := logDeriv_fun_mul (f := fun u : ℂ => (u - 1) * ((Real.pi : ℂ) ^ (-u / 2)))
    (g := fun u : ℂ => Gamma (u / 2 + 1)) s (mul_ne_zero nA nB) nC (dA.mul dB) dC
  have step3 := logDeriv_fun_mul (f := fun u : ℂ => u - 1)
    (g := fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) s nA nB dA dB
  have lA : logDeriv (fun u : ℂ => u - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply]
    simp
  have lB : logDeriv (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, hdB.deriv, ← Complex.ofReal_log Real.pi_pos.le]
    field_simp
  have lC : logDeriv (fun u : ℂ => Gamma (u / 2 + 1)) s = digamma (s / 2 + 1) / 2 := by
    have hcomp : (fun u : ℂ => Gamma (u / 2 + 1)) = Gamma ∘ (fun u : ℂ => u / 2 + 1) := rfl
    rw [hcomp, logDeriv_comp (f := Gamma) (g := fun u : ℂ => u / 2 + 1) (x := s)
      (differentiableAt_Gamma _ hm) (by fun_prop), digamma_def]
    have : deriv (fun u : ℂ => u / 2 + 1) s = 1 / 2 := by
      have h := ((hasDerivAt_id s).div_const 2).add_const 1
      simpa using h.deriv
    rw [this]
    ring
  rw [step1, step2, step3, lA, lB, lC, logDeriv_apply]
  ring

lemma meromorphicOn_xi : MeromorphicOn riemannXi Set.univ :=
  fun z _ => (differentiable_riemannXi.analyticAt z).meromorphicAt

lemma xi_order_eq_zeta_order {ρ : ℂ} (hpos : 0 < ρ.re) (hlt : ρ.re < 1) :
    meromorphicOrderAt riemannXi ρ = meromorphicOrderAt riemannZeta ρ := by
  set h : ℂ → ℂ := fun u => u * (u - 1) * Gammaℝ u / 2 with hh
  have hρ0 : ρ ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp at hpos
  have hρ1 : ρ ≠ 1 := by
    intro h1
    rw [h1] at hlt
    simp at hlt
  have hopen : IsOpen {u : ℂ | 0 < u.re ∧ u ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hmem : {u : ℂ | 0 < u.re ∧ u ≠ 1} ∈ nhds ρ := hopen.mem_nhds ⟨hpos, hρ1⟩
  have heq : riemannXi =ᶠ[nhds ρ] h * riemannZeta := by
    filter_upwards [hmem] with u hu
    have hu0 : u ≠ 0 := by
      intro h0
      have := hu.1
      rw [h0] at this
      simp at this
    rw [Pi.mul_apply, hh, riemannXi_eq_mul_completedRiemannZeta hu0 hu.2,
      completed_eq hu0 (Gammaℝ_ne_zero_of_re_pos hu.1)]
    ring
  have hdiffG : DifferentiableOn ℂ h {u : ℂ | 0 < u.re} := by
    intro u hu
    have hm : ∀ m : ℕ, u / 2 ≠ -m := by
      intro m hm
      have := congrArg Complex.re hm
      simp at this
      have : 0 < u.re := hu
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have dG : DifferentiableAt ℂ Gammaℝ u := by
      have e : Gammaℝ = fun v : ℂ => (Real.pi : ℂ) ^ (-v / 2) * Gamma (v / 2) := by
        funext v
        exact Gammaℝ_def v
      rw [e]
      exact (((hasDerivAt_id u).neg.div_const 2).const_cpow (Or.inl hπ)).differentiableAt.mul
        ((differentiableAt_Gamma _ hm).comp u (by fun_prop))
    exact (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul dG).div_const 2)
      |>.differentiableWithinAt
  have hanal : AnalyticAt ℂ h ρ :=
    hdiffG.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
  have hne : h ρ ≠ 0 := by
    rw [hh]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1))
      (Gammaℝ_ne_zero_of_re_pos hpos)) two_ne_zero
  rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_mul_of_ne_zero hanal hne]

lemma divisor_xi_eq (ρ : ℂ) (hpos : 0 < ρ.re) (hlt : ρ.re < 1) :
    ((Int.toNat (MeromorphicOn.divisor riemannXi Set.univ ρ) : ℕ) : ℂ) = (zetaOrder ρ : ℂ) := by
  rw [MeromorphicOn.divisor_apply meromorphicOn_xi (Set.mem_univ ρ),
    xi_order_eq_zeta_order hpos hlt]
  have hnn : 0 ≤ (meromorphicOrderAt riemannZeta ρ).untopD 0 := by
    rw [← xi_order_eq_zeta_order hpos hlt]
    have h0 := (differentiable_riemannXi.analyticAt ρ).meromorphicOrderAt_nonneg
    cases hm : meromorphicOrderAt riemannXi ρ with
    | top => simp
    | coe n =>
      rw [hm] at h0
      simpa using h0
  unfold zetaOrder
  rw [show (meromorphicOrderAt riemannZeta ρ).untop₀ = (meromorphicOrderAt riemannZeta ρ).untopD 0
    from rfl]
  have h := Int.toNat_of_nonneg hnn
  exact_mod_cast h

lemma xi_eq_zero_of_divisor {z : ℂ} (h : Int.toNat (MeromorphicOn.divisor riemannXi Set.univ z) ≠ 0) :
    riemannXi z = 0 := by
  by_contra hz
  apply h
  rw [MeromorphicOn.divisor_apply meromorphicOn_xi (Set.mem_univ z),
    (differentiable_riemannXi.analyticAt z).meromorphicOrderAt_eq,
    (differentiable_riemannXi.analyticAt z).analyticOrderAt_eq_zero.mpr hz]
  rfl

/-- Re-index a sum over the zeroes of `ξ` listed with multiplicity as a sum over zeta's
non-trivial zeroes weighted by `zetaOrder`. -/
lemma reindex {g : ℂ → ℂ} {V : ℂ}
    (h : HasSum (fun p : divisorZeroIndex₀ riemannXi Set.univ => g (divisorZeroIndex₀_val p)) V) :
    HasSum (fun ρ : zetaZeroesIn (Set.Ioo (0:ℝ) 1) Set.univ => g ρ * (zetaOrder ρ : ℂ)) V := by
  have hall : ∀ q : divisorZeroIndex riemannXi Set.univ, q.1 ≠ 0 := by
    rintro ⟨z, k⟩ hz
    simp only at hz
    subst hz
    have h0 : Int.toNat (MeromorphicOn.divisor riemannXi Set.univ 0) = 0 := by
      by_contra hne
      have := xi_eq_zero_of_divisor hne
      rw [riemannXi_zero] at this
      norm_num at this
    exact (h0 ▸ k).elim0
  set e := Equiv.subtypeUnivEquiv hall with he
  have h1 : HasSum (fun q : divisorZeroIndex riemannXi Set.univ => g q.1) V := by
    rw [← e.hasSum_iff]
    exact h
  have h2 : HasSum (fun z : ℂ =>
      ((Int.toNat (MeromorphicOn.divisor riemannXi Set.univ z) : ℕ) : ℂ) * g z) V := by
    change HasSum (fun q : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor riemannXi Set.univ z))) =>
      g q.1) V at h1
    refine h1.sigma fun z => ?_
    convert hasSum_fintype (fun _ : Fin (Int.toNat (MeromorphicOn.divisor riemannXi Set.univ z)) =>
      g z) using 1
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsupp : Function.support (fun z : ℂ =>
      ((Int.toNat (MeromorphicOn.divisor riemannXi Set.univ z) : ℕ) : ℂ) * g z) ⊆
      zetaZeroesIn (Set.Ioo (0:ℝ) 1) Set.univ := by
    intro z hz
    have hn : Int.toNat (MeromorphicOn.divisor riemannXi Set.univ z) ≠ 0 := by
      intro h0
      apply hz
      simp [h0]
    exact xi_zero_mem (xi_eq_zero_of_divisor hn)
  have h3 := (hasSum_subtype_iff_of_support_subset hsupp).mpr h2
  convert h3 using 1
  funext ρ
  obtain ⟨⟨hpos, hlt⟩, -, -⟩ := ρ.2
  simp only [Function.comp_apply]
  rw [divisor_xi_eq ρ hpos hlt]
  ring

theorem logDeriv_partial_fractions_holds : ZetaHadamard.v1.logDeriv_partial_fractions := by
  intro s w hs1 hw1 hζs hζw
  obtain ⟨P, hdeg, hfac⟩ := riemannXi_hadamard_factorization_no_monomial
  have hval : ∀ p : divisorZeroIndex₀ riemannXi Set.univ,
      riemannXi (divisorZeroIndex₀_val p) = 0 := by
    intro p
    apply xi_eq_zero_of_divisor
    have h := divisorZeroIndex₀_val_mem_divisor_support p
    intro h0
    apply h
    have : MeromorphicOn.divisor riemannXi Set.univ (divisorZeroIndex₀_val p) ≤ 0 :=
      Int.toNat_eq_zero.mp h0
    have hnn : 0 ≤ MeromorphicOn.divisor riemannXi Set.univ (divisorZeroIndex₀_val p) := by
      rw [MeromorphicOn.divisor_apply meromorphicOn_xi (Set.mem_univ _)]
      have h0' := (differentiable_riemannXi.analyticAt (divisorZeroIndex₀_val p)).meromorphicOrderAt_nonneg
      cases hm : meromorphicOrderAt riemannXi (divisorZeroIndex₀_val p) with
      | top => simp
      | coe n =>
        rw [hm] at h0'
        simpa using h0'
    omega
  have hzs : ∀ p : divisorZeroIndex₀ riemannXi Set.univ, s ≠ divisorZeroIndex₀_val p := by
    intro p hp
    exact xi_ne_zero hs1 hζs (hp ▸ hval p)
  have hzw : ∀ p : divisorZeroIndex₀ riemannXi Set.univ, w ≠ divisorZeroIndex₀_val p := by
    intro p hp
    exact xi_ne_zero hw1 hζw (hp ▸ hval p)
  have hS := (summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hzs).hasSum
  have hW := (summable_riemannXi_logDerivTerms_divisorZeroIndex₀ hzw).hasSum
  have hLs := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hzs
  have hLw := logDeriv_riemannXi_eq_polynomial_derivative_add_tsum hfac hzw
  have hP : P.derivative.eval s = P.derivative.eval w := by
    have hnd : P.derivative.natDegree = 0 := by
      have h1 : P.natDegree ≤ 1 := Polynomial.natDegree_le_of_degree_le hdeg
      have h2 := Polynomial.natDegree_derivative_le P
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnd]
    simp
  have hdiff : HasSum (fun p : divisorZeroIndex₀ riemannXi Set.univ =>
      1 / (s - divisorZeroIndex₀_val p) - 1 / (w - divisorZeroIndex₀_val p))
      (logDeriv riemannXi s - logDeriv riemannXi w) := by
    convert hS.sub hW using 1
    · funext p
      ring
    · rw [hLs, hLw, hP]
      ring
  have hre := reindex (g := fun ρ => 1 / (s - ρ) - 1 / (w - ρ)) hdiff
  rw [logDeriv_xi s hs1 hζs, logDeriv_xi w hw1 hζw] at hre
  convert hre using 1
  ring

end ZetaPartialFractions

#print axioms ZetaPartialFractions.logDeriv_partial_fractions_holds
