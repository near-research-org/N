import Solution
import Frontier.ZeroBridges
import Frontier.MontgomeryConstant

/-!
Transport the proved zeta23 proportions to the actual completed native eta
construction. Zero locations, multiplicities, and all four counting functions
are proved equal before invoking the upstream unconditional theorems.

Only Solution is imported: the comparator Challenge file with deliberate
`sorry` placeholders is not part of this proof's dependency graph. The real
coefficient is also the value of a fully derived native construction.
-/
namespace Frontier.NativeProportion
open ProofConstruction.AllSyntax RHSerialization Frontier.ZeroBridges
open scoped BigOperators
noncomputable section

def IsNontrivialNull (z : ℂ) : Prop := NativeNull z ∧ 0 < z.re ∧ z.re < 1

def nativeZeroMult (z : ℂ) : ℕ := (analyticOrderAt pairedEta z).toNat

def nativeZerosIn (T₁ T₂ : ℝ) : Set ℂ :=
  {z | IsNontrivialNull z ∧ T₁ < z.im ∧ z.im ≤ T₂}

def nativeNcount (T₁ T₂ : ℝ) : ℕ :=
  ∑ᶠ z ∈ nativeZerosIn T₁ T₂, nativeZeroMult z

def nativeNdist (T₁ T₂ : ℝ) : ℕ := (nativeZerosIn T₁ T₂).ncard

def nativeN0star (T₁ T₂ : ℝ) : ℕ :=
  (nativeZerosIn T₁ T₂ ∩ {z | z.re = 1 / 2}).ncard

def nativeN0simple (T₁ T₂ : ℝ) : ℕ :=
  (nativeZerosIn T₁ T₂ ∩ {z | z.re = 1 / 2} ∩ {z | nativeZeroMult z = 1}).ncard

theorem isNontrivialNull_iff (z : ℂ) : IsNontrivialNull z ↔ IsNontrivialZero z := by
  constructor
  · rintro ⟨hz, hpos, hlt⟩
    exact ⟨(nativeNull_iff_zeta_zero hpos hlt).mp hz, hpos, hlt⟩
  · rintro ⟨hz, hpos, hlt⟩
    exact ⟨(nativeNull_iff_zeta_zero hpos hlt).mpr hz, hpos, hlt⟩

theorem nativeZerosIn_eq (T₁ T₂ : ℝ) : nativeZerosIn T₁ T₂ = zerosIn T₁ T₂ := by
  ext z
  simp only [nativeZerosIn, zerosIn, Set.mem_setOf_eq, isNontrivialNull_iff]

theorem nativeZeroMult_eq {z : ℂ} (hpos : 0 < z.re) (hlt : z.re < 1) :
    nativeZeroMult z = zeroMult z := by
  unfold nativeZeroMult zeroMult
  rw [eta_analyticOrder_eq hpos hlt]

/-- The counting definitions genuinely range over finite windows. -/
theorem nativeZerosIn_finite (T₁ T₂ : ℝ) : (nativeZerosIn T₁ T₂).Finite := by
  rw [nativeZerosIn_eq]
  exact Zeta23.zerosIn_finite T₁ T₂

/-- At an actual native null the multiplicity is positive, excluding the
`toNat ⊤ = 0` fallback from every counted point. -/
theorem nativeZeroMult_positive {z : ℂ} (hz : IsNontrivialNull z) :
    1 ≤ nativeZeroMult z := by
  rw [nativeZeroMult_eq hz.2.1 hz.2.2]
  exact Zeta23.zetaSeam.one_le_mult z ((isNontrivialNull_iff z).mp hz)

theorem nativeNcount_eq (T₁ T₂ : ℝ) : nativeNcount T₁ T₂ = Ncount T₁ T₂ := by
  rw [nativeNcount, Ncount, nativeZerosIn_eq]
  exact finsum_mem_congr rfl (fun z hz => nativeZeroMult_eq hz.1.2.1 hz.1.2.2)

theorem nativeNdist_eq (T₁ T₂ : ℝ) : nativeNdist T₁ T₂ = Ndist T₁ T₂ := by
  rw [nativeNdist, Ndist, nativeZerosIn_eq]

theorem nativeN0star_eq (T₁ T₂ : ℝ) : nativeN0star T₁ T₂ = N0star T₁ T₂ := by
  rw [nativeN0star, N0star, nativeZerosIn_eq]

theorem nativeN0simple_eq (T₁ T₂ : ℝ) : nativeN0simple T₁ T₂ = N0simple T₁ T₂ := by
  unfold nativeN0simple N0simple
  rw [nativeZerosIn_eq]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨hz, hline⟩, hmult⟩
    exact ⟨⟨hz, hline⟩, (nativeZeroMult_eq hz.1.2.1 hz.1.2.2).symm.trans hmult⟩
  · rintro ⟨⟨hz, hline⟩, hmult⟩
    exact ⟨⟨hz, hline⟩, (nativeZeroMult_eq hz.1.2.1 hz.1.2.2).trans hmult⟩

theorem native_two_thirds_on_critical_line_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (2 / 3 - ε) * (nativeNcount 0 T : ℝ) ≤ nativeN0star 0 T := by
  simpa only [nativeNcount_eq, nativeN0star_eq] using
    _root_.two_thirds_on_critical_line_cumulative

theorem native_two_thirds_simple_on_critical_line_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (2 / 3 - ε) * (nativeNcount 0 T : ℝ) ≤ nativeN0simple 0 T := by
  simpa only [nativeNcount_eq, nativeN0simple_eq] using
    _root_.two_thirds_simple_on_critical_line_cumulative

theorem native_five_sixths_distinct_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (5 / 6 - ε) * (nativeNcount 0 T : ℝ) ≤ nativeNdist 0 T := by
  simpa only [nativeNcount_eq, nativeNdist_eq] using
    _root_.five_sixths_distinct_cumulative

theorem native_montgomery_taylor_simple_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (2 - 1 / _root_.cMT - ε) * (nativeNcount 0 T : ℝ) ≤ nativeN0simple 0 T := by
  simpa only [nativeNcount_eq, nativeN0simple_eq] using
    _root_.montgomery_taylor_simple_on_critical_line_mult_cumulative

theorem native_montgomery_taylor_distinct_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (3 / 2 - _root_.cMT⁻¹ / 2 - ε) * (nativeNcount 0 T : ℝ) ≤ nativeNdist 0 T := by
  simpa only [nativeNcount_eq, nativeNdist_eq] using
    _root_.montgomery_taylor_distinct_mult_cumulative

theorem constructed_cMT_eq_upstream : MontgomeryConstant.cMT = _root_.cMT := rfl

/-- The actual native coefficient construction supplies the real coefficient
of the unconditional proportion theorem; its derivation is retained. -/
theorem native_montgomery_taylor_constructed_coefficient (ambient : ℂ) :
    Derives ambient (MontgomeryConstant.coefficientConstruction ambient).term
      ((2 - 1 / _root_.cMT : ℝ) : ℂ) ∧
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((MontgomeryConstant.coefficientConstruction ambient).value.re - ε) *
        (nativeNcount 0 T : ℝ) ≤ nativeN0simple 0 T := by
  constructor
  · exact MontgomeryConstant.coefficient_derives ambient
  · simpa only [MontgomeryConstant.coefficientConstruction_value,
      Complex.ofReal_re, MontgomeryConstant.coefficient, constructed_cMT_eq_upstream] using
      native_montgomery_taylor_simple_cumulative

#print axioms nativeZerosIn_eq
#print axioms nativeZeroMult_eq
#print axioms nativeZerosIn_finite
#print axioms nativeZeroMult_positive
#print axioms nativeNcount_eq
#print axioms nativeN0simple_eq
#print axioms native_two_thirds_simple_on_critical_line_cumulative
#print axioms native_montgomery_taylor_simple_cumulative
#print axioms native_montgomery_taylor_constructed_coefficient

end
end Frontier.NativeProportion
