import Results
import RHZeroFreeExtension.CombinedPaperVerification

/-!
# 050 liu-lean: the glyph walk bound at Liu's formalized exponent

DRAFT. This file has not been compiled. It needs Liu's repository
(github.com/liubaiying101/Slightly-improved-zero-free-half-planes-for-the-quasi-Riemann-hypothesis,
commit 7d10420de90efa2f082a06a342fc7accbd57ab37) built against the openai-slice
oleans, plus two extra OAI modules. See README.md in this folder for the build
plan. Do not build it until the user approves fetching and compiling that code.

Liu's public Lean repository proves zero-freeness for `Re s > B_alg`, where
`B_alg = (1507 - 2 √921) / 1653 = 0.8749570697991687…`. Liu's Lean files call this
constant `CombinedPaper.B_new`. The paper's v2 headline value
`0.8749570194200989…` (a root of `1188 ξ³ - 2160 ξ² + 171 ξ + 190`) does not
appear in the public repository, so this file uses `B_alg`.

The imported facts are:
* `CombinedPaper.algebraic_zeta_nonzero
     (s : ℂ) (hs : B_new < s.re) (hpole : s ≠ 1) : riemannZeta s ≠ 0`
* `CombinedPaper.boundary_order : B_new < B_r ∧ B_r < (7 / 8 : ℝ)`
* `CombinedPaper.B_new : ℝ := (1507 - 2 * Real.sqrt 921) / 1653`
-/

namespace LiuWalk

open NoPriors LittlewoodResults

/-- Liu's formalized exponent (`CombinedPaper.B_new` in Liu's Lean code). -/
noncomputable def Balg : ℝ := CombinedPaper.B_new

theorem Balg_eq : Balg = (1507 - 2 * Real.sqrt 921) / 1653 := rfl

theorem sqrt921_gt : (30346 / 1000 : ℝ) < Real.sqrt 921 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

theorem sqrt921_lt : Real.sqrt 921 < 31 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem half_le_Balg : (1 / 2 : ℝ) ≤ Balg := by
  rw [Balg_eq, le_div_iff₀ (by norm_num)]
  linarith [sqrt921_lt]

theorem Balg_lt_one : Balg < 1 := by
  rw [Balg_eq, div_lt_one (by norm_num)]
  linarith [Real.sqrt_nonneg 921]

/-- Strict improvement over the OpenAI exponent `7/8`, from Liu's own lemma. -/
theorem Balg_lt_seven_eighths : Balg < 7 / 8 :=
  CombinedPaper.boundary_order.1.trans CombinedPaper.boundary_order.2

/-- A rational exponent just above `Balg`, still below `7/8`:
`10937/12500 = 0.87496`. -/
theorem Balg_le_rational : Balg ≤ ((10937 : ℕ) : ℝ) / ((12500 : ℕ) : ℝ) := by
  have hc : ((10937 : ℕ) : ℝ) / ((12500 : ℕ) : ℝ) = 10937 / 12500 := by norm_num
  rw [hc, Balg_eq, div_le_iff₀ (by norm_num)]
  linarith [sqrt921_gt]

/-! ## Zero-free half-plane, class walk, direction walk -/

theorem zeroFreeAbove_Balg : ZeroFreeAbove Balg :=
  fun s hs hs1 => CombinedPaper.algebraic_zeta_nonzero s hs hs1

theorem mertens_Balg : ThetaBound Balg M :=
  (zeroFreeAbove_iff_classBound Balg half_le_Balg Balg_lt_one).mp zeroFreeAbove_Balg

theorem liouville_Balg : ThetaBound Balg L :=
  (zeroFreeAbove_iff_walkBound Balg half_le_Balg Balg_lt_one).mp zeroFreeAbove_Balg

theorem zerosInStrip_Balg : ZerosInStrip Balg :=
  (walkBound_iff_zerosInStrip Balg half_le_Balg Balg_lt_one).mp liouville_Balg

/-! ## Glyph power form at the rational exponent 10937/12500 -/

theorem thetaBound_mono {θ θ' : ℝ} {f : ℕ → ℤ} (hθ : θ ≤ θ') (h : ThetaBound θ f) :
    ThetaBound θ' f := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨max C 0, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 ≤ (N : ℝ) ^ (θ + ε) := Real.rpow_nonneg (by positivity) _
  calc |(f N : ℝ)| ≤ C * (N : ℝ) ^ (θ + ε) := hC N hN
    _ ≤ max C 0 * (N : ℝ) ^ (θ + ε) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    _ ≤ max C 0 * (N : ℝ) ^ (θ' + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (le_max_right _ _)

theorem liouville_rational : LittlewoodGlyph.RationalEpsilonBound 10937 12500 L :=
  thetaBound_mono Balg_le_rational liouville_Balg

/-- The glyph walk bound at Liu's exponent, rounded up to `10937/12500`:
`leftover(N)^(12500 k) ≤ D · N^(10937 k + 1)` for every `k ≥ 1`.
Compare `LittlewoodResults.glyph_seven_eighths` (`8k`, `7k + 1`). -/
theorem glyph_Balg :
    ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ,
      leftover N ^ (12500 * k) ≤ D * N ^ (10937 * k + 1) :=
  (LittlewoodGlyph.rational_epsilon_iff_power 10937 12500 (by norm_num) L L_zero).mp
    liouville_rational

end LiuWalk

#print axioms CombinedPaper.algebraic_zeta_nonzero
#print axioms LiuWalk.zeroFreeAbove_Balg
#print axioms LiuWalk.mertens_Balg
#print axioms LiuWalk.liouville_Balg
#print axioms LiuWalk.zerosInStrip_Balg
#print axioms LiuWalk.glyph_Balg
