/-
104 — the two rank-one lemmas, in Lean.

Setting: `E` is any real inner product space (not necessarily complete, not necessarily
finite-dimensional) and `M : E →ₗ[ℝ] E` is symmetric (`LinearMap.IsSymmetric`). "≥ 0" means
nonnegativity of the quadratic form `h ↦ ⟪M h, h⟫ ± c ⟪a, h⟫²` for every `h`.

`M⁻¹ a` is represented by a vector `hs` with `M hs = a`. In finite dimension such a vector exists
(and is unique) under the hypotheses of each lemma; see `exists_unique_preimage_of_one_neg` and
`exists_unique_preimage_of_posDef`.

"Exactly one negative eigenvalue, 0 not an eigenvalue" is stated as: there is `v₀ ≠ 0` with
`M v₀ = l₀ • v₀`, `l₀ < 0`, and `⟪M w, w⟫ > 0` for every nonzero `w ⊥ v₀`. (Injectivity of `M`
follows: `injective_of_one_neg`.)
-/
import Mathlib

open scoped InnerProductSpace

namespace RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Elementary expansions -/

/-- Expansion of the quadratic form along a line. -/
theorem quad_add_smul {M : E →ₗ[ℝ] E} (hM : M.IsSymmetric) (x y : E) (t : ℝ) :
    ⟪M (x + t • y), x + t • y⟫_ℝ = ⟪M x, x⟫_ℝ + 2 * t * ⟪M x, y⟫_ℝ + t ^ 2 * ⟪M y, y⟫_ℝ := by
  have h1 : ⟪M y, x⟫_ℝ = ⟪M x, y⟫_ℝ := by rw [hM y x, real_inner_comm]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h1]
  ring

/-- Cauchy–Schwarz for the form `⟪M ·, ·⟫` on a line where it is nonnegative. -/
theorem cauchySchwarz {M : E →ₗ[ℝ] E} (hM : M.IsSymmetric) (x y : E)
    (h : ∀ t : ℝ, 0 ≤ ⟪M (x + t • y), x + t • y⟫_ℝ) :
    ⟪M x, y⟫_ℝ ^ 2 ≤ ⟪M x, x⟫_ℝ * ⟪M y, y⟫_ℝ := by
  have hd := discrim_le_zero (a := ⟪M y, y⟫_ℝ) (b := 2 * ⟪M x, y⟫_ℝ) (c := ⟪M x, x⟫_ℝ)
    (fun t => by have := h t; rw [quad_add_smul hM] at this; nlinarith)
  unfold discrim at hd
  nlinarith

/-- The cross term when both vectors are split along an eigenvector `v₀`. -/
theorem cross {M : E →ₗ[ℝ] E} (hM : M.IsSymmetric) {v₀ : E} {l₀ : ℝ} (hev : M v₀ = l₀ • v₀)
    {x y : E} (hx : ⟪x, v₀⟫_ℝ = 0) (hy : ⟪y, v₀⟫_ℝ = 0) (t r : ℝ) :
    ⟪M (x + t • v₀), y + r • v₀⟫_ℝ = ⟪M x, y⟫_ℝ + t * r * l₀ * ⟪v₀, v₀⟫_ℝ := by
  have h1 : ⟪M x, v₀⟫_ℝ = 0 := by rw [hM x v₀, hev, real_inner_smul_right, hx, mul_zero]
  have h2 : ⟪v₀, y⟫_ℝ = 0 := by rw [real_inner_comm, hy]
  simp only [map_add, map_smul, hev, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h1, h2]
  ring

/-- Splitting off the `v₀`-component. -/
theorem split_perp {v₀ : E} (hv₀ : v₀ ≠ 0) (x : E) :
    ⟪x - (⟪x, v₀⟫_ℝ / ⟪v₀, v₀⟫_ℝ) • v₀, v₀⟫_ℝ = 0 := by
  have hN : ⟪v₀, v₀⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hv₀).ne'
  rw [inner_sub_left, real_inner_smul_left]
  field_simp
  ring

/-! ### Lemma 1: adding a positive rank-one term -/

section Lemma1

variable {M : E →ₗ[ℝ] E} {v₀ : E} {l₀ : ℝ}

/-- Under the "one negative eigenvalue" hypotheses, `M` is injective (0 is not an eigenvalue). -/
theorem injective_of_one_neg (hM : M.IsSymmetric) (hv₀ : v₀ ≠ 0) (hev : M v₀ = l₀ • v₀)
    (hl₀ : l₀ < 0) (hpos : ∀ w, ⟪w, v₀⟫_ℝ = 0 → w ≠ 0 → 0 < ⟪M w, w⟫_ℝ) :
    Function.Injective M := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hN : 0 < ⟪v₀, v₀⟫_ℝ := real_inner_self_pos.mpr hv₀
  set β := ⟪x, v₀⟫_ℝ / ⟪v₀, v₀⟫_ℝ
  set w := x - β • v₀
  have hw : ⟪w, v₀⟫_ℝ = 0 := split_perp hv₀ x
  have hxw : x = w + β • v₀ := by simp [w]
  -- ⟪M x, v₀⟫ = l₀ ⟪x, v₀⟫ = 0 forces β = 0
  have h1 : l₀ * ⟪x, v₀⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← hev, ← hM, hx, inner_zero_left]
  have hβ : β = 0 := by
    have : ⟪x, v₀⟫_ℝ = 0 := (mul_eq_zero.mp h1).resolve_left hl₀.ne
    simp [β, this]
  have hxw' : x = w := by rw [hxw, hβ, zero_smul, add_zero]
  by_contra hne
  have := hpos w hw (hxw' ▸ hne)
  rw [← hxw', hx, inner_zero_left] at this
  exact lt_irrefl 0 this

/-- In finite dimension `M⁻¹ a` exists and is unique under the hypotheses of Lemma 1. -/
theorem exists_unique_preimage_of_one_neg [FiniteDimensional ℝ E] (hM : M.IsSymmetric)
    (hv₀ : v₀ ≠ 0) (hev : M v₀ = l₀ • v₀) (hl₀ : l₀ < 0)
    (hpos : ∀ w, ⟪w, v₀⟫_ℝ = 0 → w ≠ 0 → 0 < ⟪M w, w⟫_ℝ) (a : E) : ∃! hs, M hs = a := by
  have hinj := injective_of_one_neg hM hv₀ hev hl₀ hpos
  obtain ⟨hs, rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) a
  exact ⟨hs, rfl, fun y hy => hinj hy⟩

/-- The key step of 104's proof: if `s = ⟪a, M⁻¹ a⟫ < 0` then `M ≥ 0` on `a^⊥`. (The sign of the
eigenvalue `l₀` is not needed here.) -/
theorem nonneg_on_perp (hM : M.IsSymmetric) (hv₀ : v₀ ≠ 0) (hev : M v₀ = l₀ • v₀)
    (hpos : ∀ w, ⟪w, v₀⟫_ℝ = 0 → w ≠ 0 → 0 < ⟪M w, w⟫_ℝ)
    {a hs : E} (has : M hs = a) (hsneg : ⟪a, hs⟫_ℝ < 0) {w : E} (hwa : ⟪a, w⟫_ℝ = 0) :
    0 ≤ ⟪M w, w⟫_ℝ := by
  have hpos' : ∀ w, ⟪w, v₀⟫_ℝ = 0 → 0 ≤ ⟪M w, w⟫_ℝ := by
    intro w hw
    by_cases h0 : w = 0
    · simp [h0]
    · exact (hpos w hw h0).le
  set N := ⟪v₀, v₀⟫_ℝ with hNdef
  have hN : 0 < N := real_inner_self_pos.mpr hv₀
  set β := ⟪w, v₀⟫_ℝ / N
  set γ := ⟪hs, v₀⟫_ℝ / N
  set w' := w - β • v₀
  set h' := hs - γ • v₀
  have hw' : ⟪w', v₀⟫_ℝ = 0 := split_perp hv₀ w
  have hh' : ⟪h', v₀⟫_ℝ = 0 := split_perp hv₀ hs
  have hw_eq : w = w' + β • v₀ := by simp [w']
  have hs_eq : hs = h' + γ • v₀ := by simp [h']
  set P := ⟪M h', h'⟫_ℝ
  set X := ⟪M w', w'⟫_ℝ
  set R := ⟪M h', w'⟫_ℝ
  have hP : 0 ≤ P := hpos' h' hh'
  have hX : 0 ≤ X := hpos' w' hw'
  -- s = P + γ² l₀ N
  have hs_val : ⟪a, hs⟫_ℝ = P + γ * γ * l₀ * N := by
    rw [← has, hs_eq, cross hM hev hh' hh']
  -- 0 = ⟪a, w⟫ = R + γ β l₀ N
  have hR : R + γ * β * l₀ * N = 0 := by
    rw [← hwa, ← has, hs_eq, hw_eq, cross hM hev hh' hw']
  -- ⟪M w, w⟫ = X + β² l₀ N
  have hw_val : ⟪M w, w⟫_ℝ = X + β * β * l₀ * N := by
    rw [hw_eq, cross hM hev hw' hw']
  -- Cauchy–Schwarz on v₀^⊥
  have hCS : R ^ 2 ≤ P * X := by
    apply cauchySchwarz hM h' w'
    intro t
    apply hpos'
    rw [inner_add_left, real_inner_smul_left, hh', hw', mul_zero, add_zero]
  set K := γ ^ 2 * (-l₀) * N
  have hK : 0 < K := by
    have : γ * γ * l₀ * N < -P := by linarith
    have : K = -(γ * γ * l₀ * N) := by simp only [K]; ring
    linarith
  have h1 : P * X ≤ K * X := mul_le_mul_of_nonneg_right (by simp only [K]; nlinarith) hX
  have h2 : R ^ 2 = K * (β ^ 2 * (-l₀) * N) := by
    rw [show R = -(γ * β * l₀ * N) by linarith]; simp only [K]; ring
  have h3 : K * (β ^ 2 * (-l₀) * N) ≤ K * X := h2 ▸ hCS.trans h1
  have h4 : β ^ 2 * (-l₀) * N ≤ X := le_of_mul_le_mul_left h3 hK
  rw [hw_val]
  nlinarith

/-- **Lemma 1, part 2 (104).** One simple negative eigenvalue, 0 not an eigenvalue, `c > 0`,
`hs = M⁻¹ a`: the form `⟪M h, h⟫ + c ⟪a, h⟫²` is `≥ 0` iff `1 + c ⟪a, M⁻¹ a⟫ ≤ 0`. -/
theorem rankOne_add_nonneg_iff (hM : M.IsSymmetric) (hv₀ : v₀ ≠ 0) (hev : M v₀ = l₀ • v₀)
    (hl₀ : l₀ < 0) (hpos : ∀ w, ⟪w, v₀⟫_ℝ = 0 → w ≠ 0 → 0 < ⟪M w, w⟫_ℝ)
    {a hs : E} (has : M hs = a) {c : ℝ} (hc : 0 < c) :
    (∀ h, 0 ≤ ⟪M h, h⟫_ℝ + c * ⟪a, h⟫_ℝ ^ 2) ↔ 1 + c * ⟪a, hs⟫_ℝ ≤ 0 := by
  set s := ⟪a, hs⟫_ℝ with hs_def
  have hMhs : ⟪M hs, hs⟫_ℝ = s := by rw [has]
  have hN : 0 < ⟪v₀, v₀⟫_ℝ := real_inner_self_pos.mpr hv₀
  constructor
  · intro H
    by_contra hcon
    push Not at hcon
    set α := ⟪a, v₀⟫_ℝ
    have hMv₀ : ⟪M v₀, v₀⟫_ℝ = l₀ * ⟪v₀, v₀⟫_ℝ := by rw [hev, real_inner_smul_left]
    have hcr : ⟪M v₀, hs⟫_ℝ = α := by rw [hM, has, real_inner_comm]
    -- value of the form on v₀ + t • hs
    have hval : ∀ t : ℝ, ⟪M (v₀ + t • hs), v₀ + t • hs⟫_ℝ + c * ⟪a, v₀ + t • hs⟫_ℝ ^ 2
        = l₀ * ⟪v₀, v₀⟫_ℝ + 2 * t * α + t ^ 2 * s + c * (α + t * s) ^ 2 := by
      intro t
      rw [quad_add_smul hM, hMv₀, hcr, hMhs, inner_add_right, real_inner_smul_right]
    have hl : l₀ * ⟪v₀, v₀⟫_ℝ < 0 := mul_neg_of_neg_of_pos hl₀ hN
    rcases lt_trichotomy s 0 with hneg | hzero | hposs
    · -- s < 0: the form is negative at hs
      have := H hs
      rw [hMhs] at this
      nlinarith
    · -- s = 0: take t = -c α / 2
      have := H (v₀ + (-c * α / 2) • hs)
      rw [hval, hzero] at this
      nlinarith
    · -- s > 0: take t = -α / s
      have := H (v₀ + (-α / s) • hs)
      rw [hval] at this
      have ht : α + (-α / s) * s = 0 := by field_simp; ring
      have htα : (-α / s) * α ≤ 0 := by
        rw [show (-α / s) * α = -(α ^ 2 / s) by ring]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg α) hposs.le)
      have : 2 * (-α / s) * α + (-α / s) ^ 2 * s = (-α / s) * α := by
        linear_combination (-α / s) * ht
      have hX : c * (α + (-α / s) * s) ^ 2 = 0 := by rw [ht]; ring
      linarith
  · intro hcs h
    have hsneg : s < 0 := by nlinarith
    have hs0 : s ≠ 0 := hsneg.ne
    set t := ⟪a, h⟫_ℝ / s
    set w := h - t • hs
    have hwa : ⟪a, w⟫_ℝ = 0 := by
      simp only [w, t, inner_sub_right, real_inner_smul_right, ← hs_def]
      field_simp
      ring
    have hh : h = w + t • hs := by simp [w]
    have hw0 := nonneg_on_perp hM hv₀ hev hpos has hsneg hwa
    have hcrs : ⟪M w, hs⟫_ℝ = 0 := by rw [hM, has, real_inner_comm, hwa]
    have hah : ⟪a, h⟫_ℝ = t * s := by simp only [t]; field_simp
    rw [hah, hh, quad_add_smul hM, hcrs, hMhs]
    have : 0 ≤ t ^ 2 * (s * (1 + c * s)) :=
      mul_nonneg (sq_nonneg t) (mul_nonneg_of_nonpos_of_nonpos hsneg.le hcs)
    nlinarith

end Lemma1

/-- **Lemma 1, part 1 (104).** If `⟪M h, h⟫` is negative definite on a subspace of dimension at
least 2, then `⟪M h, h⟫ + c ⟪a, h⟫²` is not `≥ 0` (for any `a` and any `c`). -/
theorem not_rankOne_add_nonneg_of_two_neg (M : E →ₗ[ℝ] E) (V : Submodule ℝ E)
    (hV : 2 ≤ Module.finrank ℝ V) (hneg : ∀ h ∈ V, h ≠ 0 → ⟪M h, h⟫_ℝ < 0) (a : E) (c : ℝ) :
    ¬ ∀ h, 0 ≤ ⟪M h, h⟫_ℝ + c * ⟪a, h⟫_ℝ ^ 2 := by
  intro H
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let f : V →ₗ[ℝ] ℝ := (innerₗ E a).comp V.subtype
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hxa : ⟪a, (x : E)⟫_ℝ = 0 := hx
  have hx0' : (x : E) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have := H x
  rw [hxa] at this
  have := hneg x x.2 hx0'
  nlinarith

/-! ### Lemma 2: subtracting a positive rank-one term -/

section Lemma2

variable {M : E →ₗ[ℝ] E}

/-- If `M - c ⟪a, ·⟫²` is `≥ 0` (with `c ≥ 0`), then `M ≥ 0`. -/
theorem nonneg_of_rankOne_sub_nonneg {a : E} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ h, 0 ≤ ⟪M h, h⟫_ℝ - c * ⟪a, h⟫_ℝ ^ 2) : ∀ h, 0 ≤ ⟪M h, h⟫_ℝ := fun h => by
  have := H h
  nlinarith [mul_nonneg hc (sq_nonneg ⟪a, h⟫_ℝ)]

/-- **Lemma 2 (104).** With `hs = M⁻¹ a` (any `hs` with `M hs = a`) and `c ≥ 0`:
`M - c ⟪a, ·⟫² ≥ 0` iff `M ≥ 0` and `c ⟪a, M⁻¹ a⟫ ≤ 1`. -/
theorem rankOne_sub_nonneg_iff (hM : M.IsSymmetric) {a hs : E} (has : M hs = a) {c : ℝ}
    (hc : 0 ≤ c) :
    (∀ h, 0 ≤ ⟪M h, h⟫_ℝ - c * ⟪a, h⟫_ℝ ^ 2) ↔
      (∀ h, 0 ≤ ⟪M h, h⟫_ℝ) ∧ c * ⟪a, hs⟫_ℝ ≤ 1 := by
  set s := ⟪a, hs⟫_ℝ
  have hMhs : ⟪M hs, hs⟫_ℝ = s := by rw [has]
  constructor
  · intro H
    have hM0 := nonneg_of_rankOne_sub_nonneg hc H
    refine ⟨hM0, ?_⟩
    have h1 := H hs
    have h2 := hM0 hs
    rw [hMhs] at h1 h2
    rcases h2.eq_or_lt with h0 | hspos
    · rw [← h0, mul_zero]; exact zero_le_one
    · have : s * (c * s) ≤ s * 1 := by nlinarith
      exact le_of_mul_le_mul_left this hspos
  · rintro ⟨hM0, hcs⟩ h
    have hCS : ⟪a, h⟫_ℝ ^ 2 ≤ s * ⟪M h, h⟫_ℝ := by
      rw [← hMhs, ← has]
      exact cauchySchwarz hM hs h (fun t => hM0 _)
    have h1 : c * ⟪a, h⟫_ℝ ^ 2 ≤ c * (s * ⟪M h, h⟫_ℝ) := mul_le_mul_of_nonneg_left hCS hc
    have h2 : (c * s) * ⟪M h, h⟫_ℝ ≤ 1 * ⟪M h, h⟫_ℝ := mul_le_mul_of_nonneg_right hcs (hM0 h)
    nlinarith

/-- When `M ≥ 0` has a null vector `k` with `⟪a, k⟫ ≠ 0` (so `a ∉ range M`), the subtracted form
is never `≥ 0` for `c > 0`. This is the singular case that Lemma 2's "when `M > 0`" leaves out. -/
theorem not_rankOne_sub_nonneg_of_null {a k : E} (hk : M k = 0) (hak : ⟪a, k⟫_ℝ ≠ 0) {c : ℝ}
    (hc : 0 < c) : ¬ ∀ h, 0 ≤ ⟪M h, h⟫_ℝ - c * ⟪a, h⟫_ℝ ^ 2 := by
  intro H
  have := H k
  rw [hk, inner_zero_left] at this
  have : 0 < ⟪a, k⟫_ℝ ^ 2 := by positivity
  nlinarith

/-- In finite dimension, a positive definite `M` is invertible, so `M⁻¹ a` exists and is unique. -/
theorem exists_unique_preimage_of_posDef [FiniteDimensional ℝ E]
    (hpd : ∀ h, h ≠ 0 → 0 < ⟪M h, h⟫_ℝ) (a : E) : ∃! hs, M hs = a := by
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have := hpd x hne
    rw [hx, inner_zero_left] at this
    exact lt_irrefl 0 this
  obtain ⟨hs, rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) a
  exact ⟨hs, rfl, fun y hy => hinj hy⟩

/-- **Lemma 2, positive definite form (finite dimension).** For `M > 0` and `c ≥ 0`:
`M - c ⟪a, ·⟫² ≥ 0` iff `c ⟪a, M⁻¹ a⟫ ≤ 1`. -/
theorem rankOne_sub_nonneg_iff_of_posDef [FiniteDimensional ℝ E] (hM : M.IsSymmetric)
    (hpd : ∀ h, h ≠ 0 → 0 < ⟪M h, h⟫_ℝ) {a hs : E} (has : M hs = a) {c : ℝ} (hc : 0 ≤ c) :
    (∀ h, 0 ≤ ⟪M h, h⟫_ℝ - c * ⟪a, h⟫_ℝ ^ 2) ↔ c * ⟪a, hs⟫_ℝ ≤ 1 := by
  rw [rankOne_sub_nonneg_iff hM has hc]
  refine ⟨fun h => h.2, fun h => ⟨fun x => ?_, h⟩⟩
  by_cases hx : x = 0
  · simp [hx]
  · exact (hpd x hx).le

end Lemma2

end RankOne

#print axioms RankOne.rankOne_add_nonneg_iff
#print axioms RankOne.nonneg_on_perp
#print axioms RankOne.not_rankOne_add_nonneg_of_two_neg
#print axioms RankOne.injective_of_one_neg
#print axioms RankOne.exists_unique_preimage_of_one_neg
#print axioms RankOne.rankOne_sub_nonneg_iff
#print axioms RankOne.rankOne_sub_nonneg_iff_of_posDef
#print axioms RankOne.not_rankOne_sub_nonneg_of_null
#print axioms RankOne.exists_unique_preimage_of_posDef
