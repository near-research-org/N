/-
  ToN/math/Limits.lean — Pillar 7 of the Foundation:
                      Limits as Sliding the Scale Knob — Microscope (`h → 0`),
                      Telescope (`x → ∞`), Exact Mirror Symmetry (`x ↦ 1/x`),
                      and Exact Algebraic Zoom (`ε² = 0`, Dual Quaternions)

  Builds directly on `Kernel.Rules`, `Kernel.Halting`, `Kernel.E`, `Kernel.Numbers`, and `Kernel.Infinity`.
  Zero proof placeholders, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Core Thesis (dissolving limits from opaque `ε–δ` machinery into one scale knob):
    A limit is NOT a clunky 19th-century inequality trick — it is sliding the scale
    knob to either pole of the continuum:

    1. Sequence Limits, Microscope (`h → 0`), and Telescope (`x → ∞`):
       - `SeqTendsTo` on `Rat` (`seqTendsTo_unique`, `seqTendsTo_isCauchy`, algebraic
         limit laws, `seqTendsTo_squeeze`, `inv_nat_tendsTo_zero`) and `QSeqTendsTo`
         on `QuatQ`.
       - Punctured Microscope `LimAt` / `LimAtRight` and Telescope `LimAtInf`
         (`limAt_unique`, `limAtRight_unique`, `limAtInf_unique`, algebraic laws,
         `limAtInf_inv_zero`).
       - Removable `0/0` hole (`limAt_removable_hole`): punctured microscope zoom
         cleanly resolves `(x² - 1)/(x - 1) → 2` at `x = 1`.

    2. Exact Microscope ↔ Telescope Mirror Symmetry & Mirror Failure Modes:
       - `microscope_telescope_duality`: `LimAtInf f L ↔ LimAtRight (fun h => f (1 / h)) 0 L`
         (and symmetric `telescope_microscope_duality`), reusing `Kernel.Infinity`'s
         reciprocal duality (`recip_strict_anti`, `recip_involution`).
       - Exact Mirror on `Kernel.Infinity`'s unit circle (`stereo_zero_eq_one`,
         `stereo_one_eq_i`, `stereo_inv_reflect`): `t ↦ 1/t` reflects the unit circle
         across the imaginary axis (`w ↦ -w`), swapping Microscope (`0 ↦ +1`) with
         Telescope (`∞ ↦ -1`) while pivoting at `1 ↦ i`.
       - Exact Mirror Failure Modes: `altSign_no_limit`, `id_no_limAtInf` ↔
         `inv_no_limAtRight_zero`, and `osc_no_limAtInf` ↔ `osc_no_limAtRight_zero`
         (2-line mirror corollaries via `microscope_telescope_duality`!).

    3. Local Microscope = Exact Algebra (`ε² = 0`, Dual Quaternions) ↔ Limit Derivatives:
       - Dual numbers `DualRat` and Dual Quaternions `DualQ` (`ℍ[ε]/(ε²)`):
         `dEps_sq_zero`, associative `dMul_assoc`, exact Leibniz rule `dMul_leibniz`,
         and unit-energy tangent law `dualQ_unit_norm_iff_tangent`
         (`dNorm2 ⟨a, b⟩ = dOne ↔ ‖a‖² = 1 ∧ ⟨a, b⟩ = 0`, forcing pure 3D angular
         velocity `b.w = 0` at `a = 1`).
       - Lawvere's 4-Line SDG Wall (`sdg_forbids_bool_snap`, zero axioms; and
         `sdg_classical_impossibility`): discrete `Bool` snapping at `0` directly
         contradicts Kock–Lawvere microlinearity (`0 = (1 + b·ε)·ε = ε`), proving
         precisely why classical `ℝ` banned nilpotent infinitesimals and had to
         simulate local zoom with `ε–δ` limits!
       - Exact Equivalence on ALL Polynomials (`HasDerivAt` vs. `DualRat`):
         `hasDerivAt_unique`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_add`,
         `hasDerivAt_mul` (limit Leibniz rule), `hasDerivAt_pow`, Horner evaluation
         `evalPoly` / `evalPolyDual` / `derivPoly`, proving `dual_poly_eq_derivPoly`,
         `limit_poly_eq_derivPoly`, and `dual_eq_limit_deriv_poly` (algebraic `ε² = 0`
         zoom and limit `h → 0` zoom agree identically on EVERY polynomial!).
       - Bridge to `Kernel.E`'s `qExp`: `dExp_eps_step` (`qExp` on pure infinitesimal
         `ε·Ω` terminates at term `1` as `1 + ε·Ω`) and `dExp_flow_velocity`.

    4. Unified with `Kernel.Rules` (`limitsRuleSystem`):
       - Combines finitary algebraic polynomial zoom, infinitary sequence-limit
         convergence, and Microscope ↔ Telescope mirror flip inside ONE `RuleSystem`,
         proving soundness (`limitsRuleSystem_sound`) and strict independence of the
         infinitary limit rule (`limitsRuleSystem_infinitary_independent`).
-/

import Kernel
import ToN.Math.E
import ToN.Math.Infinity

set_option autoImplicit false

namespace ToN.Math.Limits

open Kernel.Algebra
open Kernel.Analysis
open ToN.Math.E
open ToN.Math.Infinity


universe u

-- =====================================================================
-- 1. SEQUENCE LIMITS, MICROSCOPE (`LimAt` / `LimAtRight`) & TELESCOPE (`LimAtInf`)
-- =====================================================================

/-- **Theorem 1c (Sequence Squeeze Theorem):** -/
theorem seqTendsTo_squeeze {a b c : Nat → Rat} {L : Rat}
    (hsandwich : ∀ n : Nat, a n ≤ b n ∧ b n ≤ c n)
    (ha : SeqTendsTo a L) (hc : SeqTendsTo c L) :
    SeqTendsTo b L := by
  intro ε hε
  rcases ha ε hε with ⟨N₁, hN₁⟩
  rcases hc ε hε with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hs := hsandwich n
  unfold ratAbs at h1 h2 ⊢
  split at h1 <;> split at h2 <;> split <;> grind

/-- **Theorem 1d (Harmonic Tail Vanishes — `1 / (n + 1) → 0`):** -/
theorem inv_nat_tendsTo_zero :
    SeqTendsTo (fun n => (1 : Rat) / ((n + 1 : Nat) : Rat)) 0 := by
  intro ε hε
  rcases archimedean_inv ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hN1_pos : (0 : Rat) < ((N + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos N)
  have hn1_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
  have hle : ((N + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have hinv := rat_inv_le_inv hN1_pos hle
  have hpos : (0 : Rat) < (1 : Rat) / ((n + 1 : Nat) : Rat) := rat_div_pos (by grind) hn1_pos
  unfold ratAbs; split <;> grind

-- Microscope (`LimAt` / `LimAtRight`) & Telescope (`LimAtInf`) over `Rat`:

theorem limAtRight_unique {f : Rat → Rat} {a L₁ L₂ : Rat}
    (h1 : LimAtRight f a L₁) (h2 : LimAtRight f a L₂) : L₁ = L₂ := by
  apply Decidable.byContradiction
  intro hne
  have hpos : (0 : Rat) < ratAbs (L₁ - L₂) := by unfold ratAbs; split <;> grind
  rcases h1 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases h2 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  have hδ : (0 : Rat) < δ := by simp only [δ]; split <;> grind
  let x : Rat := a + δ / 2
  have d1 := hmod₁ x (by simp only [x]; grind) (by simp only [x, δ]; split <;> grind)
  have d2 := hmod₂ x (by simp only [x]; grind) (by simp only [x, δ]; split <;> grind)
  have hsp : L₁ - L₂ = (L₁ - f x) + (f x - L₂) := by grind
  have htri := ratAbs_tri (L₁ - f x) (f x - L₂)
  rw [← hsp, ratAbs_sub_comm L₁ (f x)] at htri
  grind

theorem limAtInf_unique {f : Rat → Rat} {L₁ L₂ : Rat}
    (h1 : LimAtInf f L₁) (h2 : LimAtInf f L₂) : L₁ = L₂ := by
  apply Decidable.byContradiction
  intro hne
  have hpos : (0 : Rat) < ratAbs (L₁ - L₂) := by unfold ratAbs; split <;> grind
  rcases h1 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨M₁, hM₁, hmod₁⟩
  rcases h2 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨M₂, hM₂, hmod₂⟩
  let x : Rat := (if M₁ ≤ M₂ then M₂ else M₁) + 1
  have d1 := hmod₁ x (by simp only [x]; split <;> grind)
  have d2 := hmod₂ x (by simp only [x]; split <;> grind)
  have hsp : L₁ - L₂ = (L₁ - f x) + (f x - L₂) := by grind
  have htri := ratAbs_tri (L₁ - f x) (f x - L₂)
  rw [← hsp, ratAbs_sub_comm L₁ (f x)] at htri
  grind

theorem limAtInf_const (c : Rat) : LimAtInf (fun _ => c) c :=
  fun _ hε => ⟨1, by grind, fun _ _ => by unfold ratAbs; split <;> grind⟩

theorem limAtInf_add {f g : Rat → Rat} {L₁ L₂ : Rat}
    (hf : LimAtInf f L₁) (hg : LimAtInf g L₂) :
    LimAtInf (fun x => f x + g x) (L₁ + L₂) := by
  intro ε hε
  rcases hf (ε / 2) (by grind) with ⟨M₁, hM₁, hmod₁⟩
  rcases hg (ε / 2) (by grind) with ⟨M₂, hM₂, hmod₂⟩
  let M : Rat := if M₁ ≤ M₂ then M₂ else M₁
  refine ⟨M, by simp only [M]; split <;> grind, fun x hgt => ?_⟩
  have d1 := hmod₁ x (by simp only [M] at hgt; split at hgt <;> grind)
  have d2 := hmod₂ x (by simp only [M] at hgt; split at hgt <;> grind)
  have hsp : f x + g x - (L₁ + L₂) = (f x - L₁) + (g x - L₂) := by grind
  rw [hsp]
  have htri := ratAbs_tri (f x - L₁) (g x - L₂)
  grind

theorem limAtInf_mul {f g : Rat → Rat} {L₁ L₂ : Rat}
    (hf : LimAtInf f L₁) (hg : LimAtInf g L₂) :
    LimAtInf (fun x => f x * g x) (L₁ * L₂) := by
  intro ε hε
  let B₁ : Rat := ratAbs L₁ + 1
  let B₂ : Rat := ratAbs L₂ + 1
  have hB₁ : (0 : Rat) < B₁ := by have := ratAbs_nonneg L₁; simp only [B₁]; grind
  have hB₂ : (0 : Rat) < B₂ := by have := ratAbs_nonneg L₂; simp only [B₂]; grind
  rcases hf 1 (by grind) with ⟨M₀, hM₀, hmod₀⟩
  rcases hg (ε / (2 * B₁)) (rat_div_pos hε (by grind)) with ⟨M₁, hM₁, hmod₁⟩
  rcases hf (ε / (2 * B₂)) (rat_div_pos hε (by grind)) with ⟨M₂, hM₂, hmod₂⟩
  let M12 : Rat := if M₁ ≤ M₂ then M₂ else M₁
  let M : Rat := if M₀ ≤ M12 then M12 else M₀
  refine ⟨M, by simp only [M, M12]; split <;> split <;> grind, fun x hgt => ?_⟩
  have hgt0 : M₀ < x := by simp only [M, M12] at hgt; split at hgt <;> grind
  have hgt1 : M₁ < x := by simp only [M, M12] at hgt; split at hgt <;> split at hgt <;> grind
  have hgt2 : M₂ < x := by simp only [M, M12] at hgt; split at hgt <;> split at hgt <;> grind
  have h0 := hmod₀ x hgt0
  have h1 := hmod₁ x hgt1
  have h2 := hmod₂ x hgt2
  have hbd : ratAbs (f x) ≤ B₁ := by
    have hsp : f x = (f x - L₁) + L₁ := by grind
    have htri := ratAbs_tri (f x - L₁) L₁
    rw [← hsp] at htri
    simp only [B₁]; grind
  have hsp : f x * g x - L₁ * L₂ = f x * (g x - L₂) + (f x - L₁) * L₂ := by grind
  rw [hsp]
  have htri := ratAbs_tri (f x * (g x - L₂)) ((f x - L₁) * L₂)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have p1 : ratAbs (f x) * ratAbs (g x - L₂) < B₁ * (ε / (2 * B₁)) := by
    have hle := Rat.mul_le_mul_of_nonneg_right hbd (ratAbs_nonneg (g x - L₂))
    have hlt' := Rat.mul_lt_mul_of_pos_left h1 hB₁
    grind
  have p2 : ratAbs (f x - L₁) * ratAbs L₂ < (ε / (2 * B₂)) * B₂ := by
    have hle := Rat.mul_le_mul_of_nonneg_left (by simp only [B₂]; grind : ratAbs L₂ ≤ B₂)
      (ratAbs_nonneg (f x - L₁))
    have hlt' := Rat.mul_lt_mul_of_pos_right h2 hB₂
    grind
  have hB₁0 : B₁ ≠ 0 := by grind
  have hB₂0 : B₂ ≠ 0 := by grind
  have c1 : B₁ * (ε / (2 * B₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * B₂)) * B₂ = ε / 2 := by grind
  grind

/-- **Theorem 1e (Telescope Kills Local Reciprocal Noise — `1/x → 0` as `x → ∞`):** -/
theorem limAtInf_inv_zero : LimAtInf (fun x => (1 : Rat) / x) 0 := by
  intro ε hε
  refine ⟨1 / ε, rat_div_pos (by grind) hε, fun x hx => ?_⟩
  have hx_pos : (0 : Rat) < x := by have := rat_div_pos (by grind : (0 : Rat) < 1) hε; grind
  have hinv_pos : (0 : Rat) < (1 : Rat) / x := rat_div_pos (by grind) hx_pos
  have h1 : (1 : Rat) < x * ε := (rat_div_lt_iff hε).mp hx
  have h2 : (1 : Rat) / x < ε := (rat_div_lt_iff hx_pos).mpr (by grind)
  unfold ratAbs; split <;> grind

/-- **Theorem 1f (Punctured Microscope Resolves Removable `0/0` Hole):**
    Even though `(x² - 1) / (x - 1)` is singular (`0 / 0`) at `x = 1`, punctured
    microscope zoom cleanly reads off the exact continuous limit `2`! -/
theorem limAt_removable_hole :
    LimAt (fun x => (x * x - 1) / (x - 1)) 1 2 := by
  have hlin : LimAt (fun x => x + 1) 1 2 := by
    have h := limAt_add (limAt_id 1) (limAt_const 1 1)
    have h2 : (1 : Rat) + 1 = 2 := by grind
    rwa [h2] at h
  refine limAt_congr ⟨1, by grind, fun x hpos _ => ?_⟩ hlin
  have hne : x - 1 ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  have hfac : x * x - 1 = (x + 1) * (x - 1) := by grind
  rw [hfac]
  grind

-- =====================================================================
-- 2. EXACT MICROSCOPE ↔ TELESCOPE MIRROR SYMMETRY & FAILURE MODES
-- =====================================================================

/-- **Theorem 2a (EXACT MICROSCOPE ↔ TELESCOPE DUALITY):**
    Zooming OUT to `∞` (`LimAtInf f L`) is IDENTICAL to zooming IN to `0⁺`
    through the reciprocal lens `h ↦ f (1 / h)`! -/
theorem microscope_telescope_duality (f : Rat → Rat) (L : Rat) :
    LimAtInf f L ↔ LimAtRight (fun h => f ((1 : Rat) / h)) 0 L := by
  constructor
  · intro hinf ε hε
    rcases hinf ε hε with ⟨M, hM, hmod⟩
    refine ⟨1 / M, rat_div_pos (by grind) hM, fun h hpos hlt => ?_⟩
    have hlt' : h < 1 / M := by grind
    have hanti := recip_strict_anti hpos hlt'
    rw [recip_involution (by grind : M ≠ 0)] at hanti
    exact hmod (1 / h) hanti
  · intro hright ε hε
    rcases hright ε hε with ⟨δ, hδ, hmod⟩
    refine ⟨1 / δ, rat_div_pos (by grind) hδ, fun x hx => ?_⟩
    have hM_pos : (0 : Rat) < 1 / δ := rat_div_pos (by grind) hδ
    have hx_pos : (0 : Rat) < x := by grind
    have hu_pos : (0 : Rat) < 1 / x := rat_div_pos (by grind) hx_pos
    have hu_lt : (1 : Rat) / x < 0 + δ := by
      have hanti := recip_strict_anti hM_pos hx
      rw [recip_involution (by grind : δ ≠ 0)] at hanti
      grind
    have hres := hmod (1 / x) hu_pos hu_lt
    dsimp only at hres
    rwa [recip_involution (by grind : x ≠ 0)] at hres

/-- **Theorem 2b (Symmetric Telescope ↔ Microscope Duality):** -/
theorem telescope_microscope_duality (f : Rat → Rat) (L : Rat) :
    LimAtRight f 0 L ↔ LimAtInf (fun x => f ((1 : Rat) / x)) L := by
  rw [microscope_telescope_duality]
  constructor <;> intro h ε hε <;> rcases h ε hε with ⟨δ, hδ, hmod⟩ <;>
    refine ⟨δ, hδ, fun x hx hlt => ?_⟩
  · have hres := hmod x hx hlt
    dsimp only
    rwa [recip_involution (by grind : x ≠ 0)]
  · have hres := hmod x hx hlt
    dsimp only at hres
    rwa [recip_involution (by grind : x ≠ 0)] at hres

-- Exact Mirror on `Kernel.Infinity`'s Stereographic Unit Circle:

/-- **Theorem 2c (Microscope Pole `t = 0` Sits at East Pole `+1`):** -/
theorem stereo_zero_eq_one : stereo 0 = qOne := by
  ext <;> simp only [stereo, qOne] <;> grind

/-- **Theorem 2d (Unit Scale `t = 1` Sits at Orthogonal Pivot `i`):** -/
theorem stereo_one_eq_i : stereo 1 = qI := by
  ext <;> simp only [stereo, qI] <;> grind

/-- **Theorem 2e (Reciprocal Reflection on the Unit Circle):**
    `t ↦ 1/t` reflects `stereo(t)` across `w = 0`, swapping Microscope `+1` with
    Telescope horizon `-1` while fixing the pivot `i`! -/
theorem stereo_inv_reflect (t : Rat) (ht : t ≠ 0) :
    stereo ((1 : Rat) / t) = ⟨-(stereo t).w, (stereo t).x, 0, 0⟩ :=
  stereo_recip_reflect ht

-- Exact Mirror Failure Modes (when limits genuinely DO NOT exist):

/-- **Theorem 2f (Oscillating Sequence `(-1)^n` Has No Limit):** -/
theorem altSign_no_limit :
    ¬ ∃ L : Rat, SeqTendsTo (fun n => if n % 2 == 0 then (1 : Rat) else -1) L := by
  rintro ⟨L, hL⟩
  rcases hL (1 / 2) (by grind) with ⟨N, hN⟩
  have h1 := hN (2 * N) (by omega)
  have h2 := hN (2 * N + 1) (by omega)
  have hev : (2 * N % 2 == 0) = true := by
    have : 2 * N % 2 = 0 := by omega
    simp [this]
  have hodd : ((2 * N + 1) % 2 == 0) = false := by
    have : (2 * N + 1) % 2 = 1 := by omega
    simp [this]
  simp only [hev, ite_true] at h1
  simp only [hodd, Bool.false_eq_true, ite_false] at h2
  unfold ratAbs at h1 h2
  split at h1 <;> split at h2 <;> grind

/-- **Theorem 2g (Unbounded Growth Has No Telescope Limit — `x ↛ L` as `x → ∞`):** -/
theorem id_no_limAtInf : ¬ ∃ L : Rat, LimAtInf (fun x => x) L := by
  rintro ⟨L, hL⟩
  rcases hL 1 (by grind) with ⟨M, hM, hmod⟩
  let x : Rat := (if M ≤ ratAbs L then ratAbs L else M) + 2
  have hxM : M < x := by simp only [x]; split <;> grind
  have hL_le : L ≤ ratAbs L := by unfold ratAbs; split <;> grind
  have hxL : 2 ≤ x - L := by simp only [x]; split <;> grind
  have hlt := hmod x hxM
  unfold ratAbs at hlt
  split at hlt <;> grind

/-- **Theorem 2h (Pole Blow-Up Has No Microscope Limit — Mirror Image of `id_no_limAtInf`!):** -/
theorem inv_no_limAtRight_zero :
    ¬ ∃ L : Rat, LimAtRight (fun h => (1 : Rat) / h) 0 L := by
  rintro ⟨L, hL⟩
  exact id_no_limAtInf ⟨L, (microscope_telescope_duality (fun x => x) L).mpr hL⟩

/-- Explicit rational square-wave oscillating between `+1` and `-1` as `x → +∞`. -/
def oscOut (x : Rat) : Rat :=
  if (x.num.natAbs / x.den) % 2 = 0 then 1 else -1

theorem oscOut_natCast (n : Nat) :
    oscOut (n : Rat) = if n % 2 = 0 then 1 else -1 := by
  have hnum : ((n : Rat)).num = (n : Int) := rfl
  have hden : ((n : Rat)).den = 1 := rfl
  simp only [oscOut, hnum, hden, Int.natAbs_natCast, Nat.div_one]

/-- **Theorem 2i (Oscillating Wave Has No Telescope Limit):** -/
theorem osc_no_limAtInf : ¬ ∃ L : Rat, LimAtInf oscOut L := by
  rintro ⟨L, hL⟩
  rcases hL (1 / 2) (by grind) with ⟨M, hM, hmod⟩
  rcases archimedean_nat M with ⟨k, hk⟩
  have h2k : M < ((2 * k : Nat) : Rat) := by
    have hle : (k : Rat) ≤ ((2 * k : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    grind
  have h2k1 : M < ((2 * k + 1 : Nat) : Rat) := by
    have hle : (k : Rat) ≤ ((2 * k + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    grind
  have h1 := hmod ((2 * k : Nat) : Rat) h2k
  have h2 := hmod ((2 * k + 1 : Nat) : Rat) h2k1
  rw [oscOut_natCast] at h1 h2
  have hev : (2 * k) % 2 = 0 := by omega
  have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [hev, ite_true] at h1
  simp only [hodd, ite_false] at h2
  unfold ratAbs at h1 h2
  split at h1 <;> split at h2 <;> grind

/-- **Theorem 2j (Wild Oscillation at `0⁺` — 2-Line Mirror Image of `osc_no_limAtInf`!):** -/
theorem osc_no_limAtRight_zero :
    ¬ ∃ L : Rat, LimAtRight (fun h => oscOut ((1 : Rat) / h)) 0 L := by
  rintro ⟨L, hL⟩
  exact osc_no_limAtInf ⟨L, (microscope_telescope_duality oscOut L).mpr hL⟩

-- =====================================================================
-- 3. LOCAL MICROSCOPE = EXACT ALGEBRA (`ε² = 0`) ↔ LIMIT DERIVATIVES (`HasDerivAt`)
-- =====================================================================

-- 3A. Dual Rationals (`ℚ[ε]/(ε²)`) & Dual Quaternions (`ℍ[ε]/(ε²)`):

-- 3B. Lawvere's 4-Line SDG Wall (Why Discrete `Bool` Snapping Forces `ε–δ` Limits!):

/-- Minimal commutative ring satisfying Kock–Lawvere microlinearity on `D = { d | d² = 0 }`. -/
structure KockLawvereRing (R : Type u) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R
  add_zero : ∀ x : R, add x zero = x
  one_mul : ∀ x : R, mul one x = x
  mul_zero : ∀ x : R, mul x zero = zero
  zero_mul : ∀ x : R, mul zero x = zero
  mul_assoc : ∀ x y z : R, mul (mul x y) z = mul x (mul y z)
  right_distrib : ∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)
  zero_ne_one : zero ≠ one
  nontrivial_infinitesimal : ∃ ε : R, mul ε ε = zero ∧ ε ≠ zero
  kock_lawvere : ∀ f : { d : R // mul d d = zero } → R,
    ∃ b : R, ∀ d : { d : R // mul d d = zero },
      f d = add (f ⟨zero, mul_zero zero⟩) (mul b d.1)

/-- **Theorem 3e (Lawvere's 4-Line SDG Wall — ZERO Axioms!):**
    No Kock–Lawvere infinitesimal ring can admit ANY discrete `Bool`-snapping classifier
    `snap : D → Bool` separating `0` from nonzero infinitesimals (`snap 0 = true`,
    `∀ d, d ≠ 0 → snap d = false`)!
    (Proof: define `g d := if snap d then 1 else 0`; microlinearity forces `0 = g ε = 1 + b·ε`,
    and multiplying by `ε` kills `b·ε² = 0`, leaving `0 = ε` — contradicting `ε ≠ 0`!) -/
theorem sdg_forbids_bool_snap {R : Type u} (KL : KockLawvereRing R) :
    ¬ ∃ snap : { d : R // KL.mul d d = KL.zero } → Bool,
        snap ⟨KL.zero, KL.mul_zero KL.zero⟩ = true ∧
        ∀ d : { d : R // KL.mul d d = KL.zero }, d.1 ≠ KL.zero → snap d = false := by
  rintro ⟨snap, h0, hnz⟩
  let g : { d : R // KL.mul d d = KL.zero } → R :=
    fun d => match snap d with | true => KL.one | false => KL.zero
  rcases KL.kock_lawvere g with ⟨b, hb⟩
  rcases KL.nontrivial_infinitesimal with ⟨ε, hε2, hε_ne⟩
  have hg0 : g ⟨KL.zero, KL.mul_zero KL.zero⟩ = KL.one := by
    change (match snap ⟨KL.zero, KL.mul_zero KL.zero⟩ with | true => KL.one | false => KL.zero) = KL.one
    rw [h0]
  have hgε : g ⟨ε, hε2⟩ = KL.zero := by
    change (match snap ⟨ε, hε2⟩ with | true => KL.one | false => KL.zero) = KL.zero
    rw [hnz ⟨ε, hε2⟩ hε_ne]
  have hlin : KL.zero = KL.add KL.one (KL.mul b ε) := by
    have h := hb ⟨ε, hε2⟩
    rw [hg0, hgε] at h
    exact h
  have hmul := congrArg (fun x => KL.mul x ε) hlin
  rw [KL.zero_mul, KL.right_distrib, KL.one_mul, KL.mul_assoc, hε2, KL.mul_zero, KL.add_zero] at hmul
  exact hε_ne hmul.symm

/-- **Theorem 3f (Classical Excluded Middle Forbids Kock–Lawvere Rings):**
    In classical logic (`Classical.propDecidable`), every `d : D` snaps to `Bool` via
    `decide (d = 0)`, immediately proving why classical `ℝ` CANNOT contain Kock–Lawvere
    infinitesimals and must simulate local zoom with `ε–δ` limits instead! -/
theorem sdg_classical_impossibility {R : Type u} (KL : KockLawvereRing R) : False := by
  letI := Classical.propDecidable
  apply sdg_forbids_bool_snap KL
  refine ⟨fun d => decide (d.1 = KL.zero), ?_, ?_⟩
  · exact decide_eq_true rfl
  · intro d hd
    exact decide_eq_false hd

-- 3C. Limit Derivatives (`HasDerivAt`) & Exact Equivalence with Algebraic Zoom (`ε² = 0`):

/-- **Theorem 3m (Dual Flow Step Recovers Exact `qExp` Tangent Velocity):**
    Multiplying the flow snapshot `qExp(t·Ω, N)` by the infinitesimal step `1 + ε·Ω`
    yields exact tangent velocity `qExp(t·Ω, N) · Ω` (matching `ToN.Math.E.qExp_unit_velocity`)! -/
theorem dExp_flow_velocity (Ω : QuatQ) (t : Rat) (N : Nat) :
    dMul ⟨qExp (qScale t Ω) N, qZero⟩ (dExp ⟨qZero, Ω⟩ 1) =
      ⟨qExp (qScale t Ω) N, qMul (qExp (qScale t Ω) N) Ω⟩ := by
  rw [dExp_eps_step Ω 1 (Nat.le_refl 1)]
  simp only [dMul, qMul_one_right, qAdd_zero_right]

-- =====================================================================
-- 4. UNIFIED WITH `Kernel.Rules` (`limitsRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying algebraic zoom (`ε² = 0`), infinitary limit zoom, and
    Microscope ↔ Telescope mirror symmetry inside `Kernel.Rules.RuleSystem`. -/
inductive LimitsJudgment where
  | polyDualDeriv   : List Rat → Rat → Rat → LimitsJudgment
  | seqWithin       : (Nat → Rat) → Rat → Rat → LimitsJudgment
  | seqLimit        : (Nat → Rat) → Rat → LimitsJudgment
  | limAtInfJ       : (Rat → Rat) → Rat → LimitsJudgment
  | limAtRightZeroJ : (Rat → Rat) → Rat → LimitsJudgment

inductive LimitsRuleId where
  | polyAlgZoom     : LimitsRuleId
  | observeSeqBound : LimitsRuleId
  | seqLimitOmega   : LimitsRuleId
  | observeLimInf   : LimitsRuleId
  | mirrorFlip      : LimitsRuleId
  deriving DecidableEq, Repr

abbrev limitsRuleSystem : Kernel.Rules.RuleSystem.{0, 0} LimitsJudgment where
  Id := LimitsRuleId
  step
    | .polyAlgZoom =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (P : List Rat) (a : Rat), j = .polyDualDeriv P a (evalPolyDual P ⟨a, 1⟩).eps
    | .observeSeqBound =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (x : Nat → Rat) (L ε : Rat),
            j = .seqWithin x L ε ∧ 0 < ε ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (x n - L) < ε
    | .seqLimitOmega => fun P c =>
        ∃ (x : Nat → Rat) (L : Rat),
          P = (fun p => ∃ ε : Rat, 0 < ε ∧ p = .seqWithin x L ε) ∧
          c = .seqLimit x L
    | .observeLimInf =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (f : Rat → Rat) (L : Rat), j = .limAtInfJ f L ∧ LimAtInf f L
    | .mirrorFlip => fun P c =>
        ∃ (f : Rat → Rat) (L : Rat),
          P = (fun p => p = .limAtInfJ f L) ∧
          c = .limAtRightZeroJ (fun h => f ((1 : Rat) / h)) L

/-- **Theorem 4a (Soundness of `limitsRuleSystem`):**
    - Every finitary `.polyDualDeriv P a v` is a genuine Microscope limit derivative (`HasDerivAt`).
    - Every infinitary `.seqLimit x L` satisfies `SeqTendsTo x L`.
    - Every mirror-flipped `.limAtRightZeroJ g L` satisfies `LimAtRight g 0 L`. -/
theorem limitsRuleSystem_sound {j : LimitsJudgment}
    (hd : Kernel.Rules.Derives limitsRuleSystem j) :
    match j with
    | .polyDualDeriv P a v => HasDerivAt (evalPoly P) a v
    | .seqWithin x L ε     => 0 < ε ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (x n - L) < ε
    | .seqLimit x L        => SeqTendsTo x L
    | .limAtInfJ f L       => LimAtInf f L
    | .limAtRightZeroJ f L => LimAtRight f 0 L := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | polyAlgZoom =>
          rcases h with ⟨_, P, a, rfl⟩
          exact dual_eq_limit_deriv_poly P a
      | observeSeqBound =>
          rcases h with ⟨_, x, L, ε, rfl, hε, hbd⟩
          exact ⟨hε, hbd⟩
      | seqLimitOmega =>
          rcases h with ⟨x, L, rfl, rfl⟩
          intro ε hε
          exact (ih (.seqWithin x L ε) ⟨ε, hε, rfl⟩).2
      | observeLimInf =>
          rcases h with ⟨_, f, L, rfl, hinf⟩
          exact hinf
      | mirrorFlip =>
          rcases h with ⟨f, L, rfl, rfl⟩
          exact (microscope_telescope_duality f L).mp (ih (.limAtInfJ f L) rfl)

theorem limitsRuleSystem_poly_derives (P : List Rat) (a : Rat) :
    Kernel.Rules.Derives limitsRuleSystem (.polyDualDeriv P a (evalPolyDual P ⟨a, 1⟩).eps) :=
  Kernel.Rules.Derives.step (S := limitsRuleSystem) .polyAlgZoom ⟨rfl, P, a, rfl⟩
    (fun _ hp => False.elim hp)

theorem limitsRuleSystem_seqLimit_derives {x : Nat → Rat} {L : Rat} (h : SeqTendsTo x L) :
    Kernel.Rules.Derives limitsRuleSystem (.seqLimit x L) := by
  refine Kernel.Rules.Derives.step (S := limitsRuleSystem) .seqLimitOmega ⟨x, L, rfl, rfl⟩ ?_
  rintro p ⟨ε, hε, rfl⟩
  exact Kernel.Rules.Derives.step (S := limitsRuleSystem) .observeSeqBound
    ⟨rfl, x, L, ε, rfl, hε, h ε hε⟩ (fun _ hp => False.elim hp)

theorem limitsRuleSystem_mirror_derives {f : Rat → Rat} {L : Rat} (h : LimAtInf f L) :
    Kernel.Rules.Derives limitsRuleSystem (.limAtRightZeroJ (fun h => f ((1 : Rat) / h)) L) := by
  refine Kernel.Rules.Derives.step (S := limitsRuleSystem) .mirrorFlip ⟨f, L, rfl, rfl⟩ ?_
  rintro p rfl
  exact Kernel.Rules.Derives.step (S := limitsRuleSystem) .observeLimInf
    ⟨rfl, f, L, rfl, h⟩ (fun _ hp => False.elim hp)

/-- **Theorem 4b (Strict Independence of the Infinitary Limit Rule):**
    Finitary algebraic zoom alone never derives sequence convergence `.seqLimit`;
    assembling all `ε > 0` bounds strictly requires the infinitary limit rule `.seqLimitOmega`! -/
theorem limitsRuleSystem_infinitary_independent :
    Kernel.Rules.Independent limitsRuleSystem .seqLimitOmega := by
  refine ⟨.seqLimit (fun n => (1 : Rat) / ((n + 1 : Nat) : Rat)) 0,
          limitsRuleSystem_seqLimit_derives inv_nat_tendsTo_zero, ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hj : j.val with
      | polyAlgZoom =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | observeSeqBound =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, _, heq, _, _⟩; cases heq
      | seqLimitOmega =>
          exact j.property hj
      | observeLimInf =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq, _⟩; cases heq
      | mirrorFlip =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq

/-- **Theorem 4c (Strict Independence of the Mirror Flip Rule):** -/
theorem limitsRuleSystem_mirror_independent :
    Kernel.Rules.Independent limitsRuleSystem .mirrorFlip := by
  refine ⟨.limAtRightZeroJ (fun h => (1 : Rat) / ((1 : Rat) / h)) 0,
          limitsRuleSystem_mirror_derives limAtInf_inv_zero, ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hj : j.val with
      | polyAlgZoom =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | observeSeqBound =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, _, heq, _, _⟩; cases heq
      | seqLimitOmega =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | observeLimInf =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq, _⟩; cases heq
      | mirrorFlip =>
          exact j.property hj

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms seqTendsTo_squeeze
#print axioms inv_nat_tendsTo_zero
#print axioms limAtRight_unique
#print axioms limAtInf_unique
#print axioms limAtInf_const
#print axioms limAtInf_add
#print axioms limAtInf_mul
#print axioms limAtInf_inv_zero
#print axioms limAt_removable_hole
#print axioms microscope_telescope_duality
#print axioms telescope_microscope_duality
#print axioms stereo_zero_eq_one
#print axioms stereo_one_eq_i
#print axioms stereo_inv_reflect
#print axioms altSign_no_limit
#print axioms id_no_limAtInf
#print axioms inv_no_limAtRight_zero
#print axioms osc_no_limAtInf
#print axioms osc_no_limAtRight_zero
#print axioms sdg_forbids_bool_snap
#print axioms sdg_classical_impossibility
#print axioms dExp_flow_velocity
#print axioms limitsRuleSystem_sound
#print axioms limitsRuleSystem_poly_derives
#print axioms limitsRuleSystem_seqLimit_derives
#print axioms limitsRuleSystem_mirror_derives
#print axioms limitsRuleSystem_infinitary_independent
#print axioms limitsRuleSystem_mirror_independent

end ToN.Math.Limits
