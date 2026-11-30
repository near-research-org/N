/-
  kernel/Limits.lean — Pillar 7 of the Foundation:
                      Limits as Sliding the Scale Knob — Microscope (`h → 0`),
                      Telescope (`x → ∞`), Exact Mirror Symmetry (`x ↦ 1/x`),
                      and Exact Algebraic Zoom (`ε² = 0`, Dual Quaternions)

  Builds directly on `Kernel.Axioms`, `Kernel.Halting`, `Kernel.E`, `Kernel.Numbers`, and `Kernel.Infinity`.
  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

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

    4. Unified with `Kernel.Axioms` (`limitsRuleSystem`):
       - Combines finitary algebraic polynomial zoom, infinitary sequence-limit
         convergence, and Microscope ↔ Telescope mirror flip inside ONE `RuleSystem`,
         proving soundness (`limitsRuleSystem_sound`) and strict independence of the
         infinitary limit rule (`limitsRuleSystem_infinitary_independent`).
-/

import Kernel.Axioms
import Kernel.Halting
import Kernel.E
import Kernel.Numbers
import Kernel.Infinity

set_option autoImplicit false

namespace Kernel.Limits

open Kernel.Halting
open Kernel.E
open Kernel.Numbers
open Kernel.Infinity

universe u

-- =====================================================================
-- 1. SEQUENCE LIMITS, MICROSCOPE (`LimAt` / `LimAtRight`) & TELESCOPE (`LimAtInf`)
-- =====================================================================

/-- Sequence limit `x n → L` over `Rat`. -/
def SeqTendsTo (x : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (x n - L) < ε

/-- 4D Quaternion sequence limit `q n → L` (all four components converge). -/
def QSeqTendsTo (x : Nat → QuatQ) (L : QuatQ) : Prop :=
  SeqTendsTo (fun n => (x n).w) L.w ∧
  SeqTendsTo (fun n => (x n).x) L.x ∧
  SeqTendsTo (fun n => (x n).y) L.y ∧
  SeqTendsTo (fun n => (x n).z) L.z

/-- Exact bridge to `Kernel.E.CauchyEq`: `SeqTendsTo x L` iff `x` is Cauchy-equivalent to `constSeq L`. -/
theorem seqTendsTo_iff_cauchyEq (x : Nat → Rat) (L : Rat) :
    SeqTendsTo x L ↔ CauchyEq x (constSeq L) := by
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => by have := hN n hn; simp only [constSeq]; grind⟩
  · intro h ε hε
    rcases h (ε / 2) (by grind) with ⟨N, hN⟩
    exact ⟨N, fun n hn => by have := hN n hn; simp only [constSeq] at this; grind⟩

/-- **Theorem 1a (Uniqueness of Sequence Limits):** -/
theorem seqTendsTo_unique {x : Nat → Rat} {L₁ L₂ : Rat}
    (h1 : SeqTendsTo x L₁) (h2 : SeqTendsTo x L₂) : L₁ = L₂ := by
  apply Decidable.byContradiction
  intro hne
  have hpos : (0 : Rat) < ratAbs (L₁ - L₂) := by unfold ratAbs; split <;> grind
  rcases h1 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases h2 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨N₂, hN₂⟩
  let n : Nat := Nat.max N₁ N₂
  have d1 := hN₁ n (Nat.le_max_left _ _)
  have d2 := hN₂ n (Nat.le_max_right _ _)
  have hsp : L₁ - L₂ = (L₁ - x n) + (x n - L₂) := by grind
  have htri := ratAbs_tri (L₁ - x n) (x n - L₂)
  rw [← hsp, ratAbs_sub_comm L₁ (x n)] at htri
  grind

theorem qSeqTendsTo_unique {x : Nat → QuatQ} {L₁ L₂ : QuatQ}
    (h1 : QSeqTendsTo x L₁) (h2 : QSeqTendsTo x L₂) : L₁ = L₂ :=
  QuatQ.ext (seqTendsTo_unique h1.1 h2.1) (seqTendsTo_unique h1.2.1 h2.2.1)
            (seqTendsTo_unique h1.2.2.1 h2.2.2.1) (seqTendsTo_unique h1.2.2.2 h2.2.2.2)

/-- **Theorem 1b (Every Convergent Sequence Is Cauchy):** -/
theorem seqTendsTo_isCauchy {x : Nat → Rat} {L : Rat} (h : SeqTendsTo x L) :
    IsCauchy x := by
  intro ε hε
  rcases h (ε / 2) (by grind) with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  have d1 := hN m hm
  have d2 := hN n hn
  have hsp : x m - x n = (x m - L) + (L - x n) := by grind
  rw [hsp]
  have htri := ratAbs_tri (x m - L) (L - x n)
  rw [ratAbs_sub_comm L (x n)] at htri
  grind

theorem qSeqTendsTo_isQCauchy {x : Nat → QuatQ} {L : QuatQ} (h : QSeqTendsTo x L) :
    QCauchy x :=
  ⟨seqTendsTo_isCauchy h.1, seqTendsTo_isCauchy h.2.1,
   seqTendsTo_isCauchy h.2.2.1, seqTendsTo_isCauchy h.2.2.2⟩

theorem seqTendsTo_const (c : Rat) : SeqTendsTo (fun _ => c) c := by
  intro ε hε
  exact ⟨0, fun _ _ => by unfold ratAbs; split <;> grind⟩

theorem seqTendsTo_add {x y : Nat → Rat} {L₁ L₂ : Rat}
    (hx : SeqTendsTo x L₁) (hy : SeqTendsTo y L₂) :
    SeqTendsTo (fun n => x n + y n) (L₁ + L₂) := by
  intro ε hε
  rcases hx (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases hy (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : x n + y n - (L₁ + L₂) = (x n - L₁) + (y n - L₂) := by grind
  rw [hsp]
  have htri := ratAbs_tri (x n - L₁) (y n - L₂)
  grind

theorem seqTendsTo_neg {x : Nat → Rat} {L : Rat} (hx : SeqTendsTo x L) :
    SeqTendsTo (fun n => -x n) (-L) := by
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hsp : -x n - -L = -(x n - L) := by grind
  rw [hsp, ratAbs_neg]
  exact hN n hn

theorem seqTendsTo_sub {x y : Nat → Rat} {L₁ L₂ : Rat}
    (hx : SeqTendsTo x L₁) (hy : SeqTendsTo y L₂) :
    SeqTendsTo (fun n => x n - y n) (L₁ - L₂) := by
  have h := seqTendsTo_add hx (seqTendsTo_neg hy)
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have heq : x n - y n - (L₁ - L₂) = x n + -y n - (L₁ + -L₂) := by grind
  rwa [heq]

theorem seqTendsTo_mul {x y : Nat → Rat} {L₁ L₂ : Rat}
    (hx : SeqTendsTo x L₁) (hy : SeqTendsTo y L₂) :
    SeqTendsTo (fun n => x n * y n) (L₁ * L₂) := by
  intro ε hε
  let M₁ : Rat := ratAbs L₁ + 1
  let M₂ : Rat := ratAbs L₂ + 1
  have hM₁ : (0 : Rat) < M₁ := by have := ratAbs_nonneg L₁; simp only [M₁]; grind
  have hM₂ : (0 : Rat) < M₂ := by have := ratAbs_nonneg L₂; simp only [M₂]; grind
  rcases hx 1 (by grind) with ⟨N₀, hN₀⟩
  rcases hy (ε / (2 * M₁)) (rat_div_pos hε (by grind)) with ⟨N₁, hN₁⟩
  rcases hx (ε / (2 * M₂)) (rat_div_pos hε (by grind)) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₀ (Nat.max N₁ N₂), fun n hn => ?_⟩
  have h0 := hN₀ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
  have hbd : ratAbs (x n) ≤ M₁ := by
    have hsp : x n = (x n - L₁) + L₁ := by grind
    have htri := ratAbs_tri (x n - L₁) L₁
    rw [← hsp] at htri
    simp only [M₁]; grind
  have hsp : x n * y n - L₁ * L₂ = x n * (y n - L₂) + (x n - L₁) * L₂ := by grind
  rw [hsp]
  have htri := ratAbs_tri (x n * (y n - L₂)) ((x n - L₁) * L₂)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have p1 : ratAbs (x n) * ratAbs (y n - L₂) < M₁ * (ε / (2 * M₁)) := by
    have hle := Rat.mul_le_mul_of_nonneg_right hbd (ratAbs_nonneg (y n - L₂))
    have hlt := Rat.mul_lt_mul_of_pos_left h1 hM₁
    grind
  have p2 : ratAbs (x n - L₁) * ratAbs L₂ < (ε / (2 * M₂)) * M₂ := by
    have hle := Rat.mul_le_mul_of_nonneg_left (by simp only [M₂]; grind : ratAbs L₂ ≤ M₂)
      (ratAbs_nonneg (x n - L₁))
    have hlt := Rat.mul_lt_mul_of_pos_right h2 hM₂
    grind
  have hM₁0 : M₁ ≠ 0 := by grind
  have hM₂0 : M₂ ≠ 0 := by grind
  have c1 : M₁ * (ε / (2 * M₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * M₂)) * M₂ = ε / 2 := by grind
  grind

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

/-- Punctured Microscope limit: `f(x) → L` as `x → a` (`x ≠ a`). -/
def LimAt (f : Rat → Rat) (a L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x : Rat, 0 < ratAbs (x - a) → ratAbs (x - a) < δ → ratAbs (f x - L) < ε

/-- Right-hand Microscope limit: `f(x) → L` as `x → a⁺`. -/
def LimAtRight (f : Rat → Rat) (a L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x : Rat, a < x → x < a + δ → ratAbs (f x - L) < ε

/-- Telescope limit: `f(x) → L` as `x → +∞`. -/
def LimAtInf (f : Rat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ M : Rat, 0 < M ∧
      ∀ x : Rat, M < x → ratAbs (f x - L) < ε

theorem limAt_unique {f : Rat → Rat} {a L₁ L₂ : Rat}
    (h1 : LimAt f a L₁) (h2 : LimAt f a L₂) : L₁ = L₂ := by
  apply Decidable.byContradiction
  intro hne
  have hpos : (0 : Rat) < ratAbs (L₁ - L₂) := by unfold ratAbs; split <;> grind
  rcases h1 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases h2 (ratAbs (L₁ - L₂) / 2) (by grind) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  have hδ : (0 : Rat) < δ := by simp only [δ]; split <;> grind
  let x : Rat := a + δ / 2
  have hxa : ratAbs (x - a) = δ / 2 := by
    simp only [x]; unfold ratAbs; split <;> grind
  have d1 := hmod₁ x (by rw [hxa]; grind) (by rw [hxa]; simp only [δ]; split <;> grind)
  have d2 := hmod₂ x (by rw [hxa]; grind) (by rw [hxa]; simp only [δ]; split <;> grind)
  have hsp : L₁ - L₂ = (L₁ - f x) + (f x - L₂) := by grind
  have htri := ratAbs_tri (L₁ - f x) (f x - L₂)
  rw [← hsp, ratAbs_sub_comm L₁ (f x)] at htri
  grind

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

theorem limAt_const (c a : Rat) : LimAt (fun _ => c) a c :=
  fun _ hε => ⟨1, by grind, fun _ _ _ => by unfold ratAbs; split <;> grind⟩

theorem limAt_id (a : Rat) : LimAt (fun x => x) a a :=
  fun ε hε => ⟨ε, hε, fun _ _ hlt => hlt⟩

theorem limAt_congr {f g : Rat → Rat} {a L : Rat}
    (heq : ∃ η : Rat, 0 < η ∧ ∀ x : Rat, 0 < ratAbs (x - a) → ratAbs (x - a) < η → f x = g x)
    (hf : LimAt f a L) : LimAt g a L := by
  rcases heq with ⟨η, hη, hfg⟩
  intro ε hε
  rcases hf ε hε with ⟨δ₁, hδ₁, hmod⟩
  let δ : Rat := if δ₁ ≤ η then δ₁ else η
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x hpos hlt => ?_⟩
  have hlt1 : ratAbs (x - a) < δ₁ := by simp only [δ] at hlt; split at hlt <;> grind
  have hlt2 : ratAbs (x - a) < η := by simp only [δ] at hlt; split at hlt <;> grind
  rw [← hfg x hpos hlt2]
  exact hmod x hpos hlt1

theorem limAt_add {f g : Rat → Rat} {a L₁ L₂ : Rat}
    (hf : LimAt f a L₁) (hg : LimAt g a L₂) :
    LimAt (fun x => f x + g x) a (L₁ + L₂) := by
  intro ε hε
  rcases hf (ε / 2) (by grind) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases hg (ε / 2) (by grind) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x hpos hlt => ?_⟩
  have d1 := hmod₁ x hpos (by simp only [δ] at hlt; split at hlt <;> grind)
  have d2 := hmod₂ x hpos (by simp only [δ] at hlt; split at hlt <;> grind)
  have hsp : f x + g x - (L₁ + L₂) = (f x - L₁) + (g x - L₂) := by grind
  rw [hsp]
  have htri := ratAbs_tri (f x - L₁) (g x - L₂)
  grind

theorem limAt_mul {f g : Rat → Rat} {a L₁ L₂ : Rat}
    (hf : LimAt f a L₁) (hg : LimAt g a L₂) :
    LimAt (fun x => f x * g x) a (L₁ * L₂) := by
  intro ε hε
  let M₁ : Rat := ratAbs L₁ + 1
  let M₂ : Rat := ratAbs L₂ + 1
  have hM₁ : (0 : Rat) < M₁ := by have := ratAbs_nonneg L₁; simp only [M₁]; grind
  have hM₂ : (0 : Rat) < M₂ := by have := ratAbs_nonneg L₂; simp only [M₂]; grind
  rcases hf 1 (by grind) with ⟨δ₀, hδ₀, hmod₀⟩
  rcases hg (ε / (2 * M₁)) (rat_div_pos hε (by grind)) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases hf (ε / (2 * M₂)) (rat_div_pos hε (by grind)) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ12 : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  let δ : Rat := if δ₀ ≤ δ12 then δ₀ else δ12
  refine ⟨δ, by simp only [δ, δ12]; split <;> split <;> grind, fun x hpos hlt => ?_⟩
  have hlt0 : ratAbs (x - a) < δ₀ := by simp only [δ, δ12] at hlt; split at hlt <;> grind
  have hlt1 : ratAbs (x - a) < δ₁ := by
    simp only [δ, δ12] at hlt; split at hlt <;> split at hlt <;> grind
  have hlt2 : ratAbs (x - a) < δ₂ := by
    simp only [δ, δ12] at hlt; split at hlt <;> split at hlt <;> grind
  have h0 := hmod₀ x hpos hlt0
  have h1 := hmod₁ x hpos hlt1
  have h2 := hmod₂ x hpos hlt2
  have hbd : ratAbs (f x) ≤ M₁ := by
    have hsp : f x = (f x - L₁) + L₁ := by grind
    have htri := ratAbs_tri (f x - L₁) L₁
    rw [← hsp] at htri
    simp only [M₁]; grind
  have hsp : f x * g x - L₁ * L₂ = f x * (g x - L₂) + (f x - L₁) * L₂ := by grind
  rw [hsp]
  have htri := ratAbs_tri (f x * (g x - L₂)) ((f x - L₁) * L₂)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have p1 : ratAbs (f x) * ratAbs (g x - L₂) < M₁ * (ε / (2 * M₁)) := by
    have hle := Rat.mul_le_mul_of_nonneg_right hbd (ratAbs_nonneg (g x - L₂))
    have hlt' := Rat.mul_lt_mul_of_pos_left h1 hM₁
    grind
  have p2 : ratAbs (f x - L₁) * ratAbs L₂ < (ε / (2 * M₂)) * M₂ := by
    have hle := Rat.mul_le_mul_of_nonneg_left (by simp only [M₂]; grind : ratAbs L₂ ≤ M₂)
      (ratAbs_nonneg (f x - L₁))
    have hlt' := Rat.mul_lt_mul_of_pos_right h2 hM₂
    grind
  have hM₁0 : M₁ ≠ 0 := by grind
  have hM₂0 : M₂ ≠ 0 := by grind
  have c1 : M₁ * (ε / (2 * M₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * M₂)) * M₂ = ε / 2 := by grind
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

/-- Dual numbers over `ℚ`: `re + eps · ε` with `ε² = 0` (pure algebraic microscope!). -/
@[ext]
structure DualRat where
  re  : Rat
  eps : Rat

def drZero : DualRat := ⟨0, 0⟩
def drOne  : DualRat := ⟨1, 0⟩
def drEps  : DualRat := ⟨0, 1⟩

def drAdd (a b : DualRat) : DualRat := ⟨a.re + b.re, a.eps + b.eps⟩
def drNeg (a : DualRat) : DualRat := ⟨-a.re, -a.eps⟩
def drSub (a b : DualRat) : DualRat := ⟨a.re - b.re, a.eps - b.eps⟩
def drMul (a b : DualRat) : DualRat := ⟨a.re * b.re, a.re * b.eps + a.eps * b.re⟩

theorem drEps_sq_zero : drMul drEps drEps = drZero := by
  ext <;> simp only [drMul, drEps, drZero] <;> grind

/-- Dual Quaternions `ℍ[ε]/(ε²)`: carries state `real` and tangent velocity `eps`
    simultaneously in one associative algebra! -/
@[ext]
structure DualQ where
  real : QuatQ
  eps  : QuatQ

def dZero : DualQ := ⟨qZero, qZero⟩
def dOne  : DualQ := ⟨qOne, qZero⟩
def dEps  : DualQ := ⟨qZero, qOne⟩

def dAdd (a b : DualQ) : DualQ := ⟨qAdd a.real b.real, qAdd a.eps b.eps⟩
def dNeg (a : DualQ) : DualQ := ⟨qNeg a.real, qNeg a.eps⟩
def dSub (a b : DualQ) : DualQ := ⟨qSub a.real b.real, qSub a.eps b.eps⟩

def dMul (a b : DualQ) : DualQ :=
  ⟨qMul a.real b.real, qAdd (qMul a.real b.eps) (qMul a.eps b.real)⟩

def dScale (s : Rat) (a : DualQ) : DualQ :=
  ⟨qScale s a.real, qScale s a.eps⟩

def dConj (a : DualQ) : DualQ := ⟨qConj a.real, qConj a.eps⟩

def dNorm2 (a : DualQ) : DualQ := dMul a (dConj a)

/-- **Theorem 3a (Dual Infinitesimal Kills Curvature — `ε² = 0`):** -/
theorem dEps_sq_zero : dMul dEps dEps = dZero := by
  simp only [dMul, dEps, dZero, qMul_zero_left, qMul_zero_right, qAdd_zero_left]

/-- **Theorem 3b (Dual Quaternions Are Associative):** -/
theorem dMul_assoc (a b c : DualQ) : dMul (dMul a b) c = dMul a (dMul b c) := by
  ext1
  · exact qMul_assoc a.real b.real c.real
  · simp only [dMul, qMul_add_left, qMul_add_right, qMul_assoc, qAdd_assoc]

/-- **Theorem 3c (Exact Algebraic Leibniz Product Rule):** -/
theorem dMul_leibniz (a b : DualQ) :
    (dMul a b).eps = qAdd (qMul a.real b.eps) (qMul a.eps b.real) := rfl

/-- **Theorem 3d (Unit Dual Norm = Unit Spin + Orthogonal Tangent Velocity!):**
    `dNorm2 ⟨a, b⟩ = dOne` IF AND ONLY IF `a ∈ S³` (`‖a‖² = 1`) AND `b ⊥ a` (`⟨a, b⟩ = 0`)! -/
theorem dualQ_unit_norm_iff_tangent (a b : QuatQ) :
    dNorm2 ⟨a, b⟩ = dOne ↔ qNorm2 a = 1 ∧ qDot a b = 0 := by
  have hre : qMul a (qConj a) = qScale (qNorm2 a) qOne := qMul_qConj_eq_norm2 a
  have hep : qAdd (qMul a (qConj b)) (qMul b (qConj a)) = qScale (2 * qDot a b) qOne := by
    ext <;> simp only [qAdd, qMul, qConj, qScale, qDot, qOne] <;> grind
  constructor
  · intro h
    have h1 : (dNorm2 ⟨a, b⟩).real = qOne := congrArg DualQ.real h
    have h2 : (dNorm2 ⟨a, b⟩).eps = qZero := congrArg DualQ.eps h
    simp only [dNorm2, dMul, dConj] at h1 h2
    rw [hre] at h1
    rw [hep] at h2
    have hw1 := congrArg QuatQ.w h1
    have hw2 := congrArg QuatQ.w h2
    simp only [qScale, qOne, qZero] at hw1 hw2
    exact ⟨by grind, by grind⟩
  · rintro ⟨hn, hd⟩
    ext1
    · change qMul a (qConj a) = qOne
      rw [hre, hn, qScale_one]
    · change qAdd (qMul a (qConj b)) (qMul b (qConj a)) = qZero
      rw [hep]
      have h0 : 2 * qDot a b = 0 := by grind
      rw [h0, qScale_zero]

/-- Specialization at the identity spin `qOne`: unit dual tangent velocity is pure 3D
    imaginary angular velocity (`b.w = 0`). -/
theorem dualQ_unit_at_one_pure_im (b : QuatQ) :
    dNorm2 ⟨qOne, b⟩ = dOne ↔ b.w = 0 := by
  rw [dualQ_unit_norm_iff_tangent]
  have h1 : qNorm2 qOne = 1 := by simp only [qNorm2, qDot, qOne]; grind
  have hdot : qDot qOne b = b.w := by simp only [qDot, qOne]; grind
  rw [h1, hdot]
  exact ⟨fun h => h.2, fun hw => ⟨rfl, hw⟩⟩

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

/-- Microscope derivative at `a`: `(f(a + h) - f(a)) / h → f'` as `h → 0` (`h ≠ 0`). -/
def HasDerivAt (f : Rat → Rat) (a f' : Rat) : Prop :=
  LimAt (fun h => (f (a + h) - f a) / h) 0 f'

theorem hasDerivAt_unique {f : Rat → Rat} {a f₁ f₂ : Rat}
    (h1 : HasDerivAt f a f₁) (h2 : HasDerivAt f a f₂) : f₁ = f₂ :=
  limAt_unique h1 h2

theorem hasDerivAt_const (c a : Rat) : HasDerivAt (fun _ => c) a 0 := by
  refine limAt_congr ⟨1, by grind, fun h _ _ => ?_⟩ (limAt_const 0 0)
  grind

theorem hasDerivAt_id (a : Rat) : HasDerivAt (fun x => x) a 1 := by
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ (limAt_const 1 0)
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  grind

theorem hasDerivAt_add {f g : Rat → Rat} {a f' g' : Rat}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x + g x) a (f' + g') := by
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ (limAt_add hf hg)
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  grind

/-- Differentiability at `a` implies continuity at `a` (`f(a + h) → f(a)` as `h → 0`). -/
theorem limAt_zero_of_hasDerivAt {f : Rat → Rat} {a f' : Rat}
    (hf : HasDerivAt f a f') : LimAt (fun h => f (a + h)) 0 (f a) := by
  have hprod : LimAt (fun h => f a + ((f (a + h) - f a) / h) * h) 0 (f a) := by
    have h := limAt_add (limAt_const (f a) 0) (limAt_mul hf (limAt_id 0))
    have hsimp : f a + f' * 0 = f a := by grind
    rwa [hsimp] at h
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ hprod
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  grind

/-- **Theorem 3g (Limit Leibniz Product Rule):** -/
theorem hasDerivAt_mul {f g : Rat → Rat} {a f' g' : Rat}
    (hf : HasDerivAt f a f') (hg : HasDerivAt g a g') :
    HasDerivAt (fun x => f x * g x) a (f' * g a + f a * g') := by
  have hg_cont : LimAt (fun h => g (a + h)) 0 (g a) := limAt_zero_of_hasDerivAt hg
  have hsum := limAt_add (limAt_mul hf hg_cont) (limAt_mul (limAt_const (f a) 0) hg)
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ hsum
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  have hnum : f (a + h) * g (a + h) - f a * g a =
      (f (a + h) - f a) * g (a + h) + f a * (g (a + h) - g a) := by grind
  rw [hnum]
  grind

/-- **Theorem 3h (Limit Power Rule — `d/dx (x^n) = n · x^(n-1)`):** -/
theorem hasDerivAt_pow (n : Nat) (a : Rat) :
    HasDerivAt (fun x => ratPow x n) a
      (match n with | 0 => 0 | k + 1 => ((k + 1 : Nat) : Rat) * ratPow a k) := by
  induction n with
  | zero =>
      exact hasDerivAt_const 1 a
  | succ k ih =>
      have hmul := hasDerivAt_mul ih (hasDerivAt_id a)
      cases k with
      | zero =>
          have hval : (0 : Rat) * a + ratPow a 0 * 1 = ((1 : Nat) : Rat) * ratPow a 0 := by
            simp only [ratPow]; grind
          rwa [hval] at hmul
      | succ j =>
          have hval : ((j + 1 : Nat) : Rat) * ratPow a j * a + ratPow a (j + 1) * 1 =
              ((j + 1 + 1 : Nat) : Rat) * ratPow a (j + 1) := by
            have hcast : ((j + 1 + 1 : Nat) : Rat) = ((j + 1 : Nat) : Rat) + 1 := by
              rw [Rat.natCast_add]; rfl
            rw [hcast, ratPow_succ]
            grind
          rwa [hval] at hmul

-- Exact equivalence of Algebraic Zoom (`ε² = 0`) and Limit Zoom (`h → 0`) on ALL polynomials:

/-- Evaluate polynomial `[c₀, c₁, ..., c_d]` at `x : Rat` (Horner form). -/
def evalPoly : List Rat → Rat → Rat
  | [],      _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Evaluate the exact same polynomial at dual number `d : DualRat` (`ε² = 0`, zero limits!). -/
def evalPolyDual : List Rat → DualRat → DualRat
  | [],      _ => drZero
  | c :: cs, d => drAdd ⟨c, 0⟩ (drMul d (evalPolyDual cs d))

/-- Formal algebraic derivative of polynomial `[c₀, c₁, c₂, ...]`. -/
def derivPolyAux (k : Nat) : List Rat → List Rat
  | []      => []
  | c :: cs => ((k : Rat) * c) :: derivPolyAux (k + 1) cs

def derivPoly : List Rat → List Rat
  | []      => []
  | _ :: cs => derivPolyAux 1 cs

private theorem evalPoly_derivPolyAux_succ (k : Nat) (cs : List Rat) (a : Rat) :
    evalPoly (derivPolyAux (k + 1) cs) a =
      evalPoly cs a + evalPoly (derivPolyAux k cs) a := by
  induction cs generalizing k with
  | nil => simp only [derivPolyAux, evalPoly]; grind
  | cons c rest ih =>
      simp only [derivPolyAux, evalPoly]
      rw [ih (k + 1)]
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [hcast]
      grind

private theorem evalPoly_derivPolyAux_zero (cs : List Rat) (a : Rat) :
    evalPoly (derivPolyAux 0 cs) a = a * evalPoly (derivPoly cs) a := by
  cases cs with
  | nil => simp only [derivPolyAux, derivPoly, evalPoly]; grind
  | cons c rest =>
      simp only [derivPolyAux, derivPoly, evalPoly]
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [h0]
      grind

/-- Exact Horner recurrence for polynomial differentiation:
    `(c + x · Q(x))' = Q(x) + x · Q'(x)`. -/
theorem evalPoly_derivPoly_cons (c : Rat) (cs : List Rat) (a : Rat) :
    evalPoly (derivPoly (c :: cs)) a = evalPoly cs a + a * evalPoly (derivPoly cs) a := by
  change evalPoly (derivPolyAux 1 cs) a = evalPoly cs a + a * evalPoly (derivPoly cs) a
  rw [evalPoly_derivPolyAux_succ 0 cs a, evalPoly_derivPolyAux_zero cs a]

/-- **Theorem 3i (Pure Algebraic Zoom Computes Exact Polynomial Derivatives — ZERO Limits!):**
    Evaluating ANY polynomial `P` at `a + ε` (`ε² = 0`) yields `⟨P(a), P'(a)⟩` identically! -/
theorem dual_poly_eq_derivPoly (P : List Rat) (a : Rat) :
    evalPolyDual P ⟨a, 1⟩ = ⟨evalPoly P a, evalPoly (derivPoly P) a⟩ := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
      simp only [evalPolyDual, ih, drAdd, drMul, evalPoly]
      rw [evalPoly_derivPoly_cons]
      ext <;> grind

/-- **Theorem 3j (Microscope Limit Zoom Computes the EXACT Same Polynomial Derivative!):** -/
theorem limit_poly_eq_derivPoly (P : List Rat) (a : Rat) :
    HasDerivAt (evalPoly P) a (evalPoly (derivPoly P) a) := by
  induction P with
  | nil =>
      exact hasDerivAt_const 0 a
  | cons c cs ih =>
      have hstep := hasDerivAt_add (hasDerivAt_const c a) (hasDerivAt_mul (hasDerivAt_id a) ih)
      have hval : (0 : Rat) + (1 * evalPoly cs a + a * evalPoly (derivPoly cs) a) =
          evalPoly (derivPoly (c :: cs)) a := by
        rw [evalPoly_derivPoly_cons]; grind
      rw [hval] at hstep
      exact hstep

/-- **Theorem 3k (ALGEBRAIC ZOOM = LIMIT ZOOM ON EVERY POLYNOMIAL):**
    Curvature-killing algebra (`ε² = 0`) and microscope limit-zooming (`h → 0`)
    produce the EXACT same derivative for every polynomial `P` at every point `a`! -/
theorem dual_eq_limit_deriv_poly (P : List Rat) (a : Rat) :
    HasDerivAt (evalPoly P) a (evalPolyDual P ⟨a, 1⟩).eps := by
  rw [dual_poly_eq_derivPoly]
  exact limit_poly_eq_derivPoly P a

-- 3D. Bridge to `Kernel.E`'s `qExp`: Infinite Series Terminates at Term 1 on `ε·Ω`!

/-- Exact integer powers in `DualQ`. -/
def dPow (q : DualQ) : Nat → DualQ
  | 0     => dOne
  | k + 1 => dMul (dPow q k) q

/-- Exact finite sum in `DualQ`. -/
def dSumFirst (f : Nat → DualQ) : Nat → DualQ
  | 0     => dZero
  | n + 1 => dAdd (dSumFirst f n) (f n)

/-- Dual-quaternion exponential partial sum `∑_{k=0}^N q^k / k!`. -/
def dExp (q : DualQ) (N : Nat) : DualQ :=
  dSumFirst (fun k => dScale ((1 : Rat) / (fact k : Rat)) (dPow q k)) (N + 1)

theorem dPow_pureEps_ge_two (Ω : QuatQ) (k : Nat) (hk : 2 ≤ k) :
    dPow ⟨qZero, Ω⟩ k = dZero := by
  match k with
  | 0 => omega
  | 1 => omega
  | 2 =>
      simp only [dPow, dMul, dOne, dZero, qMul_one_left, qMul_zero_left, qMul_zero_right, qAdd_zero_left]
  | k' + 3 =>
      have ih := dPow_pureEps_ge_two Ω (k' + 2) (by omega)
      change dMul (dPow ⟨qZero, Ω⟩ (k' + 2)) ⟨qZero, Ω⟩ = dZero
      rw [ih]
      simp only [dMul, dZero, qMul_zero_left, qAdd_zero_left]

/-- **Theorem 3l (`qExp` on Pure Infinitesimal `ε·Ω` Terminates at Term 1 as `1 + ε·Ω`):**
    Because `(ε·Ω)² = 0`, EVERY truncation `N ≥ 1` of `dExp ⟨0, Ω⟩ N` equals `⟨1, Ω⟩`! -/
theorem dExp_eps_step (Ω : QuatQ) (N : Nat) (hN : 1 ≤ N) :
    dExp ⟨qZero, Ω⟩ N = ⟨qOne, Ω⟩ := by
  induction N with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          unfold dExp
          change dAdd (dAdd dZero (dScale ((1 : Rat) / (fact 0 : Rat)) (dPow ⟨qZero, Ω⟩ 0)))
                      (dScale ((1 : Rat) / (fact 1 : Rat)) (dPow ⟨qZero, Ω⟩ 1)) = ⟨qOne, Ω⟩
          have hf0 : (1 : Rat) / (fact 0 : Rat) = 1 := by simp [fact]; grind
          have hf1 : (1 : Rat) / (fact 1 : Rat) = 1 := by simp [fact]; grind
          rw [hf0, hf1]
          simp only [dPow, dMul, dAdd, dScale, dOne, dZero,
            qMul_one_left, qMul_zero_right,
            qScale_one, qScale_qZero, qAdd_zero_left, qAdd_zero_right]
      | succ j =>
          change dAdd (dExp ⟨qZero, Ω⟩ (j + 1))
            (dScale ((1 : Rat) / (fact (j + 2) : Rat)) (dPow ⟨qZero, Ω⟩ (j + 2))) = ⟨qOne, Ω⟩
          rw [ih (by omega), dPow_pureEps_ge_two Ω (j + 2) (by omega)]
          simp only [dScale, dZero, dAdd, qScale_qZero, qAdd_zero_right]

/-- **Theorem 3m (Dual Flow Step Recovers Exact `qExp` Tangent Velocity):**
    Multiplying the flow snapshot `qExp(t·Ω, N)` by the infinitesimal step `1 + ε·Ω`
    yields exact tangent velocity `qExp(t·Ω, N) · Ω` (matching `Kernel.E.qExp_unit_velocity`)! -/
theorem dExp_flow_velocity (Ω : QuatQ) (t : Rat) (N : Nat) :
    dMul ⟨qExp (qScale t Ω) N, qZero⟩ (dExp ⟨qZero, Ω⟩ 1) =
      ⟨qExp (qScale t Ω) N, qMul (qExp (qScale t Ω) N) Ω⟩ := by
  rw [dExp_eps_step Ω 1 (Nat.le_refl 1)]
  simp only [dMul, qMul_one_right, qAdd_zero_right]

-- =====================================================================
-- 4. UNIFIED WITH `Kernel.Axioms` (`limitsRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying algebraic zoom (`ε² = 0`), infinitary limit zoom, and
    Microscope ↔ Telescope mirror symmetry inside `Kernel.Axioms.RuleSystem`. -/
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

abbrev limitsRuleSystem : Kernel.Axioms.RuleSystem.{0, 0} LimitsJudgment where
  Id := LimitsRuleId
  step
    | .polyAlgZoom =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ (P : List Rat) (a : Rat), j = .polyDualDeriv P a (evalPolyDual P ⟨a, 1⟩).eps
    | .observeSeqBound =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ (x : Nat → Rat) (L ε : Rat),
            j = .seqWithin x L ε ∧ 0 < ε ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (x n - L) < ε
    | .seqLimitOmega => fun P c =>
        ∃ (x : Nat → Rat) (L : Rat),
          P = (fun p => ∃ ε : Rat, 0 < ε ∧ p = .seqWithin x L ε) ∧
          c = .seqLimit x L
    | .observeLimInf =>
        Kernel.Axioms.axiomSchemaRule fun j =>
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
    (hd : Kernel.Axioms.Derives limitsRuleSystem j) :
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
    Kernel.Axioms.Derives limitsRuleSystem (.polyDualDeriv P a (evalPolyDual P ⟨a, 1⟩).eps) :=
  Kernel.Axioms.Derives.step (S := limitsRuleSystem) .polyAlgZoom ⟨rfl, P, a, rfl⟩
    (fun _ hp => False.elim hp)

theorem limitsRuleSystem_seqLimit_derives {x : Nat → Rat} {L : Rat} (h : SeqTendsTo x L) :
    Kernel.Axioms.Derives limitsRuleSystem (.seqLimit x L) := by
  refine Kernel.Axioms.Derives.step (S := limitsRuleSystem) .seqLimitOmega ⟨x, L, rfl, rfl⟩ ?_
  rintro p ⟨ε, hε, rfl⟩
  exact Kernel.Axioms.Derives.step (S := limitsRuleSystem) .observeSeqBound
    ⟨rfl, x, L, ε, rfl, hε, h ε hε⟩ (fun _ hp => False.elim hp)

theorem limitsRuleSystem_mirror_derives {f : Rat → Rat} {L : Rat} (h : LimAtInf f L) :
    Kernel.Axioms.Derives limitsRuleSystem (.limAtRightZeroJ (fun h => f ((1 : Rat) / h)) L) := by
  refine Kernel.Axioms.Derives.step (S := limitsRuleSystem) .mirrorFlip ⟨f, L, rfl, rfl⟩ ?_
  rintro p rfl
  exact Kernel.Axioms.Derives.step (S := limitsRuleSystem) .observeLimInf
    ⟨rfl, f, L, rfl, h⟩ (fun _ hp => False.elim hp)

/-- **Theorem 4b (Strict Independence of the Infinitary Limit Rule):**
    Finitary algebraic zoom alone never derives sequence convergence `.seqLimit`;
    assembling all `ε > 0` bounds strictly requires the infinitary limit rule `.seqLimitOmega`! -/
theorem limitsRuleSystem_infinitary_independent :
    Kernel.Axioms.Independent limitsRuleSystem .seqLimitOmega := by
  refine ⟨.seqLimit (fun n => (1 : Rat) / ((n + 1 : Nat) : Rat)) 0,
          limitsRuleSystem_seqLimit_derives inv_nat_tendsTo_zero, ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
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
    Kernel.Axioms.Independent limitsRuleSystem .mirrorFlip := by
  refine ⟨.limAtRightZeroJ (fun h => (1 : Rat) / ((1 : Rat) / h)) 0,
          limitsRuleSystem_mirror_derives limAtInf_inv_zero, ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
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

#print axioms seqTendsTo_iff_cauchyEq
#print axioms seqTendsTo_unique
#print axioms seqTendsTo_isCauchy
#print axioms seqTendsTo_const
#print axioms seqTendsTo_add
#print axioms seqTendsTo_neg
#print axioms seqTendsTo_sub
#print axioms seqTendsTo_mul
#print axioms seqTendsTo_squeeze
#print axioms inv_nat_tendsTo_zero
#print axioms limAt_unique
#print axioms limAtRight_unique
#print axioms limAtInf_unique
#print axioms limAt_const
#print axioms limAt_id
#print axioms limAt_add
#print axioms limAt_mul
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
#print axioms dEps_sq_zero
#print axioms dMul_assoc
#print axioms dMul_leibniz
#print axioms dualQ_unit_norm_iff_tangent
#print axioms dualQ_unit_at_one_pure_im
#print axioms sdg_forbids_bool_snap
#print axioms sdg_classical_impossibility
#print axioms hasDerivAt_unique
#print axioms hasDerivAt_const
#print axioms hasDerivAt_id
#print axioms hasDerivAt_add
#print axioms hasDerivAt_mul
#print axioms hasDerivAt_pow
#print axioms dual_poly_eq_derivPoly
#print axioms limit_poly_eq_derivPoly
#print axioms dual_eq_limit_deriv_poly
#print axioms dExp_eps_step
#print axioms dExp_flow_velocity
#print axioms limitsRuleSystem_sound
#print axioms limitsRuleSystem_poly_derives
#print axioms limitsRuleSystem_seqLimit_derives
#print axioms limitsRuleSystem_mirror_derives
#print axioms limitsRuleSystem_infinitary_independent
#print axioms limitsRuleSystem_mirror_independent

end Kernel.Limits
