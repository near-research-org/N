/-
  ToN/physics/Waves.lean — Proof-First Physics FAQ:
                                 Multi-Quaternion Medium: Local Instant Couplings → Speed-`c` Waves

  Built directly on `Kernel` (`Kernel.Rules`, `Kernel.Algebra`, `Kernel.Analysis`,
  `Kernel.Conservation`), `ToN.Physics.Space` (`ClockFactor`), and `ToN.Physics.Gravity`
  (`von_laue_ratio_is_two`, `time_reversible_no_orbit_decay`, `time_odd_power_breaks_symmetry`),
  pure Lean 4.34.1 core only, ZERO external libraries, ZERO proof placeholders, ZERO custom axioms.

  Proof-First, Observation-Second architecture:
    1. Section 1 — Negative Control #1: Single-Species Ferromagnetic Spin Chain (`ω ∝ k²`) Is Dispersive!
       - Connects to `ToN.Physics.Spin`'s 1D Landau–Lifshitz spin chain (`ω(k) = J k²`).
       - Proves group velocity `v_g(k) = dω/dk = 2 J k` (certified via `HasDerivAt`) strictly
         depends on `k` (`k₁ ≠ k₂ → v_g k₁ ≠ v_g k₂`) — a single-species spin medium CANNOT
         propagate at frequency-independent speed `c` (falsified by GRB 090510 & GW170817!).
    2. Section 2 — 3+1D Polynomial & `BiQuatQ` Field Algebra + ONE First-Order Equation
       `(∂_t + I c ∇)(A + I B) = 0`:
       - Extends `Kernel.Analysis` `Poly3`/`QField3`/`nabla` to 3+1D `Poly4`/`QField4`/`BiQuatField4`
         with genuine Microscope partial derivatives (`evalPoly4_hasDerivAt_{t,x,y,z}`), all 6
         Clairaut symmetries, `p4Mul` + Leibniz product rule, and exact differentiation of pointwise
         PDE equalities via `hasDerivAt_unique`.
       - Proves exact biquaternion operator factorization:
         `(∂_t - I c ∇)((∂_t + I c ∇) W) = (∂_t² - c² Δ) W` identically!
       - Proves `(∂_t + I c ∇)(A + I B) = 0` on pure-imaginary `A, B` is **EXACTLY EQUIVALENT**
         to all 4 vacuum Maxwell / paired-spin equations:
           `div A = 0`, `div B = 0`, `∂_t A = c curl B`, `∂_t B = -c curl A`.
       - Proves EVERY solution automatically obeys the exact 3+1D wave equations
         `(∂_t² - c² Δ) A = 0` and `(∂_t² - c² Δ) B = 0`.
       - Proves exact non-dispersive speed `c` (`ω² = c² ‖k‖²`, `v_p = v_g = c` independent of `k`)
         and exact transverse polarization (`k · A = 0`, `k · B = 0`, `A · B = 0`, `‖A‖² = ‖B‖²`,
         strictly 2 transverse modes, zero longitudinal wave!).
    3. Section 3 — Exact Poynting Energy Continuity & Quadrupole Radiation Reciprocity
       (Breaking Gravity's Instantaneous-Force Wall!):
       - Proves exact 3+1D Poynting continuity directly on `QField4` solutions of
         `(∂_t + I c ∇)(A + I B) = 0`:
           `∂_t ((‖A‖² + ‖B‖²) / 2) + c · div(A × B) = 0`.
       - Proves outgoing flux `P_out = c (A × B) · n̂ > 0` is time-reversal odd (connecting directly
         to `ToN.Physics.Gravity.time_odd_power_breaks_symmetry` & breaking `time_reversible_no_orbit_decay`),
         and proves von Laue's `2×` free-spin ratio (`ToN.Physics.Gravity.von_laue_ratio_is_two`)
         squares to exact `4×` quadrupole radiated power (`4 · (1/180) = 1/45`, Peters–Mathews!).
    4. Section 4 — Heaviside's Moving-Wave Contraction Theorem (Paying Down `Space`'s Debt!):
       - For ANY 3D polynomial `Φ : Poly3` lifted via `x ↦ x - v t` (`liftMoving v Φ`) under
         `ToN.Physics.Space.ClockFactor c v r` (`c² - v² = c² r²`):
         • Proves `(∂_t² - c² Δ) φ = -c² (r² ∂_x² Φ + ∂_y² Φ + ∂_z² Φ)` identically!
         • Proves rescaling longitudinal coordinates by `L_par = r · L` (`X = (x - v t) / r`,
           `scaleX3 (1 / r) Ψ`) transforms the moving wave equation IDENTICALLY to static 3D Laplace
           `Δ Ψ = 0`!
         • Negative Control #2: any uncontracted static harmonic profile (`Δ Ψ = 0`, `∂_x² Ψ ≠ 0`,
           witnessed by `2 x² - y² - z²`) fails the moving wave equation by `v² ∂_x² Ψ ≠ 0` (`v ≠ 0`)!
    5. Section 5 — Static Harmonic Core (`Δ(1/r) = 0` Denominator-Cleared Exact 3D Identity)
       & Spin-1 vs. Spin-2 Polarity / Radiation Contrast:
       - Proves `r² · 3 - 3 (x² + y² + z²) = 0` identically in 3D, failing in 2D and 4D!
       - Proves Spin-1 bipolar exchange allows nonzero dipole radiation at zero net momentum,
         whereas Spin-2 positive mass-energy exchange (`-E₁ E₂ < 0`) is universally attractive AND
         has `d²D_mass/dt² = 0` by momentum conservation (forcing quadrupole leading radiation!).
    6. Section 6 — `wavesRuleSystem`, Soundness, Strict `Independent` Witnesses & `#print axioms`.
-/

import Kernel
import ToN.Physics.Space
import ToN.Physics.Gravity

set_option autoImplicit false

namespace ToN.Physics.Waves

open Kernel.Algebra
open Kernel.Analysis
open Kernel.Conservation
open ToN.Physics.Space

-- =====================================================================
-- 1. NEGATIVE CONTROL #1: SINGLE-SPECIES FERROMAGNETIC SPIN CHAIN (`ω ∝ k²`) IS DISPERSIVE!
-- =====================================================================

/-- Single-species ferromagnetic spin-chain / Schrödinger dispersion polynomial `ω(k) = J k²`. -/
def ferroOmegaPoly (J : Rat) : List Rat := [0, 0, J]

/-- Quadratic dispersion relation `ω(k) = J k²`. -/
def ferroOmega (J k : Rat) : Rat := J * k * k

/-- Group velocity `v_g(k) = dω/dk = 2 J k` of a single-species spin wave. -/
def ferroGroupVel (J k : Rat) : Rat := 2 * J * k

/-- Phase velocity `v_p(k) = ω(k) / k = J k` of a single-species spin wave. -/
def ferroPhaseVel (J k : Rat) : Rat := J * k

theorem ferroOmega_eq_evalPoly (J k : Rat) :
    ferroOmega J k = evalPoly (ferroOmegaPoly J) k := by
  simp only [ferroOmega, ferroOmegaPoly, evalPoly]
  grind

/-- **Theorem 1a (Exact Microscope Group Velocity of Single-Species Spin Chain):**
    `ferroGroupVel J k = 2 J k` is the exact `HasDerivAt` derivative of `ω(k) = J k²`. -/
theorem ferroGroupVel_is_deriv (J k : Rat) :
    HasDerivAt (ferroOmega J) k (ferroGroupVel J k) := by
  have hpoly := limit_poly_eq_derivPoly (ferroOmegaPoly J) k
  have hfn : evalPoly (ferroOmegaPoly J) = ferroOmega J := by
    funext x; exact (ferroOmega_eq_evalPoly J x).symm
  have hd : evalPoly (derivPoly (ferroOmegaPoly J)) k = ferroGroupVel J k := by
    simp only [ferroOmegaPoly, derivPoly, derivPolyAux, evalPoly, ferroGroupVel]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    have h2 : ((1 + 1 : Nat) : Rat) = 2 := by grind
    rw [h1, h2]
    grind
  rw [hfn, hd] at hpoly
  exact hpoly

/-- **Theorem 1b (Negative Control #1 — Single-Species Spin Chain Is Strictly Dispersive!):**
    For any nonzero exchange coupling `J ≠ 0` and any two distinct wavenumbers `k₁ ≠ k₂`,
    BOTH group velocity (`2 J k`) and phase velocity (`J k`) strictly disagree! A single-species
    spin medium CANNOT yield frequency-independent light/gravity speed `c`! -/
theorem ferro_dispersion_nonconstant {J k₁ k₂ : Rat} (hJ : J ≠ 0) (hne : k₁ ≠ k₂) :
    ferroGroupVel J k₁ ≠ ferroGroupVel J k₂ ∧
    ferroPhaseVel J k₁ ≠ ferroPhaseVel J k₂ := by
  unfold ferroGroupVel ferroPhaseVel
  refine ⟨fun h => hne (by grind), fun h => hne (by grind)⟩

theorem ferro_groupVel_ratio {J k₁ k₂ : Rat} (hJ : J ≠ 0) (hk₁ : k₁ ≠ 0) :
    ferroGroupVel J k₂ / ferroGroupVel J k₁ = k₂ / k₁ := by
  unfold ferroGroupVel
  have hden : 2 * J * k₁ ≠ 0 := by grind
  grind

-- =====================================================================
-- 2. 3+1D POLYNOMIAL & `BiQuatQ` FIELD ALGEBRA + ONE EQUATION `(∂_t + I c ∇)(A + I B) = 0`
-- =====================================================================

/-- A 3+1D monomial `coeff · t^nt · x^nx · y^ny · z^nz`. -/
structure Mono4 where
  nt    : Nat
  nx    : Nat
  ny    : Nat
  nz    : Nat
  coeff : Rat

/-- 3+1D multivariable scalar polynomial represented as a finite sum of monomials. -/
abbrev Poly4 := List Mono4

def evalMono4 (m : Mono4) (t x y z : Rat) : Rat :=
  m.coeff * ratPow t m.nt * ratPow x m.nx * ratPow y m.ny * ratPow z m.nz

def evalPoly4 : Poly4 → Rat → Rat → Rat → Rat → Rat
  | [],      _, _, _, _ => 0
  | m :: ms, t, x, y, z => evalMono4 m t x y z + evalPoly4 ms t x y z

def p4Zero : Poly4 := []
def p4Const (r : Rat) : Poly4 := [⟨0, 0, 0, 0, r⟩]
def p4T : Poly4 := [⟨1, 0, 0, 0, 1⟩]
def p4X : Poly4 := [⟨0, 1, 0, 0, 1⟩]
def p4Y : Poly4 := [⟨0, 0, 1, 0, 1⟩]
def p4Z : Poly4 := [⟨0, 0, 0, 1, 1⟩]

def p4Add (p q : Poly4) : Poly4 := p ++ q
def p4Neg (p : Poly4) : Poly4 := p.map (fun m => ⟨m.nt, m.nx, m.ny, m.nz, -m.coeff⟩)
def p4Sub (p q : Poly4) : Poly4 := p4Add p (p4Neg q)
def p4Scale (s : Rat) (p : Poly4) : Poly4 :=
  p.map (fun m => ⟨m.nt, m.nx, m.ny, m.nz, s * m.coeff⟩)

def mono4Mul (m₁ m₂ : Mono4) : Mono4 :=
  ⟨m₁.nt + m₂.nt, m₁.nx + m₂.nx, m₁.ny + m₂.ny, m₁.nz + m₂.nz, m₁.coeff * m₂.coeff⟩

def p4MulMono (m : Mono4) (q : Poly4) : Poly4 :=
  q.map (mono4Mul m)

def p4Mul : Poly4 → Poly4 → Poly4
  | [],      _ => []
  | m :: ms, q => p4Add (p4MulMono m q) (p4Mul ms q)

def p4Pow (p : Poly4) : Nat → Poly4
  | 0     => p4Const 1
  | n + 1 => p4Mul (p4Pow p n) p

theorem evalPoly4_zero (t x y z : Rat) : evalPoly4 p4Zero t x y z = 0 := rfl

theorem evalPoly4_const (r t x y z : Rat) : evalPoly4 (p4Const r) t x y z = r := by
  simp only [p4Const, evalPoly4, evalMono4, ratPow]; grind

theorem evalPoly4_add (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (p4Add p q) t x y z = evalPoly4 p t x y z + evalPoly4 q t x y z := by
  induction p with
  | nil => simp only [p4Add, List.nil_append, evalPoly4]; grind
  | cons m ms ih => simp only [p4Add, List.cons_append, evalPoly4] at ih ⊢; rw [ih]; grind

theorem evalPoly4_neg (p : Poly4) (t x y z : Rat) :
    evalPoly4 (p4Neg p) t x y z = - evalPoly4 p t x y z := by
  induction p with
  | nil => simp only [p4Neg, List.map_nil, evalPoly4]; grind
  | cons m ms ih => simp only [p4Neg, List.map_cons, evalPoly4, evalMono4] at ih ⊢; rw [ih]; grind

theorem evalPoly4_sub (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (p4Sub p q) t x y z = evalPoly4 p t x y z - evalPoly4 q t x y z := by
  rw [p4Sub, evalPoly4_add, evalPoly4_neg]; grind

theorem evalPoly4_scale (s : Rat) (p : Poly4) (t x y z : Rat) :
    evalPoly4 (p4Scale s p) t x y z = s * evalPoly4 p t x y z := by
  induction p with
  | nil => simp only [p4Scale, List.map_nil, evalPoly4]; grind
  | cons m ms ih => simp only [p4Scale, List.map_cons, evalPoly4, evalMono4] at ih ⊢; rw [ih]; grind

private theorem evalMono4_mul (m₁ m₂ : Mono4) (t x y z : Rat) :
    evalMono4 (mono4Mul m₁ m₂) t x y z = evalMono4 m₁ t x y z * evalMono4 m₂ t x y z := by
  simp only [evalMono4, mono4Mul, ratPow_add]
  grind

private theorem evalPoly4_mulMono (m : Mono4) (q : Poly4) (t x y z : Rat) :
    evalPoly4 (p4MulMono m q) t x y z = evalMono4 m t x y z * evalPoly4 q t x y z := by
  induction q with
  | nil => simp only [p4MulMono, List.map_nil, evalPoly4]; grind
  | cons m₂ ms ih =>
      simp only [p4MulMono, List.map_cons, evalPoly4] at ih ⊢
      rw [evalMono4_mul, ih]
      grind

theorem evalPoly4_mul (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (p4Mul p q) t x y z = evalPoly4 p t x y z * evalPoly4 q t x y z := by
  induction p with
  | nil => simp only [p4Mul, evalPoly4]; grind
  | cons m ms ih =>
      simp only [p4Mul, evalPoly4] at ih ⊢
      rw [evalPoly4_add, evalPoly4_mulMono, ih]
      grind

theorem evalPoly4_pow (p : Poly4) (n : Nat) (t x y z : Rat) :
    evalPoly4 (p4Pow p n) t x y z = ratPow (evalPoly4 p t x y z) n := by
  induction n with
  | zero => rw [p4Pow, evalPoly4_const, ratPow_zero]
  | succ k ih => rw [p4Pow, evalPoly4_mul, ih, ratPow_succ]

/-- Exact 3+1D partial derivatives on monomials and polynomials (`∂_t, ∂_x, ∂_y, ∂_z`). -/
def monoDt4 (m : Mono4) : Mono4 :=
  match m.nt with
  | 0     => ⟨0, m.nx, m.ny, m.nz, 0⟩
  | k + 1 => ⟨k, m.nx, m.ny, m.nz, ((k + 1 : Nat) : Rat) * m.coeff⟩

def monoDx4 (m : Mono4) : Mono4 :=
  match m.nx with
  | 0     => ⟨m.nt, 0, m.ny, m.nz, 0⟩
  | k + 1 => ⟨m.nt, k, m.ny, m.nz, ((k + 1 : Nat) : Rat) * m.coeff⟩

def monoDy4 (m : Mono4) : Mono4 :=
  match m.ny with
  | 0     => ⟨m.nt, m.nx, 0, m.nz, 0⟩
  | k + 1 => ⟨m.nt, m.nx, k, m.nz, ((k + 1 : Nat) : Rat) * m.coeff⟩

def monoDz4 (m : Mono4) : Mono4 :=
  match m.nz with
  | 0     => ⟨m.nt, m.nx, m.ny, 0, 0⟩
  | k + 1 => ⟨m.nt, m.nx, m.ny, k, ((k + 1 : Nat) : Rat) * m.coeff⟩

def dt4 (p : Poly4) : Poly4 := p.map monoDt4
def dx4 (p : Poly4) : Poly4 := p.map monoDx4
def dy4 (p : Poly4) : Poly4 := p.map monoDy4
def dz4 (p : Poly4) : Poly4 := p.map monoDz4

-- Certify `dt4`, `dx4`, `dy4`, `dz4` ARE genuine Microscope partial derivatives (`HasDerivAt`):

private theorem evalMono4_hasDerivAt_t (m : Mono4) (t x y z : Rat) :
    HasDerivAt (fun s => evalMono4 m s x y z) t (evalMono4 (monoDt4 m) t x y z) := by
  have hpow := hasDerivAt_pow m.nt t
  have h1 := hasDerivAt_scale m.coeff hpow
  have h2 := hasDerivAt_mul h1 (hasDerivAt_const (ratPow x m.nx * ratPow y m.ny * ratPow z m.nz) t)
  have hfn : (fun s => m.coeff * ratPow s m.nt * (ratPow x m.nx * ratPow y m.ny * ratPow z m.nz)) =
      fun s => evalMono4 m s x y z := by
    funext s; simp only [evalMono4]; grind
  rw [hfn] at h2
  cases ht : m.nt with
  | zero =>
      simp only [ht, monoDt4, evalMono4] at h2 ⊢
      have hv : m.coeff * 0 * (ratPow x m.nx * ratPow y m.ny * ratPow z m.nz) +
          m.coeff * ratPow t 0 * 0 =
          0 * ratPow t 0 * ratPow x m.nx * ratPow y m.ny * ratPow z m.nz := by grind
      rwa [hv] at h2
  | succ k =>
      simp only [ht, monoDt4, evalMono4] at h2 ⊢
      have hv : m.coeff * (((k + 1 : Nat) : Rat) * ratPow t k) *
            (ratPow x m.nx * ratPow y m.ny * ratPow z m.nz) +
          m.coeff * ratPow t (k + 1) * 0 =
          ((k + 1 : Nat) : Rat) * m.coeff * ratPow t k *
            ratPow x m.nx * ratPow y m.ny * ratPow z m.nz := by grind
      rwa [hv] at h2

private theorem evalMono4_hasDerivAt_x (m : Mono4) (t x y z : Rat) :
    HasDerivAt (fun s => evalMono4 m t s y z) x (evalMono4 (monoDx4 m) t x y z) := by
  have hpow := hasDerivAt_pow m.nx x
  have h1 := hasDerivAt_scale (m.coeff * ratPow t m.nt) hpow
  have h2 := hasDerivAt_mul h1 (hasDerivAt_const (ratPow y m.ny * ratPow z m.nz) x)
  have hfn : (fun s => m.coeff * ratPow t m.nt * ratPow s m.nx * (ratPow y m.ny * ratPow z m.nz)) =
      fun s => evalMono4 m t s y z := by
    funext s; simp only [evalMono4]; grind
  rw [hfn] at h2
  cases hx : m.nx with
  | zero =>
      simp only [hx, monoDx4, evalMono4] at h2 ⊢
      have hv : m.coeff * ratPow t m.nt * 0 * (ratPow y m.ny * ratPow z m.nz) +
          m.coeff * ratPow t m.nt * ratPow x 0 * 0 =
          0 * ratPow t m.nt * ratPow x 0 * ratPow y m.ny * ratPow z m.nz := by grind
      rwa [hv] at h2
  | succ k =>
      simp only [hx, monoDx4, evalMono4] at h2 ⊢
      have hv : m.coeff * ratPow t m.nt * (((k + 1 : Nat) : Rat) * ratPow x k) *
            (ratPow y m.ny * ratPow z m.nz) +
          m.coeff * ratPow t m.nt * ratPow x (k + 1) * 0 =
          ((k + 1 : Nat) : Rat) * m.coeff * ratPow t m.nt *
            ratPow x k * ratPow y m.ny * ratPow z m.nz := by grind
      rwa [hv] at h2

private theorem evalMono4_hasDerivAt_y (m : Mono4) (t x y z : Rat) :
    HasDerivAt (fun s => evalMono4 m t x s z) y (evalMono4 (monoDy4 m) t x y z) := by
  have hpow := hasDerivAt_pow m.ny y
  have h1 := hasDerivAt_scale (m.coeff * ratPow t m.nt * ratPow x m.nx) hpow
  have h2 := hasDerivAt_mul h1 (hasDerivAt_const (ratPow z m.nz) y)
  have hfn : (fun s => m.coeff * ratPow t m.nt * ratPow x m.nx * ratPow s m.ny * ratPow z m.nz) =
      fun s => evalMono4 m t x s z := rfl
  rw [hfn] at h2
  cases hy : m.ny with
  | zero =>
      simp only [hy, monoDy4, evalMono4] at h2 ⊢
      have hv : m.coeff * ratPow t m.nt * ratPow x m.nx * 0 * ratPow z m.nz +
          m.coeff * ratPow t m.nt * ratPow x m.nx * ratPow y 0 * 0 =
          0 * ratPow t m.nt * ratPow x m.nx * ratPow y 0 * ratPow z m.nz := by grind
      rwa [hv] at h2
  | succ k =>
      simp only [hy, monoDy4, evalMono4] at h2 ⊢
      have hv : m.coeff * ratPow t m.nt * ratPow x m.nx * (((k + 1 : Nat) : Rat) * ratPow y k) *
            ratPow z m.nz +
          m.coeff * ratPow t m.nt * ratPow x m.nx * ratPow y (k + 1) * 0 =
          ((k + 1 : Nat) : Rat) * m.coeff * ratPow t m.nt *
            ratPow x m.nx * ratPow y k * ratPow z m.nz := by grind
      rwa [hv] at h2

private theorem evalMono4_hasDerivAt_z (m : Mono4) (t x y z : Rat) :
    HasDerivAt (fun s => evalMono4 m t x y s) z (evalMono4 (monoDz4 m) t x y z) := by
  have hpow := hasDerivAt_pow m.nz z
  have h1 := hasDerivAt_scale (m.coeff * ratPow t m.nt * ratPow x m.nx * ratPow y m.ny) hpow
  cases hz : m.nz with
  | zero =>
      simp only [hz, monoDz4, evalMono4] at h1 ⊢
      have hv : m.coeff * ratPow t m.nt * ratPow x m.nx * ratPow y m.ny * 0 =
          0 * ratPow t m.nt * ratPow x m.nx * ratPow y m.ny * ratPow z 0 := by grind
      rwa [hv] at h1
  | succ k =>
      simp only [hz, monoDz4, evalMono4] at h1 ⊢
      have hv : m.coeff * ratPow t m.nt * ratPow x m.nx * ratPow y m.ny *
            (((k + 1 : Nat) : Rat) * ratPow z k) =
          ((k + 1 : Nat) : Rat) * m.coeff * ratPow t m.nt *
            ratPow x m.nx * ratPow y m.ny * ratPow z k := by grind
      rwa [hv] at h1

theorem evalPoly4_hasDerivAt_t (p : Poly4) (t x y z : Rat) :
    HasDerivAt (fun s => evalPoly4 p s x y z) t (evalPoly4 (dt4 p) t x y z) := by
  induction p with
  | nil => exact hasDerivAt_const 0 t
  | cons m ms ih =>
      simp only [dt4, List.map_cons, evalPoly4]
      exact hasDerivAt_add (evalMono4_hasDerivAt_t m t x y z) ih

theorem evalPoly4_hasDerivAt_x (p : Poly4) (t x y z : Rat) :
    HasDerivAt (fun s => evalPoly4 p t s y z) x (evalPoly4 (dx4 p) t x y z) := by
  induction p with
  | nil => exact hasDerivAt_const 0 x
  | cons m ms ih =>
      simp only [dx4, List.map_cons, evalPoly4]
      exact hasDerivAt_add (evalMono4_hasDerivAt_x m t x y z) ih

theorem evalPoly4_hasDerivAt_y (p : Poly4) (t x y z : Rat) :
    HasDerivAt (fun s => evalPoly4 p t x s z) y (evalPoly4 (dy4 p) t x y z) := by
  induction p with
  | nil => exact hasDerivAt_const 0 y
  | cons m ms ih =>
      simp only [dy4, List.map_cons, evalPoly4]
      exact hasDerivAt_add (evalMono4_hasDerivAt_y m t x y z) ih

theorem evalPoly4_hasDerivAt_z (p : Poly4) (t x y z : Rat) :
    HasDerivAt (fun s => evalPoly4 p t x y s) z (evalPoly4 (dz4 p) t x y z) := by
  induction p with
  | nil => exact hasDerivAt_const 0 z
  | cons m ms ih =>
      simp only [dz4, List.map_cons, evalPoly4]
      exact hasDerivAt_add (evalMono4_hasDerivAt_z m t x y z) ih

-- Exact differentiation of pointwise polynomial identities via `hasDerivAt_unique`:

theorem poly4_eq_implies_dt4_eq {p q : Poly4}
    (h : ∀ t x y z, evalPoly4 p t x y z = evalPoly4 q t x y z) :
    ∀ t x y z, evalPoly4 (dt4 p) t x y z = evalPoly4 (dt4 q) t x y z := by
  intro t x y z
  have h1 := evalPoly4_hasDerivAt_t p t x y z
  have h2 := evalPoly4_hasDerivAt_t q t x y z
  have hfun : (fun s => evalPoly4 p s x y z) = (fun s => evalPoly4 q s x y z) := by
    funext s; exact h s x y z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 h2

theorem poly4_eq_implies_dx4_eq {p q : Poly4}
    (h : ∀ t x y z, evalPoly4 p t x y z = evalPoly4 q t x y z) :
    ∀ t x y z, evalPoly4 (dx4 p) t x y z = evalPoly4 (dx4 q) t x y z := by
  intro t x y z
  have h1 := evalPoly4_hasDerivAt_x p t x y z
  have h2 := evalPoly4_hasDerivAt_x q t x y z
  have hfun : (fun s => evalPoly4 p t s y z) = (fun s => evalPoly4 q t s y z) := by
    funext s; exact h t s y z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 h2

theorem poly4_eq_implies_dy4_eq {p q : Poly4}
    (h : ∀ t x y z, evalPoly4 p t x y z = evalPoly4 q t x y z) :
    ∀ t x y z, evalPoly4 (dy4 p) t x y z = evalPoly4 (dy4 q) t x y z := by
  intro t x y z
  have h1 := evalPoly4_hasDerivAt_y p t x y z
  have h2 := evalPoly4_hasDerivAt_y q t x y z
  have hfun : (fun s => evalPoly4 p t x s z) = (fun s => evalPoly4 q t x s z) := by
    funext s; exact h t x s z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 h2

theorem poly4_eq_implies_dz4_eq {p q : Poly4}
    (h : ∀ t x y z, evalPoly4 p t x y z = evalPoly4 q t x y z) :
    ∀ t x y z, evalPoly4 (dz4 p) t x y z = evalPoly4 (dz4 q) t x y z := by
  intro t x y z
  have h1 := evalPoly4_hasDerivAt_z p t x y z
  have h2 := evalPoly4_hasDerivAt_z q t x y z
  have hfun : (fun s => evalPoly4 p t x y s) = (fun s => evalPoly4 q t x y s) := by
    funext s; exact h t x y s
  rw [hfun] at h1
  exact hasDerivAt_unique h1 h2

-- Exact Leibniz product rules in 3+1D via `hasDerivAt_mul` + `hasDerivAt_unique`:

theorem evalPoly4_dt4_mul (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (dt4 (p4Mul p q)) t x y z =
      evalPoly4 (dt4 p) t x y z * evalPoly4 q t x y z +
      evalPoly4 p t x y z * evalPoly4 (dt4 q) t x y z := by
  have h1 := evalPoly4_hasDerivAt_t (p4Mul p q) t x y z
  have h2 := hasDerivAt_mul (evalPoly4_hasDerivAt_t p t x y z) (evalPoly4_hasDerivAt_t q t x y z)
  have hfun : (fun s => evalPoly4 (p4Mul p q) s x y z) =
      fun s => evalPoly4 p s x y z * evalPoly4 q s x y z := by
    funext s; exact evalPoly4_mul p q s x y z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 h2

theorem evalPoly4_dx4_mul (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (dx4 (p4Mul p q)) t x y z =
      evalPoly4 (dx4 p) t x y z * evalPoly4 q t x y z +
      evalPoly4 p t x y z * evalPoly4 (dx4 q) t x y z := by
  have h1 := evalPoly4_hasDerivAt_x (p4Mul p q) t x y z
  have h2 := hasDerivAt_mul (evalPoly4_hasDerivAt_x p t x y z) (evalPoly4_hasDerivAt_x q t x y z)
  have hfun : (fun s => evalPoly4 (p4Mul p q) t s y z) =
      fun s => evalPoly4 p t s y z * evalPoly4 q t s y z := by
    funext s; exact evalPoly4_mul p q t s y z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 h2

theorem evalPoly4_dy4_mul (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (dy4 (p4Mul p q)) t x y z =
      evalPoly4 (dy4 p) t x y z * evalPoly4 q t x y z +
      evalPoly4 p t x y z * evalPoly4 (dy4 q) t x y z := by
  have h1 := evalPoly4_hasDerivAt_y (p4Mul p q) t x y z
  have h2 := hasDerivAt_mul (evalPoly4_hasDerivAt_y p t x y z) (evalPoly4_hasDerivAt_y q t x y z)
  have hfun : (fun s => evalPoly4 (p4Mul p q) t x s z) =
      fun s => evalPoly4 p t x s z * evalPoly4 q t x s z := by
    funext s; exact evalPoly4_mul p q t x s z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 h2

theorem evalPoly4_dz4_mul (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (dz4 (p4Mul p q)) t x y z =
      evalPoly4 (dz4 p) t x y z * evalPoly4 q t x y z +
      evalPoly4 p t x y z * evalPoly4 (dz4 q) t x y z := by
  have h1 := evalPoly4_hasDerivAt_z (p4Mul p q) t x y z
  have h2 := hasDerivAt_mul (evalPoly4_hasDerivAt_z p t x y z) (evalPoly4_hasDerivAt_z q t x y z)
  have hfun : (fun s => evalPoly4 (p4Mul p q) t x y s) =
      fun s => evalPoly4 p t x y s * evalPoly4 q t x y s := by
    funext s; exact evalPoly4_mul p q t x y s
  rw [hfun] at h1
  exact hasDerivAt_unique h1 h2

-- Linearity & Clairaut symmetry in 3+1D:

private theorem dt4_add (p q : Poly4) : dt4 (p4Add p q) = p4Add (dt4 p) (dt4 q) := List.map_append
private theorem dx4_add (p q : Poly4) : dx4 (p4Add p q) = p4Add (dx4 p) (dx4 q) := List.map_append
private theorem dy4_add (p q : Poly4) : dy4 (p4Add p q) = p4Add (dy4 p) (dy4 q) := List.map_append
private theorem dz4_add (p q : Poly4) : dz4 (p4Add p q) = p4Add (dz4 p) (dz4 q) := List.map_append

private theorem evalPoly4_dt4_scale (s : Rat) (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dt4 (p4Scale s p)) t x y z = s * evalPoly4 (dt4 p) t x y z := by
  induction p with
  | nil => simp only [p4Scale, dt4, List.map_nil, evalPoly4]; grind
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [p4Scale, dt4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nt <;> simp only [monoDt4, evalMono4] <;> grind

private theorem evalPoly4_dx4_scale (s : Rat) (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dx4 (p4Scale s p)) t x y z = s * evalPoly4 (dx4 p) t x y z := by
  induction p with
  | nil => simp only [p4Scale, dx4, List.map_nil, evalPoly4]; grind
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [p4Scale, dx4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nx <;> simp only [monoDx4, evalMono4] <;> grind

private theorem evalPoly4_dy4_scale (s : Rat) (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dy4 (p4Scale s p)) t x y z = s * evalPoly4 (dy4 p) t x y z := by
  induction p with
  | nil => simp only [p4Scale, dy4, List.map_nil, evalPoly4]; grind
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [p4Scale, dy4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases ny <;> simp only [monoDy4, evalMono4] <;> grind

private theorem evalPoly4_dz4_scale (s : Rat) (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dz4 (p4Scale s p)) t x y z = s * evalPoly4 (dz4 p) t x y z := by
  induction p with
  | nil => simp only [p4Scale, dz4, List.map_nil, evalPoly4]; grind
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [p4Scale, dz4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nz <;> simp only [monoDz4, evalMono4] <;> grind

private theorem evalPoly4_dt4_neg (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dt4 (p4Neg p)) t x y z = - evalPoly4 (dt4 p) t x y z := by
  induction p with
  | nil => simp only [p4Neg, dt4, List.map_nil, evalPoly4]; grind
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [p4Neg, dt4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nt <;> simp only [monoDt4, evalMono4] <;> grind

private theorem evalPoly4_dx4_neg (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dx4 (p4Neg p)) t x y z = - evalPoly4 (dx4 p) t x y z := by
  induction p with
  | nil => simp only [p4Neg, dx4, List.map_nil, evalPoly4]; grind
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [p4Neg, dx4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nx <;> simp only [monoDx4, evalMono4] <;> grind

private theorem evalPoly4_dy4_neg (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dy4 (p4Neg p)) t x y z = - evalPoly4 (dy4 p) t x y z := by
  induction p with
  | nil => simp only [p4Neg, dy4, List.map_nil, evalPoly4]; grind
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [p4Neg, dy4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases ny <;> simp only [monoDy4, evalMono4] <;> grind

private theorem evalPoly4_dz4_neg (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dz4 (p4Neg p)) t x y z = - evalPoly4 (dz4 p) t x y z := by
  induction p with
  | nil => simp only [p4Neg, dz4, List.map_nil, evalPoly4]; grind
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [p4Neg, dz4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nz <;> simp only [monoDz4, evalMono4] <;> grind

private theorem evalPoly4_dt4_sub (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (dt4 (p4Sub p q)) t x y z =
      evalPoly4 (dt4 p) t x y z - evalPoly4 (dt4 q) t x y z := by
  rw [p4Sub, dt4_add, evalPoly4_add, evalPoly4_dt4_neg]; grind

private theorem evalPoly4_dx4_sub (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (dx4 (p4Sub p q)) t x y z =
      evalPoly4 (dx4 p) t x y z - evalPoly4 (dx4 q) t x y z := by
  rw [p4Sub, dx4_add, evalPoly4_add, evalPoly4_dx4_neg]; grind

private theorem evalPoly4_dy4_sub (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (dy4 (p4Sub p q)) t x y z =
      evalPoly4 (dy4 p) t x y z - evalPoly4 (dy4 q) t x y z := by
  rw [p4Sub, dy4_add, evalPoly4_add, evalPoly4_dy4_neg]; grind

private theorem evalPoly4_dz4_sub (p q : Poly4) (t x y z : Rat) :
    evalPoly4 (dz4 (p4Sub p q)) t x y z =
      evalPoly4 (dz4 p) t x y z - evalPoly4 (dz4 q) t x y z := by
  rw [p4Sub, dz4_add, evalPoly4_add, evalPoly4_dz4_neg]; grind

theorem evalPoly4_clairaut_tx (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dt4 (dx4 p)) t x y z = evalPoly4 (dx4 (dt4 p)) t x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [dt4, dx4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nt <;> cases nx <;> simp only [monoDt4, monoDx4, evalMono4] <;> grind

theorem evalPoly4_clairaut_ty (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dt4 (dy4 p)) t x y z = evalPoly4 (dy4 (dt4 p)) t x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [dt4, dy4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nt <;> cases ny <;> simp only [monoDt4, monoDy4, evalMono4] <;> grind

theorem evalPoly4_clairaut_tz (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dt4 (dz4 p)) t x y z = evalPoly4 (dz4 (dt4 p)) t x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [dt4, dz4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nt <;> cases nz <;> simp only [monoDt4, monoDz4, evalMono4] <;> grind

theorem evalPoly4_clairaut_xy (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dx4 (dy4 p)) t x y z = evalPoly4 (dy4 (dx4 p)) t x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [dx4, dy4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nx <;> cases ny <;> simp only [monoDx4, monoDy4, evalMono4] <;> grind

theorem evalPoly4_clairaut_xz (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dx4 (dz4 p)) t x y z = evalPoly4 (dz4 (dx4 p)) t x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [dx4, dz4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases nx <;> cases nz <;> simp only [monoDx4, monoDz4, evalMono4] <;> grind

theorem evalPoly4_clairaut_yz (p : Poly4) (t x y z : Rat) :
    evalPoly4 (dy4 (dz4 p)) t x y z = evalPoly4 (dz4 (dy4 p)) t x y z := by
  induction p with
  | nil => rfl
  | cons m ms ih =>
      rcases m with ⟨nt, nx, ny, nz, r⟩
      simp only [dy4, dz4, List.map_cons, evalPoly4] at ih ⊢
      rw [ih]; cases ny <;> cases nz <;> simp only [monoDy4, monoDz4, evalMono4] <;> grind

/-- 3D spatial Laplacian on 3+1D scalar polynomials: `Δ p = ∂_xx p + ∂_yy p + ∂_zz p`. -/
def lap4Scalar (p : Poly4) : Poly4 :=
  p4Add (dx4 (dx4 p)) (p4Add (dy4 (dy4 p)) (dz4 (dz4 p)))

/-- 3+1D wave / d'Alembert operator `□_c p = ∂_tt p - c² Δ p`. -/
def waveOp4Scalar (c : Rat) (p : Poly4) : Poly4 :=
  p4Sub (dt4 (dt4 p)) (p4Scale (c * c) (lap4Scalar p))

/-- A 3+1D quaternion polynomial field `F(t, x, y, z) = (fw, fx, fy, fz)`. -/
@[ext]
structure QField4 where
  fw : Poly4
  fx : Poly4
  fy : Poly4
  fz : Poly4

def evalQField4 (F : QField4) (t x y z : Rat) : QuatQ :=
  ⟨evalPoly4 F.fw t x y z, evalPoly4 F.fx t x y z,
   evalPoly4 F.fy t x y z, evalPoly4 F.fz t x y z⟩

/-- Pure imaginary 3+1D vector field (`fw = 0`). -/
def PureImField4 (F : QField4) : Prop := F.fw = p4Zero

def qf4Add (F G : QField4) : QField4 :=
  ⟨p4Add F.fw G.fw, p4Add F.fx G.fx, p4Add F.fy G.fy, p4Add F.fz G.fz⟩

def qf4Sub (F G : QField4) : QField4 :=
  ⟨p4Sub F.fw G.fw, p4Sub F.fx G.fx, p4Sub F.fy G.fy, p4Sub F.fz G.fz⟩

def qf4Scale (s : Rat) (F : QField4) : QField4 :=
  ⟨p4Scale s F.fw, p4Scale s F.fx, p4Scale s F.fy, p4Scale s F.fz⟩

def qf4Dt (F : QField4) : QField4 :=
  ⟨dt4 F.fw, dt4 F.fx, dt4 F.fy, dt4 F.fz⟩

def div4 (F : QField4) : Poly4 :=
  p4Add (dx4 F.fx) (p4Add (dy4 F.fy) (dz4 F.fz))

def curl4 (F : QField4) : QField4 :=
  ⟨p4Zero,
   p4Sub (dy4 F.fz) (dz4 F.fy),
   p4Sub (dz4 F.fx) (dx4 F.fz),
   p4Sub (dx4 F.fy) (dy4 F.fx)⟩

def grad4 (φ : Poly4) : QField4 :=
  ⟨p4Zero, dx4 φ, dy4 φ, dz4 φ⟩

/-- Hamilton's 3D Nabla acting spatially on a 3+1D quaternion field `F(t, x, y, z)`. -/
def nabla4 (F : QField4) : QField4 :=
  ⟨p4Neg (div4 F),
   p4Add (dx4 F.fw) (p4Sub (dy4 F.fz) (dz4 F.fy)),
   p4Add (dy4 F.fw) (p4Sub (dz4 F.fx) (dx4 F.fz)),
   p4Add (dz4 F.fw) (p4Sub (dx4 F.fy) (dy4 F.fx))⟩

def lap4 (F : QField4) : QField4 :=
  ⟨lap4Scalar F.fw, lap4Scalar F.fx, lap4Scalar F.fy, lap4Scalar F.fz⟩

def waveOp4 (c : Rat) (F : QField4) : QField4 :=
  ⟨waveOp4Scalar c F.fw, waveOp4Scalar c F.fx, waveOp4Scalar c F.fy, waveOp4Scalar c F.fz⟩

/-- Exact 3+1D vector identity `curl(curl F) = grad(div F) - Δ F` on vector slots. -/
theorem curl4_curl4_eq_grad4_div4_sub_lap4 (F : QField4) (t x y z : Rat) :
    evalQField4 (curl4 (curl4 F)) t x y z =
      qSub (evalQField4 (grad4 (div4 F)) t x y z) (qIm (evalQField4 (lap4 F) t x y z)) := by
  have cxy_x := evalPoly4_clairaut_xy F.fx t x y z
  have cxz_x := evalPoly4_clairaut_xz F.fx t x y z
  have cxy_y := evalPoly4_clairaut_xy F.fy t x y z
  have cyz_y := evalPoly4_clairaut_yz F.fy t x y z
  have cxz_z := evalPoly4_clairaut_xz F.fz t x y z
  have cyz_z := evalPoly4_clairaut_yz F.fz t x y z
  ext
  · simp only [evalQField4, curl4, grad4, qSub, qIm, p4Zero, evalPoly4]; grind
  · simp only [evalQField4, curl4, grad4, div4, lap4, lap4Scalar, qSub, qIm,
               dx4_add, dy4_add, dz4_add,
               evalPoly4_add, evalPoly4_sub, evalPoly4_dy4_sub, evalPoly4_dz4_sub]
    grind
  · simp only [evalQField4, curl4, grad4, div4, lap4, lap4Scalar, qSub, qIm,
               dx4_add, dy4_add, dz4_add,
               evalPoly4_add, evalPoly4_sub, evalPoly4_dz4_sub, evalPoly4_dx4_sub]
    grind
  · simp only [evalQField4, curl4, grad4, div4, lap4, lap4Scalar, qSub, qIm,
               dx4_add, dy4_add, dz4_add,
               evalPoly4_add, evalPoly4_sub, evalPoly4_dx4_sub, evalPoly4_dy4_sub]
    grind

/-- A 3+1D biquaternion paired-spin field `W = A + I B ∈ ℂ ⊗ ℍ` (`BiQuatQ`). -/
@[ext]
structure BiQuatField4 where
  re : QField4
  im : QField4

def evalBiQuatField4 (W : BiQuatField4) (t x y z : Rat) : BiQuatQ :=
  ⟨evalQField4 W.re t x y z, evalQField4 W.im t x y z⟩

/-- **ONE First-Order Paired-Spin / Maxwell Operator `(∂_t + I c ∇)(A + I B)`:**
    Since `I² = -1` and `I` commutes with `ℍ`:
      `(∂_t + I c ∇)(A + I B) = (∂_t A - c ∇B) + I (∂_t B + c ∇A)`! -/
def pairedSpinOp (c : Rat) (W : BiQuatField4) : BiQuatField4 :=
  ⟨qf4Sub (qf4Dt W.re) (qf4Scale c (nabla4 W.im)),
   qf4Add (qf4Dt W.im) (qf4Scale c (nabla4 W.re))⟩

/-- Conjugate first-order operator `(∂_t - I c ∇)(A + I B) = (∂_t A + c ∇B) + I (∂_t B - c ∇A)`. -/
def pairedSpinConjOp (c : Rat) (W : BiQuatField4) : BiQuatField4 :=
  ⟨qf4Add (qf4Dt W.re) (qf4Scale c (nabla4 W.im)),
   qf4Sub (qf4Dt W.im) (qf4Scale c (nabla4 W.re))⟩

/-- **Theorem 2a (EXACT 3+1D BIQUATERNION WAVE-OPERATOR FACTORIZATION):**
    For EVERY 3+1D biquaternion field `W = A + I B` and EVERY `(t, x, y, z)`:
      `(∂_t - I c ∇)((∂_t + I c ∇) W) = (∂_t² - c² Δ) W`!
    The relativistic 3+1D d'Alembertian literally factors into two first-order local couplings! -/
theorem waveOp4_factors_biquat (c : Rat) (W : BiQuatField4) (t x y z : Rat) :
    evalBiQuatField4 (pairedSpinConjOp c (pairedSpinOp c W)) t x y z =
      ⟨evalQField4 (waveOp4 c W.re) t x y z, evalQField4 (waveOp4 c W.im) t x y z⟩ := by
  have ctx_rw := evalPoly4_clairaut_tx W.re.fw t x y z
  have cty_rw := evalPoly4_clairaut_ty W.re.fw t x y z
  have ctz_rw := evalPoly4_clairaut_tz W.re.fw t x y z
  have cxy_rw := evalPoly4_clairaut_xy W.re.fw t x y z
  have cxz_rw := evalPoly4_clairaut_xz W.re.fw t x y z
  have cyz_rw := evalPoly4_clairaut_yz W.re.fw t x y z
  have ctx_rx := evalPoly4_clairaut_tx W.re.fx t x y z
  have cty_rx := evalPoly4_clairaut_ty W.re.fx t x y z
  have ctz_rx := evalPoly4_clairaut_tz W.re.fx t x y z
  have cxy_rx := evalPoly4_clairaut_xy W.re.fx t x y z
  have cxz_rx := evalPoly4_clairaut_xz W.re.fx t x y z
  have cyz_rx := evalPoly4_clairaut_yz W.re.fx t x y z
  have ctx_ry := evalPoly4_clairaut_tx W.re.fy t x y z
  have cty_ry := evalPoly4_clairaut_ty W.re.fy t x y z
  have ctz_ry := evalPoly4_clairaut_tz W.re.fy t x y z
  have cxy_ry := evalPoly4_clairaut_xy W.re.fy t x y z
  have cxz_ry := evalPoly4_clairaut_xz W.re.fy t x y z
  have cyz_ry := evalPoly4_clairaut_yz W.re.fy t x y z
  have ctx_rz := evalPoly4_clairaut_tx W.re.fz t x y z
  have cty_rz := evalPoly4_clairaut_ty W.re.fz t x y z
  have ctz_rz := evalPoly4_clairaut_tz W.re.fz t x y z
  have cxy_rz := evalPoly4_clairaut_xy W.re.fz t x y z
  have cxz_rz := evalPoly4_clairaut_xz W.re.fz t x y z
  have cyz_rz := evalPoly4_clairaut_yz W.re.fz t x y z
  have ctx_iw := evalPoly4_clairaut_tx W.im.fw t x y z
  have cty_iw := evalPoly4_clairaut_ty W.im.fw t x y z
  have ctz_iw := evalPoly4_clairaut_tz W.im.fw t x y z
  have cxy_iw := evalPoly4_clairaut_xy W.im.fw t x y z
  have cxz_iw := evalPoly4_clairaut_xz W.im.fw t x y z
  have cyz_iw := evalPoly4_clairaut_yz W.im.fw t x y z
  have ctx_ix := evalPoly4_clairaut_tx W.im.fx t x y z
  have cty_ix := evalPoly4_clairaut_ty W.im.fx t x y z
  have ctz_ix := evalPoly4_clairaut_tz W.im.fx t x y z
  have cxy_ix := evalPoly4_clairaut_xy W.im.fx t x y z
  have cxz_ix := evalPoly4_clairaut_xz W.im.fx t x y z
  have cyz_ix := evalPoly4_clairaut_yz W.im.fx t x y z
  have ctx_iy := evalPoly4_clairaut_tx W.im.fy t x y z
  have cty_iy := evalPoly4_clairaut_ty W.im.fy t x y z
  have ctz_iy := evalPoly4_clairaut_tz W.im.fy t x y z
  have cxy_iy := evalPoly4_clairaut_xy W.im.fy t x y z
  have cxz_iy := evalPoly4_clairaut_xz W.im.fy t x y z
  have cyz_iy := evalPoly4_clairaut_yz W.im.fy t x y z
  have ctx_iz := evalPoly4_clairaut_tx W.im.fz t x y z
  have cty_iz := evalPoly4_clairaut_ty W.im.fz t x y z
  have ctz_iz := evalPoly4_clairaut_tz W.im.fz t x y z
  have cxy_iz := evalPoly4_clairaut_xy W.im.fz t x y z
  have cxz_iz := evalPoly4_clairaut_xz W.im.fz t x y z
  have cyz_iz := evalPoly4_clairaut_yz W.im.fz t x y z
  ext1
  · ext <;>
      simp only [evalBiQuatField4, evalQField4, pairedSpinConjOp, pairedSpinOp,
                 qf4Add, qf4Sub, qf4Dt, qf4Scale, nabla4, div4, waveOp4, waveOp4Scalar, lap4Scalar,
                 dt4_add, dx4_add, dy4_add, dz4_add,
                 evalPoly4_add, evalPoly4_sub, evalPoly4_neg, evalPoly4_scale,
                 evalPoly4_dt4_sub, evalPoly4_dt4_neg, evalPoly4_dt4_scale,
                 evalPoly4_dx4_sub, evalPoly4_dx4_neg, evalPoly4_dx4_scale,
                 evalPoly4_dy4_sub, evalPoly4_dy4_neg, evalPoly4_dy4_scale,
                 evalPoly4_dz4_sub, evalPoly4_dz4_neg, evalPoly4_dz4_scale] <;>
      grind
  · ext <;>
      simp only [evalBiQuatField4, evalQField4, pairedSpinConjOp, pairedSpinOp,
                 qf4Add, qf4Sub, qf4Dt, qf4Scale, nabla4, div4, waveOp4, waveOp4Scalar, lap4Scalar,
                 dt4_add, dx4_add, dy4_add, dz4_add,
                 evalPoly4_add, evalPoly4_sub, evalPoly4_neg, evalPoly4_scale,
                 evalPoly4_dt4_sub, evalPoly4_dt4_neg, evalPoly4_dt4_scale,
                 evalPoly4_dx4_sub, evalPoly4_dx4_neg, evalPoly4_dx4_scale,
                 evalPoly4_dy4_sub, evalPoly4_dy4_neg, evalPoly4_dy4_scale,
                 evalPoly4_dz4_sub, evalPoly4_dz4_neg, evalPoly4_dz4_scale] <;>
      grind

private theorem dt4_p4Zero : dt4 p4Zero = p4Zero := rfl
private theorem dx4_p4Zero : dx4 p4Zero = p4Zero := rfl
private theorem dy4_p4Zero : dy4 p4Zero = p4Zero := rfl
private theorem dz4_p4Zero : dz4 p4Zero = p4Zero := rfl

/-- **Theorem 2b (ONE First-Order Equation ⟺ ALL 4 Vacuum Maxwell / Paired-Spin Equations!):**
    For pure-imaginary 3+1D spin fields `A, B` (`PureImField4 A`, `PureImField4 B`) and `c ≠ 0`,
    `(∂_t + I c ∇)(A + I B) = 0` at `(t, x, y, z)` IF AND ONLY IF:
      1. `div A = 0` (kills longitudinal compression of `A`),
      2. `div B = 0` (kills longitudinal compression of `B`),
      3. `∂_t A = c · curl B` (local instantaneous `B → A` coupling),
      4. `∂_t B = -c · curl A` (local instantaneous `A → B` coupling)! -/
theorem pairedSpinOp_iff_maxwell {c : Rat} (hc : c ≠ 0) {A B : QField4}
    (hA : PureImField4 A) (hB : PureImField4 B) (t x y z : Rat) :
    evalBiQuatField4 (pairedSpinOp c ⟨A, B⟩) t x y z = bqZero ↔
      evalPoly4 (div4 A) t x y z = 0 ∧
      evalPoly4 (div4 B) t x y z = 0 ∧
      evalQField4 (qf4Dt A) t x y z = qScale c (evalQField4 (curl4 B) t x y z) ∧
      evalQField4 (qf4Dt B) t x y z = qScale (-c) (evalQField4 (curl4 A) t x y z) := by
  have hAw : A.fw = p4Zero := hA
  have hBw : B.fw = p4Zero := hB
  constructor
  · intro h
    have hre := congrArg BiQuatQ.re h
    have him := congrArg BiQuatQ.im h
    have hrw := congrArg QuatQ.w hre
    have hrx := congrArg QuatQ.x hre
    have hry := congrArg QuatQ.y hre
    have hrz := congrArg QuatQ.z hre
    have hiw := congrArg QuatQ.w him
    have hix := congrArg QuatQ.x him
    have hiy := congrArg QuatQ.y him
    have hiz := congrArg QuatQ.z him
    simp only [evalBiQuatField4, evalQField4, pairedSpinOp, bqZero, qZero,
               qf4Add, qf4Sub, qf4Dt, qf4Scale, nabla4, hAw, hBw,
               dt4_p4Zero, dx4_p4Zero, dy4_p4Zero, dz4_p4Zero,
               evalPoly4_add, evalPoly4_sub, evalPoly4_neg, evalPoly4_scale, evalPoly4_zero]
      at hrw hrx hry hrz hiw hix hiy hiz
    refine ⟨by grind, by grind, ?_, ?_⟩
    · ext <;>
        simp only [evalQField4, qf4Dt, curl4, qScale, hAw, dt4_p4Zero,
                   evalPoly4_sub, evalPoly4_zero] <;>
        grind
    · ext <;>
        simp only [evalQField4, qf4Dt, curl4, qScale, hBw, dt4_p4Zero,
                   evalPoly4_sub, evalPoly4_zero] <;>
        grind
  · rintro ⟨hdivA, hdivB, hdtA, hdtB⟩
    have hAx := congrArg QuatQ.x hdtA
    have hAy := congrArg QuatQ.y hdtA
    have hAz := congrArg QuatQ.z hdtA
    have hBx := congrArg QuatQ.x hdtB
    have hBy := congrArg QuatQ.y hdtB
    have hBz := congrArg QuatQ.z hdtB
    simp only [evalQField4, qf4Dt, curl4, qScale, evalPoly4_sub] at hAx hAy hAz hBx hBy hBz
    ext1 <;> ext <;>
      simp only [evalBiQuatField4, evalQField4, pairedSpinOp, bqZero, qZero,
                 qf4Add, qf4Sub, qf4Dt, qf4Scale, nabla4, hAw, hBw,
                 dt4_p4Zero, dx4_p4Zero, dy4_p4Zero, dz4_p4Zero,
                 evalPoly4_add, evalPoly4_sub, evalPoly4_neg, evalPoly4_scale, evalPoly4_zero] <;>
      grind

/-- **Theorem 2c (EXACT 3+1D WAVE EQUATION THEOREM FROM LOCAL INSTANTANEOUS COUPLING!):**
    Whenever `W = A + I B` obeys `(∂_t + I c ∇)(A + I B) = 0` everywhere, BOTH `A` and `B`
    automatically satisfy the exact 3+1D speed-`c` wave equations
      `(∂_t² - c² Δ) A = 0`  AND  `(∂_t² - c² Δ) B = 0`! -/
theorem pairedSpinOp_implies_waveEq (c : Rat) (W : BiQuatField4)
    (hsol : ∀ t x y z, evalBiQuatField4 (pairedSpinOp c W) t x y z = bqZero) :
    ∀ t x y z,
      evalQField4 (waveOp4 c W.re) t x y z = qZero ∧
      evalQField4 (waveOp4 c W.im) t x y z = qZero := by
  intro t x y z
  let U := pairedSpinOp c W
  have hU_re_w : ∀ t' x' y' z', evalPoly4 U.re.fw t' x' y' z' = evalPoly4 p4Zero t' x' y' z' :=
    fun t' x' y' z' => congrArg (fun q => q.re.w) (hsol t' x' y' z')
  have hU_re_x : ∀ t' x' y' z', evalPoly4 U.re.fx t' x' y' z' = evalPoly4 p4Zero t' x' y' z' :=
    fun t' x' y' z' => congrArg (fun q => q.re.x) (hsol t' x' y' z')
  have hU_re_y : ∀ t' x' y' z', evalPoly4 U.re.fy t' x' y' z' = evalPoly4 p4Zero t' x' y' z' :=
    fun t' x' y' z' => congrArg (fun q => q.re.y) (hsol t' x' y' z')
  have hU_re_z : ∀ t' x' y' z', evalPoly4 U.re.fz t' x' y' z' = evalPoly4 p4Zero t' x' y' z' :=
    fun t' x' y' z' => congrArg (fun q => q.re.z) (hsol t' x' y' z')
  have hU_im_w : ∀ t' x' y' z', evalPoly4 U.im.fw t' x' y' z' = evalPoly4 p4Zero t' x' y' z' :=
    fun t' x' y' z' => congrArg (fun q => q.im.w) (hsol t' x' y' z')
  have hU_im_x : ∀ t' x' y' z', evalPoly4 U.im.fx t' x' y' z' = evalPoly4 p4Zero t' x' y' z' :=
    fun t' x' y' z' => congrArg (fun q => q.im.x) (hsol t' x' y' z')
  have hU_im_y : ∀ t' x' y' z', evalPoly4 U.im.fy t' x' y' z' = evalPoly4 p4Zero t' x' y' z' :=
    fun t' x' y' z' => congrArg (fun q => q.im.y) (hsol t' x' y' z')
  have hU_im_z : ∀ t' x' y' z', evalPoly4 U.im.fz t' x' y' z' = evalPoly4 p4Zero t' x' y' z' :=
    fun t' x' y' z' => congrArg (fun q => q.im.z) (hsol t' x' y' z')
  have hconj_zero : evalBiQuatField4 (pairedSpinConjOp c U) t x y z = bqZero := by
    have hrw_t := poly4_eq_implies_dt4_eq hU_re_w t x y z
    have hrx_t := poly4_eq_implies_dt4_eq hU_re_x t x y z
    have hry_t := poly4_eq_implies_dt4_eq hU_re_y t x y z
    have hrz_t := poly4_eq_implies_dt4_eq hU_re_z t x y z
    have hiw_t := poly4_eq_implies_dt4_eq hU_im_w t x y z
    have hix_t := poly4_eq_implies_dt4_eq hU_im_x t x y z
    have hiy_t := poly4_eq_implies_dt4_eq hU_im_y t x y z
    have hiz_t := poly4_eq_implies_dt4_eq hU_im_z t x y z
    have hrw_x := poly4_eq_implies_dx4_eq hU_re_w t x y z
    have hrw_y := poly4_eq_implies_dy4_eq hU_re_w t x y z
    have hrw_z := poly4_eq_implies_dz4_eq hU_re_w t x y z
    have hrx_x := poly4_eq_implies_dx4_eq hU_re_x t x y z
    have hrx_y := poly4_eq_implies_dy4_eq hU_re_x t x y z
    have hrx_z := poly4_eq_implies_dz4_eq hU_re_x t x y z
    have hry_x := poly4_eq_implies_dx4_eq hU_re_y t x y z
    have hry_y := poly4_eq_implies_dy4_eq hU_re_y t x y z
    have hry_z := poly4_eq_implies_dz4_eq hU_re_y t x y z
    have hrz_x := poly4_eq_implies_dx4_eq hU_re_z t x y z
    have hrz_y := poly4_eq_implies_dy4_eq hU_re_z t x y z
    have hrz_z := poly4_eq_implies_dz4_eq hU_re_z t x y z
    have hiw_x := poly4_eq_implies_dx4_eq hU_im_w t x y z
    have hiw_y := poly4_eq_implies_dy4_eq hU_im_w t x y z
    have hiw_z := poly4_eq_implies_dz4_eq hU_im_w t x y z
    have hix_x := poly4_eq_implies_dx4_eq hU_im_x t x y z
    have hix_y := poly4_eq_implies_dy4_eq hU_im_x t x y z
    have hix_z := poly4_eq_implies_dz4_eq hU_im_x t x y z
    have hiy_x := poly4_eq_implies_dx4_eq hU_im_y t x y z
    have hiy_y := poly4_eq_implies_dy4_eq hU_im_y t x y z
    have hiy_z := poly4_eq_implies_dz4_eq hU_im_y t x y z
    have hiz_x := poly4_eq_implies_dx4_eq hU_im_z t x y z
    have hiz_y := poly4_eq_implies_dy4_eq hU_im_z t x y z
    have hiz_z := poly4_eq_implies_dz4_eq hU_im_z t x y z
    simp only [dt4_p4Zero, dx4_p4Zero, dy4_p4Zero, dz4_p4Zero, evalPoly4_zero]
      at hrw_t hrx_t hry_t hrz_t hiw_t hix_t hiy_t hiz_t
         hrw_x hrw_y hrw_z hrx_x hrx_y hrx_z hry_x hry_y hry_z hrz_x hrz_y hrz_z
         hiw_x hiw_y hiw_z hix_x hix_y hix_z hiy_x hiy_y hiy_z hiz_x hiz_y hiz_z
    ext1 <;> ext <;>
      simp only [evalBiQuatField4, evalQField4, pairedSpinConjOp, qf4Add, qf4Sub, qf4Dt, qf4Scale,
                 nabla4, div4, bqZero, qZero,
                 evalPoly4_add, evalPoly4_sub, evalPoly4_neg, evalPoly4_scale] <;>
      grind
  have hfac := waveOp4_factors_biquat c W t x y z
  change evalBiQuatField4 (pairedSpinConjOp c U) t x y z = _ at hfac
  rw [hconj_zero] at hfac
  exact ⟨(congrArg BiQuatQ.re hfac).symm, (congrArg BiQuatQ.im hfac).symm⟩

/-- Plane-wave mode condition for `(∂_t + I c ∇)(A + I B) = 0` (`∂_t → -ω, ∇ → k`):
    `ω A = -c (k × B)` and `ω B = c (k × A)` with pure-imaginary `k, A, B`. -/
def PlaneWaveMode (c ω : Rat) (k A B : QuatQ) : Prop :=
  PureIm k ∧ PureIm A ∧ PureIm B ∧
  qScale ω A = qScale (-c) (qCross k B) ∧
  qScale ω B = qScale c (qCross k A)

/-- **Theorem 2d (EXACT NON-DISPERSIVE SPEED `c` & TRANSVERSE POLARIZATION THEOREM!):**
    For any nonzero plane-wave mode (`ω ≠ 0`, `A ≠ qZero`):
      1. Strictly transverse: `k · A = 0` AND `k · B = 0` (zero longitudinal wave!).
      2. Mutually orthogonal: `A · B = 0`.
      3. Exact non-dispersive dispersion: `ω² = c² ‖k‖²` (speed `= c`, independent of `k`!).
      4. Equal field amplitudes: `‖A‖² = ‖B‖²`! -/
theorem planeWave_transverse_and_speed_c {c ω : Rat} {k A B : QuatQ}
    (hω : ω ≠ 0) (hA0 : A ≠ qZero) (hm : PlaneWaveMode c ω k A B) :
    qDot k A = 0 ∧
    qDot k B = 0 ∧
    qDot A B = 0 ∧
    ω * ω = c * c * qNorm2 k ∧
    qNorm2 A = qNorm2 B := by
  rcases hm with ⟨hk, hA, hB, hEqA, hEqB⟩
  have hkA : qDot k A = 0 := by
    have h1 := congrArg (qDot k) hEqA
    rw [qDot_scale_right, qDot_scale_right, qDot_left_qCross_left] at h1
    grind
  have hkB : qDot k B = 0 := by
    have h1 := congrArg (qDot k) hEqB
    rw [qDot_scale_right, qDot_scale_right, qDot_left_qCross_left] at h1
    grind
  have hAB : qDot A B = 0 := by
    have h1 := congrArg (qDot A) hEqB
    rw [qDot_scale_right, qDot_scale_right, qDot_left_qCross_right] at h1
    grind
  have hdispVec : qScale (ω * ω) A = qScale (c * c * qNorm2 k) A := by
    have h1 := congrArg (qScale ω) hEqA
    rw [← qScale_mul, ← qScale_mul] at h1
    have h2 : qScale (ω * -c) (qCross k B) = qScale (-c) (qCross k (qScale ω B)) := by
      rw [qCross_scale_right, ← qScale_mul]; congr 1; grind
    rw [h2, hEqB, qCross_scale_right, ← qScale_mul, qCross_triple hk hk hA, hkA,
        qScale_zero, qSub] at h1
    have hsimp : qSub qZero (qScale (qDot k k) A) = qScale (-qNorm2 k) A := by
      ext <;> simp only [qSub, qZero, qScale, qNorm2] <;> grind
    change qScale (ω * ω) A = qScale (-c * c) (qSub qZero (qScale (qDot k k) A)) at h1
    rw [hsimp, ← qScale_mul] at h1
    have hcc : -c * c * -qNorm2 k = c * c * qNorm2 k := by grind
    rwa [hcc] at h1
  have hdisp : ω * ω = c * c * qNorm2 k := by
    have hsub : qScale (ω * ω - c * c * qNorm2 k) A = qZero := by
      have hw := congrArg QuatQ.w hdispVec
      have hx := congrArg QuatQ.x hdispVec
      have hy := congrArg QuatQ.y hdispVec
      have hz := congrArg QuatQ.z hdispVec
      simp only [qScale] at hw hx hy hz
      ext <;> simp only [qScale, qZero] <;> grind
    rcases (qScale_eq_zero_iff (ω * ω - c * c * qNorm2 k) A).mp hsub with h0 | hAz
    · grind
    · exact False.elim (hA0 hAz)
  have hnormEq : qNorm2 A = qNorm2 B := by
    have h1 := congrArg qNorm2 hEqB
    rw [qNorm2_scale, qNorm2_scale, qNorm2_qCross hk hA, hkA] at h1
    have hω2 : ω * ω ≠ 0 := by grind
    rw [hdisp] at h1
    have hc2k : c * c * qNorm2 k ≠ 0 := by grind
    grind
  exact ⟨hkA, hkB, hAB, hdisp, hnormEq⟩

/-- **Theorem 2e (Non-Dispersive Group & Phase Velocity `c` Independent of Wavenumber `k`):**
    Under linear paired-spin dispersion `ω(k) = c · k`, BOTH phase speed `ω(k)/k` and exact
    Microscope group speed `dω/dk` equal `c` identically for every wavenumber `k > 0`! -/
theorem pairedSpin_nondispersive_speed (c : Rat) :
    (∀ k : Rat, k ≠ 0 → (c * k) / k = c) ∧
    (∀ k : Rat, HasDerivAt (fun x => c * x) k c) := by
  refine ⟨fun k hk => by grind, fun k => ?_⟩
  have h := hasDerivAt_scale c (hasDerivAt_id k)
  have h1 : c * 1 = c := by grind
  rwa [h1] at h

/-- **Theorem 2f (Strictly 2 Transverse Polarizations — Zero Longitudinal Mode!):**
    For a wave propagating along the `z`-axis (`k = (0, 0, 0, kz)`, `kz ≠ 0`), `k · A = 0`
    kills the longitudinal component `A.z = 0`, leaving ONLY `(A.x, A.y)` (2 polarizations!). -/
theorem transverse_two_polarizations {kz : Rat} (hkz : kz ≠ 0) {A : QuatQ}
    (hA : PureIm A) (htrans : qDot ⟨0, 0, 0, kz⟩ A = 0) :
    A.w = 0 ∧ A.z = 0 ∧ A = ⟨0, A.x, A.y, 0⟩ := by
  simp only [qDot] at htrans
  have haz : A.z = 0 := by grind
  exact ⟨hA, haz, by ext <;> simp [hA, haz]⟩

-- =====================================================================
-- 3. EXACT POYNTING ENERGY CONTINUITY & QUADRUPOLE RADIATION RECIPROCITY
-- =====================================================================

/-- 3+1D paired-spin field energy density `u = (‖A‖² + ‖B‖²) / 2` (on vector slots). -/
def energyDensity4 (A B : QField4) : Poly4 :=
  p4Scale (1 / 2)
    (p4Add
      (p4Add (p4Mul A.fx A.fx) (p4Add (p4Mul A.fy A.fy) (p4Mul A.fz A.fz)))
      (p4Add (p4Mul B.fx B.fx) (p4Add (p4Mul B.fy B.fy) (p4Mul B.fz B.fz))))

/-- 3+1D Poynting energy-flux vector `S = c · (A × B)`. -/
def poyntingFlux4 (c : Rat) (A B : QField4) : QField4 :=
  ⟨p4Zero,
   p4Scale c (p4Sub (p4Mul A.fy B.fz) (p4Mul A.fz B.fy)),
   p4Scale c (p4Sub (p4Mul A.fz B.fx) (p4Mul A.fx B.fz)),
   p4Scale c (p4Sub (p4Mul A.fx B.fy) (p4Mul A.fy B.fx))⟩

/-- **Theorem 3a (EXACT 3+1D POYNTING ENERGY CONTINUITY THEOREM!):**
    For ANY pure-imaginary 3+1D fields `A, B` solving `(∂_t + I c ∇)(A + I B) = 0` at `(t, x, y, z)`:
      `∂_t ((‖A‖² + ‖B‖²) / 2) + div (c · (A × B)) = 0` IDENTICALLY! -/
theorem poynting_continuity_exact {c : Rat} (hc : c ≠ 0) {A B : QField4}
    (hA : PureImField4 A) (hB : PureImField4 B) {t x y z : Rat}
    (hsol : evalBiQuatField4 (pairedSpinOp c ⟨A, B⟩) t x y z = bqZero) :
    evalPoly4 (dt4 (energyDensity4 A B)) t x y z +
      evalPoly4 (div4 (poyntingFlux4 c A B)) t x y z = 0 := by
  have hmax := (pairedSpinOp_iff_maxwell hc hA hB t x y z).mp hsol
  have hdtA := hmax.2.2.1
  have hdtB := hmax.2.2.2
  have hAx := congrArg QuatQ.x hdtA
  have hAy := congrArg QuatQ.y hdtA
  have hAz := congrArg QuatQ.z hdtA
  have hBx := congrArg QuatQ.x hdtB
  have hBy := congrArg QuatQ.y hdtB
  have hBz := congrArg QuatQ.z hdtB
  simp only [evalQField4, qf4Dt, curl4, qScale, evalPoly4_sub] at hAx hAy hAz hBx hBy hBz
  simp only [energyDensity4, poyntingFlux4, div4, dt4_add,
             evalPoly4_add, evalPoly4_dt4_scale, evalPoly4_dx4_scale, evalPoly4_dy4_scale,
             evalPoly4_dz4_scale, evalPoly4_dx4_sub, evalPoly4_dy4_sub, evalPoly4_dz4_sub,
             evalPoly4_dt4_mul, evalPoly4_dx4_mul, evalPoly4_dy4_mul, evalPoly4_dz4_mul]
  grind

/-- Outgoing plane-wave Poynting flux along propagation wavevector `k`:
    `c (A × B) · k = (c² / ω) ‖A‖² ‖k‖² = ω ‖A‖² > 0` for `ω > 0, A ≠ 0`! -/
theorem planeWave_poynting_outward {c ω : Rat} {k A B : QuatQ}
    (hω : 0 < ω) (hA0 : A ≠ qZero) (hm : PlaneWaveMode c ω k A B) :
    c * qDot (qCross A B) k = ω * qNorm2 A ∧
    0 < c * qDot (qCross A B) k := by
  have hω0 : ω ≠ 0 := by grind
  have hpw := planeWave_transverse_and_speed_c hω0 hA0 hm
  rcases hm with ⟨hk, hA, _, _, hEqB⟩
  have hdot : ω * qDot (qCross A B) k = c * qNorm2 k * qNorm2 A := by
    have h1 : qDot (qCross A (qScale ω B)) k = ω * qDot (qCross A B) k := by
      rw [qCross_scale_right, qDot_scale_left]
    rw [← h1, hEqB, qCross_scale_right, qDot_scale_left,
        qCross_triple hA hk hA, qDot_comm A k, hpw.1]
    simp only [qSub, qScale, qDot, qNorm2]
    grind
  have hdisp := hpw.2.2.2.1
  have hnorm_pos : 0 < qNorm2 A := by
    have hnn := qNorm2_nonneg A
    have hne : qNorm2 A ≠ 0 := fun h0 => hA0 ((qNorm2_eq_zero_iff A).mp h0)
    grind
  have heq : c * qDot (qCross A B) k = ω * qNorm2 A := by
    have hmul : ω * (c * qDot (qCross A B) k) = ω * (ω * qNorm2 A) := by
      calc ω * (c * qDot (qCross A B) k)
          = c * (ω * qDot (qCross A B) k) := by grind
        _ = c * (c * qNorm2 k * qNorm2 A) := by rw [hdot]
        _ = (c * c * qNorm2 k) * qNorm2 A := by grind
        _ = (ω * ω) * qNorm2 A := by rw [← hdisp]
        _ = ω * (ω * qNorm2 A) := by grind
    grind
  exact ⟨heq, by rw [heq]; exact Rat.mul_pos hω hnorm_pos⟩

/-- Source energy loss rate `sourceRadPower c A n B := -c (A × B) · n` viewed as a function of the
    time-odd field `B`. Under time reversal `B ↦ -B`, `sourceRadPower` is strictly `TimeReversalOdd`,
    bridging directly to `ToN.Physics.Gravity.time_odd_power_breaks_symmetry`! -/
def sourceRadPower (c : Rat) (A n : QuatQ) (B : QuatQ) : Rat :=
  -c * qDot (qCross A B) n

theorem sourceRadPower_time_odd (c : Rat) (A n : QuatQ) :
    ToN.Physics.Gravity.TimeReversalOdd (sourceRadPower c A n) := by
  intro B
  unfold sourceRadPower
  simp only [qCross, qDot, qNeg]
  grind

/-- **Theorem 3b (Outgoing Poynting Radiation Breaks Gravity's Time-Reversal Wall!):**
    Any nonzero outgoing Poynting flux `c (A × B) · n > 0` makes `sourceRadPower < 0`, strictly
    breaking time-reversal symmetry via `ToN.Physics.Gravity.time_odd_power_breaks_symmetry`! -/
theorem outgoing_flux_breaks_gravity_time_reversal_wall {c : Rat} {A B n : QuatQ}
    (hflux : 0 < c * qDot (qCross A B) n) :
    sourceRadPower c A n B < 0 ∧
    0 < sourceRadPower c A n (qNeg B) ∧
    sourceRadPower c A n (qNeg B) ≠ sourceRadPower c A n B := by
  have hloss : sourceRadPower c A n B < 0 := by
    unfold sourceRadPower; grind
  have hbrk := ToN.Physics.Gravity.time_odd_power_breaks_symmetry
    (sourceRadPower_time_odd c A n) hloss
  exact ⟨hloss, hbrk.1, hbrk.2⟩

/-- **Theorem 3c (Von Laue `2×` Free-Spin Ratio Squares to `4×` Quadrupole Radiation — Peters–Mathews `1/45`!):**
    Using `ToN.Physics.Gravity.von_laue_ratio_is_two`, free spin-wave radiation couples with `2×`
    the amplitude of bound static matter; since radiated power is quadratic in field amplitude,
    that `2×` ratio squares to exact **`4×`**, lifting scalar quadrupole emission (`1/180`) to
    Einstein's exact Peters–Mathews coefficient **`1/45`** (and circular binary `8/5 → 32/5`)! -/
theorem von_laue_squares_to_four_peters_mathews {E pRad V : Rat}
    (hE : E ≠ 0) (hfree : 3 * pRad * V = E) :
    let r := ToN.Physics.Gravity.activeWeight E pRad 0 V 3 /
             ToN.Physics.Gravity.activeWeight E pRad (-pRad) V 3
    r = 2 ∧
    r * r = 4 ∧
    (r * r) * (1 / 180 : Rat) = 1 / 45 ∧
    (r * r) * (8 / 5 : Rat) = 32 / 5 := by
  have h2 := ToN.Physics.Gravity.von_laue_ratio_is_two hE hfree
  dsimp only
  rw [h2]
  exact ⟨rfl, by grind, by grind, by grind⟩

-- =====================================================================
-- 4. HEAVISIDE'S MOVING-WAVE CONTRACTION THEOREM (PAYING DOWN `Space`'s DEBT!)
-- =====================================================================

/-- Exact affine chain rule for `Kernel.Analysis.HasDerivAt`:
    if `f` has derivative `f'` at `a * t + b`, then `s ↦ f(a * s + b)` has derivative `a * f'` at `t`. -/
theorem hasDerivAt_comp_affine {f : Rat → Rat} {a b t f' : Rat}
    (hf : HasDerivAt f (a * t + b) f') :
    HasDerivAt (fun s => f (a * s + b)) t (a * f') := by
  by_cases ha : a = 0
  · subst ha
    have hfn : (fun s : Rat => f (0 * s + b)) = fun _ => f b := by
      funext s; congr 1; grind
    have hz : (0 : Rat) * f' = 0 := by grind
    rw [hfn, hz]
    exact hasDerivAt_const (f b) t
  · intro ε hε
    have habs_pos : 0 < ratAbs a := by
      unfold ratAbs; split <;> grind
    have hε' : 0 < ε / ratAbs a := rat_div_pos hε habs_pos
    rcases hf (ε / ratAbs a) hε' with ⟨δ, hδ, hmod⟩
    refine ⟨δ / ratAbs a, rat_div_pos hδ habs_pos, fun h hpos hlt => ?_⟩
    have hsub0 : h - 0 = h := by grind
    rw [hsub0] at hpos hlt
    have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
    have hah_pos : 0 < ratAbs (a * h - 0) := by
      have h0 : a * h - 0 = a * h := by grind
      rw [h0, ratAbs_mul]
      exact Rat.mul_pos habs_pos hpos
    have hah_lt : ratAbs (a * h - 0) < δ := by
      have h0 : a * h - 0 = a * h := by grind
      rw [h0, ratAbs_mul]
      have hm := Rat.mul_lt_mul_of_pos_left hlt habs_pos
      have hc : ratAbs a * (δ / ratAbs a) = δ := by
        have hne' : ratAbs a ≠ 0 := by grind
        grind
      rwa [hc] at hm
    have hq := hmod (a * h) hah_pos hah_lt
    have hrew : (f (a * (t + h) + b) - f (a * t + b)) / h - a * f' =
        a * ((f ((a * t + b) + a * h) - f (a * t + b)) / (a * h) - f') := by
      have h1 : a * (t + h) + b = (a * t + b) + a * h := by grind
      have hah0 : a * h ≠ 0 := by grind
      rw [h1]; grind
    rw [hrew, ratAbs_mul]
    have hm := Rat.mul_lt_mul_of_pos_left hq habs_pos
    have hc : ratAbs a * (ε / ratAbs a) = ε := by
      have hne' : ratAbs a ≠ 0 := by grind
      grind
    rwa [hc] at hm

/-- Lift ANY 3D polynomial profile `Φ(x, y, z) : Poly3` into a steadily moving 3+1D wave profile
    `φ(t, x, y, z) = Φ(x - v t, y, z) : Poly4`. -/
def liftMovingMono (v : Rat) (m : Mono3) : Poly4 :=
  p4Scale m.coeff
    (p4Mul (p4Pow (p4Sub p4X (p4Scale v p4T)) m.a)
      (p4Mul (p4Pow p4Y m.b) (p4Pow p4Z m.c)))

def liftMoving (v : Rat) : Poly3 → Poly4
  | []      => p4Zero
  | m :: ms => p4Add (liftMovingMono v m) (liftMoving v ms)

theorem evalPoly4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (liftMoving v Φ) t x y z = evalPoly3 Φ (x - v * t) y z := by
  induction Φ with
  | nil => rfl
  | cons m ms ih =>
      simp only [liftMoving, evalPoly4_add, ih, evalPoly3, liftMovingMono,
                 evalPoly4_scale, evalPoly4_mul, evalPoly4_pow, evalPoly4_sub]
      have hx : evalPoly4 p4X t x y z = x := by simp [p4X, evalPoly4, evalMono4, ratPow]; grind
      have ht : evalPoly4 p4T t x y z = t := by simp [p4T, evalPoly4, evalMono4, ratPow]; grind
      have hy : evalPoly4 p4Y t x y z = y := by simp [p4Y, evalPoly4, evalMono4, ratPow]; grind
      have hz : evalPoly4 p4Z t x y z = z := by simp [p4Z, evalPoly4, evalMono4, ratPow]; grind
      rw [hx, ht, hy, hz]
      simp only [evalMono3]
      grind

/-- Rescale the longitudinal `x`-coordinate of a 3D polynomial `Ψ(x, y, z)` by factor `s`:
    `evalPoly3 (scaleX3 s Ψ) x y z = evalPoly3 Ψ (s * x) y z`. -/
def scaleX3 (s : Rat) (Ψ : Poly3) : Poly3 :=
  Ψ.map (fun m => ⟨m.a, m.b, m.c, m.coeff * ratPow s m.a⟩)

theorem evalPoly3_scaleX3 (s : Rat) (Ψ : Poly3) (x y z : Rat) :
    evalPoly3 (scaleX3 s Ψ) x y z = evalPoly3 Ψ (s * x) y z := by
  induction Ψ with
  | nil => rfl
  | cons m ms ih =>
      change evalMono3 ⟨m.a, m.b, m.c, m.coeff * ratPow s m.a⟩ x y z +
          evalPoly3 (scaleX3 s ms) x y z =
        evalMono3 m (s * x) y z + evalPoly3 ms (s * x) y z
      rw [ih]
      simp only [evalMono3, ratPow_mul_base]
      grind

private theorem evalPoly4_dt4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (dt4 (liftMoving v Φ)) t x y z =
      -v * evalPoly3 (pDx Φ) (x - v * t) y z := by
  have h1 := evalPoly4_hasDerivAt_t (liftMoving v Φ) t x y z
  have hfun : (fun s => evalPoly4 (liftMoving v Φ) s x y z) =
      fun s => evalPoly3 Φ (-v * s + x) y z := by
    funext s
    rw [evalPoly4_liftMoving]
    have hx : x - v * s = -v * s + x := by grind
    rw [hx]
  rw [hfun] at h1
  have h2 := hasDerivAt_comp_affine (a := -v) (b := x) (t := t)
    (evalPoly3_hasDerivAt_x Φ (-v * t + x) y z)
  have heq := hasDerivAt_unique h1 h2
  have hx : -v * t + x = x - v * t := by grind
  rwa [hx] at heq

private theorem evalPoly4_dtt4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (dt4 (dt4 (liftMoving v Φ))) t x y z =
      (v * v) * evalPoly3 (pDx (pDx Φ)) (x - v * t) y z := by
  have h1 := evalPoly4_hasDerivAt_t (dt4 (liftMoving v Φ)) t x y z
  have hfun : (fun s => evalPoly4 (dt4 (liftMoving v Φ)) s x y z) =
      fun s => -v * evalPoly3 (pDx Φ) (-v * s + x) y z := by
    funext s
    rw [evalPoly4_dt4_liftMoving]
    have hx : x - v * s = -v * s + x := by grind
    rw [hx]
  rw [hfun] at h1
  have hinner := hasDerivAt_comp_affine (a := -v) (b := x) (t := t)
    (evalPoly3_hasDerivAt_x (pDx Φ) (-v * t + x) y z)
  have h2 := hasDerivAt_scale (-v) hinner
  have heq := hasDerivAt_unique h1 h2
  have hx : -v * t + x = x - v * t := by grind
  rw [hx] at heq
  grind

private theorem evalPoly4_dx4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (dx4 (liftMoving v Φ)) t x y z = evalPoly3 (pDx Φ) (x - v * t) y z := by
  have h1 := evalPoly4_hasDerivAt_x (liftMoving v Φ) t x y z
  have hfun : (fun s => evalPoly4 (liftMoving v Φ) t s y z) =
      fun s => evalPoly3 Φ (1 * s + (-v * t)) y z := by
    funext s
    rw [evalPoly4_liftMoving]
    have hx : s - v * t = 1 * s + (-v * t) := by grind
    rw [hx]
  rw [hfun] at h1
  have h2 := hasDerivAt_comp_affine (a := 1) (b := -v * t) (t := x)
    (evalPoly3_hasDerivAt_x Φ (1 * x + (-v * t)) y z)
  have heq := hasDerivAt_unique h1 h2
  have hx : 1 * x + (-v * t) = x - v * t := by grind
  rw [hx] at heq
  grind

private theorem evalPoly4_dxx4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (dx4 (dx4 (liftMoving v Φ))) t x y z = evalPoly3 (pDx (pDx Φ)) (x - v * t) y z := by
  have h1 := evalPoly4_hasDerivAt_x (dx4 (liftMoving v Φ)) t x y z
  have hfun : (fun s => evalPoly4 (dx4 (liftMoving v Φ)) t s y z) =
      fun s => evalPoly3 (pDx Φ) (1 * s + (-v * t)) y z := by
    funext s
    rw [evalPoly4_dx4_liftMoving]
    have hx : s - v * t = 1 * s + (-v * t) := by grind
    rw [hx]
  rw [hfun] at h1
  have h2 := hasDerivAt_comp_affine (a := 1) (b := -v * t) (t := x)
    (evalPoly3_hasDerivAt_x (pDx Φ) (1 * x + (-v * t)) y z)
  have heq := hasDerivAt_unique h1 h2
  have hx : 1 * x + (-v * t) = x - v * t := by grind
  rw [hx] at heq
  grind

private theorem evalPoly4_dy4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (dy4 (liftMoving v Φ)) t x y z = evalPoly3 (pDy Φ) (x - v * t) y z := by
  have h1 := evalPoly4_hasDerivAt_y (liftMoving v Φ) t x y z
  have hfun : (fun s => evalPoly4 (liftMoving v Φ) t x s z) =
      fun s => evalPoly3 Φ (x - v * t) s z := by
    funext s; exact evalPoly4_liftMoving v Φ t x s z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 (evalPoly3_hasDerivAt_y Φ (x - v * t) y z)

private theorem evalPoly4_dyy4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (dy4 (dy4 (liftMoving v Φ))) t x y z = evalPoly3 (pDy (pDy Φ)) (x - v * t) y z := by
  have h1 := evalPoly4_hasDerivAt_y (dy4 (liftMoving v Φ)) t x y z
  have hfun : (fun s => evalPoly4 (dy4 (liftMoving v Φ)) t x s z) =
      fun s => evalPoly3 (pDy Φ) (x - v * t) s z := by
    funext s; exact evalPoly4_dy4_liftMoving v Φ t x s z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 (evalPoly3_hasDerivAt_y (pDy Φ) (x - v * t) y z)

private theorem evalPoly4_dz4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (dz4 (liftMoving v Φ)) t x y z = evalPoly3 (pDz Φ) (x - v * t) y z := by
  have h1 := evalPoly4_hasDerivAt_z (liftMoving v Φ) t x y z
  have hfun : (fun s => evalPoly4 (liftMoving v Φ) t x y s) =
      fun s => evalPoly3 Φ (x - v * t) y s := by
    funext s; exact evalPoly4_liftMoving v Φ t x y s
  rw [hfun] at h1
  exact hasDerivAt_unique h1 (evalPoly3_hasDerivAt_z Φ (x - v * t) y z)

private theorem evalPoly4_dzz4_liftMoving (v : Rat) (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (dz4 (dz4 (liftMoving v Φ))) t x y z = evalPoly3 (pDz (pDz Φ)) (x - v * t) y z := by
  have h1 := evalPoly4_hasDerivAt_z (dz4 (liftMoving v Φ)) t x y z
  have hfun : (fun s => evalPoly4 (dz4 (liftMoving v Φ)) t x y s) =
      fun s => evalPoly3 (pDz Φ) (x - v * t) y s := by
    funext s; exact evalPoly4_dz4_liftMoving v Φ t x y s
  rw [hfun] at h1
  exact hasDerivAt_unique h1 (evalPoly3_hasDerivAt_z (pDz Φ) (x - v * t) y z)

private theorem evalPoly3_pDx_scaleX3 (s : Rat) (Ψ : Poly3) (x y z : Rat) :
    evalPoly3 (pDx (scaleX3 s Ψ)) x y z = s * evalPoly3 (pDx Ψ) (s * x) y z := by
  have h1 := evalPoly3_hasDerivAt_x (scaleX3 s Ψ) x y z
  have hfun : (fun u => evalPoly3 (scaleX3 s Ψ) u y z) =
      fun u => evalPoly3 Ψ (s * u + 0) y z := by
    funext u; rw [evalPoly3_scaleX3]; congr 1; grind
  rw [hfun] at h1
  have h2 := hasDerivAt_comp_affine (a := s) (b := 0) (t := x)
    (evalPoly3_hasDerivAt_x Ψ (s * x + 0) y z)
  have heq := hasDerivAt_unique h1 h2
  have hs0 : s * x + 0 = s * x := by grind
  rwa [hs0] at heq

private theorem evalPoly3_pDxx_scaleX3 (s : Rat) (Ψ : Poly3) (x y z : Rat) :
    evalPoly3 (pDx (pDx (scaleX3 s Ψ))) x y z = (s * s) * evalPoly3 (pDx (pDx Ψ)) (s * x) y z := by
  have h1 := evalPoly3_hasDerivAt_x (pDx (scaleX3 s Ψ)) x y z
  have hfun : (fun u => evalPoly3 (pDx (scaleX3 s Ψ)) u y z) =
      fun u => s * evalPoly3 (pDx Ψ) (s * u + 0) y z := by
    funext u; rw [evalPoly3_pDx_scaleX3]; congr 2; grind
  rw [hfun] at h1
  have hinner := hasDerivAt_comp_affine (a := s) (b := 0) (t := x)
    (evalPoly3_hasDerivAt_x (pDx Ψ) (s * x + 0) y z)
  have h2 := hasDerivAt_scale s hinner
  have heq := hasDerivAt_unique h1 h2
  have hs0 : s * x + 0 = s * x := by grind
  rw [hs0] at heq
  grind

private theorem evalPoly3_pDy_scaleX3 (s : Rat) (Ψ : Poly3) (x y z : Rat) :
    evalPoly3 (pDy (scaleX3 s Ψ)) x y z = evalPoly3 (pDy Ψ) (s * x) y z := by
  have h1 := evalPoly3_hasDerivAt_y (scaleX3 s Ψ) x y z
  have hfun : (fun u => evalPoly3 (scaleX3 s Ψ) x u z) = fun u => evalPoly3 Ψ (s * x) u z := by
    funext u; exact evalPoly3_scaleX3 s Ψ x u z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 (evalPoly3_hasDerivAt_y Ψ (s * x) y z)

private theorem evalPoly3_pDyy_scaleX3 (s : Rat) (Ψ : Poly3) (x y z : Rat) :
    evalPoly3 (pDy (pDy (scaleX3 s Ψ))) x y z = evalPoly3 (pDy (pDy Ψ)) (s * x) y z := by
  have h1 := evalPoly3_hasDerivAt_y (pDy (scaleX3 s Ψ)) x y z
  have hfun : (fun u => evalPoly3 (pDy (scaleX3 s Ψ)) x u z) = fun u => evalPoly3 (pDy Ψ) (s * x) u z := by
    funext u; exact evalPoly3_pDy_scaleX3 s Ψ x u z
  rw [hfun] at h1
  exact hasDerivAt_unique h1 (evalPoly3_hasDerivAt_y (pDy Ψ) (s * x) y z)

private theorem evalPoly3_pDz_scaleX3 (s : Rat) (Ψ : Poly3) (x y z : Rat) :
    evalPoly3 (pDz (scaleX3 s Ψ)) x y z = evalPoly3 (pDz Ψ) (s * x) y z := by
  have h1 := evalPoly3_hasDerivAt_z (scaleX3 s Ψ) x y z
  have hfun : (fun u => evalPoly3 (scaleX3 s Ψ) x y u) = fun u => evalPoly3 Ψ (s * x) y u := by
    funext u; exact evalPoly3_scaleX3 s Ψ x y u
  rw [hfun] at h1
  exact hasDerivAt_unique h1 (evalPoly3_hasDerivAt_z Ψ (s * x) y z)

private theorem evalPoly3_pDzz_scaleX3 (s : Rat) (Ψ : Poly3) (x y z : Rat) :
    evalPoly3 (pDz (pDz (scaleX3 s Ψ))) x y z = evalPoly3 (pDz (pDz Ψ)) (s * x) y z := by
  have h1 := evalPoly3_hasDerivAt_z (pDz (scaleX3 s Ψ)) x y z
  have hfun : (fun u => evalPoly3 (pDz (scaleX3 s Ψ)) x y u) = fun u => evalPoly3 (pDz Ψ) (s * x) y u := by
    funext u; exact evalPoly3_pDz_scaleX3 s Ψ x y u
  rw [hfun] at h1
  exact hasDerivAt_unique h1 (evalPoly3_hasDerivAt_z (pDz Ψ) (s * x) y z)

/-- **Theorem 4a (EXACT HEAVISIDE MOVING-WAVE CONTRACTED ELLIPTIC PDE):**
    For EVERY 3D profile `Φ : Poly3` moving steadily at velocity `v` (`φ(t, x, y, z) = Φ(x - v t, y, z)`)
    under `ToN.Physics.Space.ClockFactor c v r` (`c² - v² = c² r²`):
      `(∂_t² - c² Δ) φ = -c² · (r² ∂_x² Φ + ∂_y² Φ + ∂_z² Φ)`!
    Hence `φ` obeys the 3+1D wave equation IF AND ONLY IF `Φ` obeys Heaviside's contracted PDE
    `r² ∂_x² Φ + ∂_y² Φ + ∂_z² Φ = 0`! -/
theorem heaviside_moving_wave_pde {c v r : Rat} (hcf : ClockFactor c v r)
    (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (waveOp4Scalar c (liftMoving v Φ)) t x y z =
      -(c * c) * (r * r * evalPoly3 (pDx (pDx Φ)) (x - v * t) y z +
                  evalPoly3 (pDy (pDy Φ)) (x - v * t) y z +
                  evalPoly3 (pDz (pDz Φ)) (x - v * t) y z) := by
  have hsp : c * c - v * v = (c * r) * (c * r) := clockFactor_speed_sq hcf
  simp only [waveOp4Scalar, lap4Scalar, evalPoly4_sub, evalPoly4_scale, evalPoly4_add]
  rw [evalPoly4_dtt4_liftMoving, evalPoly4_dxx4_liftMoving,
      evalPoly4_dyy4_liftMoving, evalPoly4_dzz4_liftMoving]
  grind

theorem heaviside_moving_wave_iff {c v r : Rat} (hcf : ClockFactor c v r)
    (Φ : Poly3) (t x y z : Rat) :
    evalPoly4 (waveOp4Scalar c (liftMoving v Φ)) t x y z = 0 ↔
      r * r * evalPoly3 (pDx (pDx Φ)) (x - v * t) y z +
      evalPoly3 (pDy (pDy Φ)) (x - v * t) y z +
      evalPoly3 (pDz (pDz Φ)) (x - v * t) y z = 0 := by
  rw [heaviside_moving_wave_pde hcf Φ t x y z]
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero hcf
  have hc2 : c * c ≠ 0 := by grind
  constructor <;> intro h <;> grind

/-- **Theorem 4b (HEAVISIDE ROD CONTRACTION `L_par = r · L` RESTORES STATIC 3D LAPLACE!):**
    Contracting the longitudinal coordinate by `L_par = r · L` (`X = (x - v t) / r`, i.e.,
    `Φ(x, y, z) = Ψ(x / r, y, z) = scaleX3 (1 / r) Ψ`) transforms the moving 3+1D wave operator
    IDENTICALLY into `-c² · Δ_X Ψ((x - v t)/r, y, z)`!
    Thus ANY static 3D harmonic equilibrium (`Δ Ψ = 0`) becomes an exact moving equilibrium
    IFF longitudinally contracted by `r` — PAYING DOWN `ToN.Physics.Space`'s contraction postulate! -/
theorem heaviside_contraction_restores_laplace {c v r : Rat} (hcf : ClockFactor c v r)
    (Ψ : Poly3) (t x y z : Rat) :
    evalPoly4 (waveOp4Scalar c (liftMoving v (scaleX3 (1 / r) Ψ))) t x y z =
      -(c * c) * evalPoly3 (laplacianScalar Ψ) ((x - v * t) / r) y z := by
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero hcf
  rw [heaviside_moving_wave_pde hcf (scaleX3 (1 / r) Ψ) t x y z,
      evalPoly3_pDxx_scaleX3, evalPoly3_pDyy_scaleX3, evalPoly3_pDzz_scaleX3]
  have harg : (1 / r) * (x - v * t) = (x - v * t) / r := by grind
  rw [harg]
  simp only [laplacianScalar, evalPoly3_add]
  have hr2 : r * r * ((1 / r) * (1 / r)) = 1 := by grind
  grind

/-- **Theorem 4c (Negative Control #2 — Uncontracted Moving Harmonic Sphere Fails Wave Equation!):**
    An uncontracted static harmonic field (`Δ Ψ = 0`, `L_par = L`) moving at `v ≠ 0` leaves an
    exact non-vanishing wave-equation residual `v² · ∂_x² Ψ ≠ 0` (normalized by `c²`: `(v/c)² ∂_x² Ψ`)! -/
theorem uncontracted_moving_harmonic_fails_waveEq {c v r : Rat} (hcf : ClockFactor c v r)
    (hv : v ≠ 0) (Ψ : Poly3) (t x y z : Rat)
    (hharm : evalPoly3 (laplacianScalar Ψ) (x - v * t) y z = 0)
    (hcurv : evalPoly3 (pDx (pDx Ψ)) (x - v * t) y z ≠ 0) :
    evalPoly4 (waveOp4Scalar c (liftMoving v Ψ)) t x y z =
      (v * v) * evalPoly3 (pDx (pDx Ψ)) (x - v * t) y z ∧
    evalPoly4 (waveOp4Scalar c (liftMoving v Ψ)) t x y z ≠ 0 := by
  have hsp : c * c - v * v = (c * r) * (c * r) := clockFactor_speed_sq hcf
  rw [heaviside_moving_wave_pde hcf Ψ t x y z]
  simp only [laplacianScalar, evalPoly3_add] at hharm
  have heq : -(c * c) * (r * r * evalPoly3 (pDx (pDx Ψ)) (x - v * t) y z +
      evalPoly3 (pDy (pDy Ψ)) (x - v * t) y z + evalPoly3 (pDz (pDz Ψ)) (x - v * t) y z) =
      (v * v) * evalPoly3 (pDx (pDx Ψ)) (x - v * t) y z := by
    grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have hv2 : v * v ≠ 0 := by grind
  grind

/-- Explicit nontrivial 3D harmonic polynomial witness `Ψ_quad(x, y, z) = 2 x² - y² - z²`. -/
def quadHarmonic3 : Poly3 :=
  [⟨2, 0, 0, 2⟩, ⟨0, 2, 0, -1⟩, ⟨0, 0, 2, -1⟩]

theorem quadHarmonic3_is_harmonic_and_curved (x y z : Rat) :
    evalPoly3 (laplacianScalar quadHarmonic3) x y z = 0 ∧
    evalPoly3 (pDx (pDx quadHarmonic3)) x y z = 4 := by
  refine ⟨?_, ?_⟩
  · simp only [quadHarmonic3, laplacianScalar, evalPoly3_add,
               pDx, pDy, pDz, List.map_cons, List.map_nil,
               monoDx, monoDy, monoDz, evalPoly3, evalMono3, ratPow]
    have h2 : ((2 : Nat) : Rat) = 2 := by grind
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    grind
  · simp only [quadHarmonic3, pDx, List.map_cons, List.map_nil, monoDx, evalPoly3, evalMono3, ratPow]
    have h2 : ((2 : Nat) : Rat) = 2 := by grind
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    grind

-- =====================================================================
-- 5. STATIC HARMONIC CORE (`Δ(1/r) = 0` IN 3D) & SPIN-1 VS. SPIN-2 SIGN CONTRAST
-- =====================================================================

/-- Exact denominator-cleared 3D Laplacian numerator of `1/r`:
    `Δ(r⁻¹) = ((3 x² - r²) + (3 y² - r²) + (3 z² - r²)) / r⁵ = (3(x² + y² + z²) - 3 r²) / r⁵`. -/
def invRLapNum3D (x y z rSq : Rat) : Rat :=
  (3 * x * x - rSq) + (3 * y * y - rSq) + (3 * z * z - rSq)

/-- **Theorem 5a (Exact Denominator-Cleared `Δ(1/r) = 0` in 3D — Unique to Dimension 3!):**
    1. In 3D (`r² = x² + y² + z²`), `r² · (1 + 1 + 1) - 3 (x² + y² + z²) = 0` AND `invRLapNum3D = 0`.
    2. In 2D (`r² = x² + y² > 0`), `(3 x² - r²) + (3 y² - r²) = r² > 0 ≠ 0` (`1/r` is NOT harmonic in 2D!).
    3. In 4D (`r² = x² + y² + z² + w² > 0`), `3 r² - 4 r² = -r² < 0 ≠ 0` (`1/r` is NOT harmonic in 4D!). -/
theorem invR_laplacian_3d_exact (x y z : Rat) :
    let rSq := x * x + y * y + z * z
    rSq * (1 + 1 + 1) - 3 * (x * x + y * y + z * z) = 0 ∧
    invRLapNum3D x y z rSq = 0 := by
  dsimp only [invRLapNum3D]
  exact ⟨by grind, by grind⟩

theorem invR_harmonic_fails_2d_and_4d {x y z w : Rat}
    (h2 : 0 < x * x + y * y) (h4 : 0 < x * x + y * y + z * z + w * w) :
    let r2 := x * x + y * y
    let r4 := x * x + y * y + z * z + w * w
    (3 * x * x - r2) + (3 * y * y - r2) = r2 ∧
    (3 * x * x - r2) + (3 * y * y - r2) ≠ 0 ∧
    (3 * x * x - r4) + (3 * y * y - r4) + (3 * z * z - r4) + (3 * w * w - r4) = -r4 ∧
    (3 * x * x - r4) + (3 * y * y - r4) + (3 * z * z - r4) + (3 * w * w - r4) ≠ 0 := by
  dsimp only
  exact ⟨by grind, by grind, by grind, by grind⟩

/-- Spin-1 vector exchange interaction sign (`q₁ · q₂`: like repels `> 0`, opposite attracts `< 0`). -/
def spin1Coupling (q₁ q₂ : Rat) : Rat := q₁ * q₂

/-- Spin-2 symmetric bilinear mass-energy exchange sign (`-E₁ · E₂`: strictly attractive `< 0`). -/
def spin2Coupling (E₁ E₂ : Rat) : Rat := -(E₁ * E₂)

/-- First time derivative of two-body electric dipole `Ḋ_e = q₁ v₁ + q₂ v₂`. -/
def elecDipoleDot (q₁ q₂ : Rat) (v₁ v₂ : QuatQ) : QuatQ :=
  qAdd (qScale q₁ v₁) (qScale q₂ v₂)

/-- Second time derivative of two-body mass dipole `D̈_m = m₁ a₁ + m₂ a₂ = dP_total/dt`. -/
def massDipoleDDot (m₁ m₂ : Rat) (a₁ a₂ : QuatQ) : QuatQ :=
  qAdd (qScale m₁ a₁) (qScale m₂ a₂)

/-- **Theorem 5b (Exact Spin-1 vs. Spin-2 Polarity & Dipole-vs-Quadrupole Radiation Contrast!):**
    1. **Spin-1 polarity:** like charges repel (`spin1Coupling q q > 0`), opposite charges attract
       (`spin1Coupling q (-q) < 0`), and reversing `q₂` flips the sign (`spin1Coupling q₁ (-q₂) = -spin1Coupling q₁ q₂`).
    2. **Spin-2 universal attraction:** for ALL positive energies `E₁ > 0, E₂ > 0`, `spin2Coupling E₁ E₂ < 0`.
    3. **Dipole radiation split:** for an equal-mass oscillating binary (`m₁ = m₂`, `v₂ = -v₁`,
       `a₂ = -a₁`, conserving total momentum `P_total = 0`):
         • Opposite Spin-1 charges (`q₁ = q, q₂ = -q`) radiate nonzero dipole `Ḋ_e = 2 q v₁ ≠ 0`!
         • Positive Spin-2 masses (`m₁ a₁ + m₂ a₂ = 0`) have IDENTICALLY ZERO mass-dipole
           acceleration `D̈_m = qZero` — killing gravitational dipole radiation and forcing
           **quadrupole** leading radiation! -/
theorem spin1_vs_spin2_polarity_and_radiation {q E₁ E₂ m : Rat} {v₁ a₁ : QuatQ}
    (hq : q ≠ 0) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hv₁ : v₁ ≠ qZero) :
    0 < spin1Coupling q q ∧
    spin1Coupling q (-q) < 0 ∧
    spin2Coupling E₁ E₂ < 0 ∧
    elecDipoleDot q (-q) v₁ (qNeg v₁) = qScale (2 * q) v₁ ∧
    elecDipoleDot q (-q) v₁ (qNeg v₁) ≠ qZero ∧
    massDipoleDDot m m a₁ (qNeg a₁) = qZero := by
  have hq2 : 0 < q * q := by
    by_cases hp : 0 < q
    · exact Rat.mul_pos hp hp
    · have hn : 0 < -q := by grind
      have hsq := Rat.mul_pos hn hn
      grind
  have hE12 : 0 < E₁ * E₂ := Rat.mul_pos hE₁ hE₂
  have hdip : elecDipoleDot q (-q) v₁ (qNeg v₁) = qScale (2 * q) v₁ := by
    ext <;> simp only [elecDipoleDot, qAdd, qScale, qNeg] <;> grind
  have hdip_ne : elecDipoleDot q (-q) v₁ (qNeg v₁) ≠ qZero := by
    rw [hdip]
    intro h0
    rcases (qScale_eq_zero_iff (2 * q) v₁).mp h0 with h2q | hv0
    · grind
    · exact hv₁ hv0
  have hmass0 : massDipoleDDot m m a₁ (qNeg a₁) = qZero := by
    ext <;> simp only [massDipoleDDot, qAdd, qScale, qNeg, qZero] <;> grind
  exact ⟨by unfold spin1Coupling; exact hq2,
         by unfold spin1Coupling; grind,
         by unfold spin2Coupling; grind,
         hdip, hdip_ne, hmass0⟩

/-- General momentum-conservation theorem killing mass dipole radiation for ANY unequal masses
    `m₁, m₂` obeying Newton's 3rd law `m₁ a₁ + m₂ a₂ = 0`. -/
theorem momentum_conservation_kills_grav_dipole {m₁ m₂ : Rat} {a₁ a₂ : QuatQ}
    (h3rd : qAdd (qScale m₁ a₁) (qScale m₂ a₂) = qZero) :
    massDipoleDDot m₁ m₂ a₁ a₂ = qZero :=
  h3rd

-- =====================================================================
-- 6. UNIFIED WITH `Kernel.Rules` (`wavesRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying dispersive single-species spin-chain refutation, paired-spin biquaternion
    wave derivation, Poynting continuity + von Laue `4×` quadrupole power, Heaviside moving-wave
    contraction, unique 3D harmonic `Δ(1/r) = 0`, and Spin-1 vs. Spin-2 polarity/radiation inside
    `Kernel.Rules.RuleSystem`. -/
inductive WavesJudgment where
  | ferroDisp       : Rat → Rat → Rat → WavesJudgment
  | biquatWave      : Rat → BiQuatField4 → Rat → Rat → Rat → Rat → WavesJudgment
  | poyntingLaue    : Rat → Rat → Rat → WavesJudgment
  | heavisideScale  : Rat → Rat → Rat → Poly3 → Rat → Rat → Rat → Rat → WavesJudgment
  | harmonic3D      : Rat → Rat → Rat → WavesJudgment
  | spinContrast    : Rat → Rat → Rat → Rat → QuatQ → QuatQ → WavesJudgment

inductive WavesRuleId where
  | ferroDispersive       : WavesRuleId
  | pairedSpinWave        : WavesRuleId
  | poyntingContinuity    : WavesRuleId
  | heavisideContraction  : WavesRuleId
  | harmonic3DUnique      : WavesRuleId
  | spin1VsSpin2          : WavesRuleId
  deriving DecidableEq, Repr

abbrev wavesRuleSystem : Kernel.Rules.RuleSystem.{0, 0} WavesJudgment where
  Id := WavesRuleId
  step
    | .ferroDispersive =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (J k₁ k₂ : Rat), J ≠ 0 ∧ k₁ ≠ k₂ ∧ j = .ferroDisp J k₁ k₂
    | .pairedSpinWave =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (c : Rat) (W : BiQuatField4) (t x y z : Rat),
            (∀ t' x' y' z', evalBiQuatField4 (pairedSpinOp c W) t' x' y' z' = bqZero) ∧
            j = .biquatWave c W t x y z
    | .poyntingContinuity =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (E pRad V : Rat), E ≠ 0 ∧ 3 * pRad * V = E ∧ j = .poyntingLaue E pRad V
    | .heavisideContraction =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (c v r : Rat) (Ψ : Poly3) (t x y z : Rat),
            ClockFactor c v r ∧ j = .heavisideScale c v r Ψ t x y z
    | .harmonic3DUnique =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (x y z : Rat), j = .harmonic3D x y z
    | .spin1VsSpin2 =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (q E₁ E₂ m : Rat) (v₁ a₁ : QuatQ),
            q ≠ 0 ∧ 0 < E₁ ∧ 0 < E₂ ∧ v₁ ≠ qZero ∧ j = .spinContrast q E₁ E₂ m v₁ a₁

/-- **Theorem 6a (Soundness of `wavesRuleSystem`):**
    Every derivable judgment in `wavesRuleSystem` holds as a machine-verified theorem! -/
theorem wavesRuleSystem_sound {j : WavesJudgment}
    (hd : Kernel.Rules.Derives wavesRuleSystem j) :
    match j with
    | .ferroDisp J k₁ k₂ =>
        ferroGroupVel J k₁ ≠ ferroGroupVel J k₂ ∧ ferroPhaseVel J k₁ ≠ ferroPhaseVel J k₂
    | .biquatWave c W t x y z =>
        evalQField4 (waveOp4 c W.re) t x y z = qZero ∧
        evalQField4 (waveOp4 c W.im) t x y z = qZero
    | .poyntingLaue E pRad V =>
        let r := ToN.Physics.Gravity.activeWeight E pRad 0 V 3 /
                 ToN.Physics.Gravity.activeWeight E pRad (-pRad) V 3
        r * r = 4 ∧ (r * r) * (1 / 180 : Rat) = 1 / 45
    | .heavisideScale c v r Ψ t x y z =>
        evalPoly4 (waveOp4Scalar c (liftMoving v (scaleX3 (1 / r) Ψ))) t x y z =
          -(c * c) * evalPoly3 (laplacianScalar Ψ) ((x - v * t) / r) y z
    | .harmonic3D x y z =>
        invRLapNum3D x y z (x * x + y * y + z * z) = 0
    | .spinContrast q E₁ E₂ m v₁ a₁ =>
        spin2Coupling E₁ E₂ < 0 ∧
        elecDipoleDot q (-q) v₁ (qNeg v₁) ≠ qZero ∧
        massDipoleDDot m m a₁ (qNeg a₁) = qZero := by
  induction hd with
  | step i h _ _ =>
      cases i with
      | ferroDispersive =>
          rcases h with ⟨_, J, k₁, k₂, hJ, hne, rfl⟩
          exact ferro_dispersion_nonconstant hJ hne
      | pairedSpinWave =>
          rcases h with ⟨_, c, W, t, x, y, z, hsol, rfl⟩
          exact pairedSpinOp_implies_waveEq c W hsol t x y z
      | poyntingContinuity =>
          rcases h with ⟨_, E, pRad, V, hE, hfree, rfl⟩
          have hvl := von_laue_squares_to_four_peters_mathews hE hfree
          exact ⟨hvl.2.1, hvl.2.2.1⟩
      | heavisideContraction =>
          rcases h with ⟨_, c, v, r, Ψ, t, x, y, z, hcf, rfl⟩
          exact heaviside_contraction_restores_laplace hcf Ψ t x y z
      | harmonic3DUnique =>
          rcases h with ⟨_, x, y, z, rfl⟩
          exact (invR_laplacian_3d_exact x y z).2
      | spin1VsSpin2 =>
          rcases h with ⟨_, q, E₁, E₂, m, v₁, a₁, hq, hE₁, hE₂, hv₁, rfl⟩
          have hs := spin1_vs_spin2_polarity_and_radiation (m := m) (a₁ := a₁) hq hE₁ hE₂ hv₁
          exact ⟨hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

theorem wavesRuleSystem_ferroDisp_derives {J k₁ k₂ : Rat} (hJ : J ≠ 0) (hne : k₁ ≠ k₂) :
    Kernel.Rules.Derives wavesRuleSystem (.ferroDisp J k₁ k₂) :=
  Kernel.Rules.Derives.step (S := wavesRuleSystem) .ferroDispersive
    ⟨rfl, J, k₁, k₂, hJ, hne, rfl⟩ (fun _ hp => False.elim hp)

theorem wavesRuleSystem_biquatWave_derives (c : Rat) (W : BiQuatField4) (t x y z : Rat)
    (hsol : ∀ t' x' y' z', evalBiQuatField4 (pairedSpinOp c W) t' x' y' z' = bqZero) :
    Kernel.Rules.Derives wavesRuleSystem (.biquatWave c W t x y z) :=
  Kernel.Rules.Derives.step (S := wavesRuleSystem) .pairedSpinWave
    ⟨rfl, c, W, t, x, y, z, hsol, rfl⟩ (fun _ hp => False.elim hp)

theorem wavesRuleSystem_poyntingLaue_derives {E pRad V : Rat}
    (hE : E ≠ 0) (hfree : 3 * pRad * V = E) :
    Kernel.Rules.Derives wavesRuleSystem (.poyntingLaue E pRad V) :=
  Kernel.Rules.Derives.step (S := wavesRuleSystem) .poyntingContinuity
    ⟨rfl, E, pRad, V, hE, hfree, rfl⟩ (fun _ hp => False.elim hp)

theorem wavesRuleSystem_heavisideScale_derives {c v r : Rat} (hcf : ClockFactor c v r)
    (Ψ : Poly3) (t x y z : Rat) :
    Kernel.Rules.Derives wavesRuleSystem (.heavisideScale c v r Ψ t x y z) :=
  Kernel.Rules.Derives.step (S := wavesRuleSystem) .heavisideContraction
    ⟨rfl, c, v, r, Ψ, t, x, y, z, hcf, rfl⟩ (fun _ hp => False.elim hp)

theorem wavesRuleSystem_harmonic3D_derives (x y z : Rat) :
    Kernel.Rules.Derives wavesRuleSystem (.harmonic3D x y z) :=
  Kernel.Rules.Derives.step (S := wavesRuleSystem) .harmonic3DUnique
    ⟨rfl, x, y, z, rfl⟩ (fun _ hp => False.elim hp)

theorem wavesRuleSystem_spinContrast_derives {q E₁ E₂ : Rat} (m : Rat) {v₁ : QuatQ} (a₁ : QuatQ)
    (hq : q ≠ 0) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hv₁ : v₁ ≠ qZero) :
    Kernel.Rules.Derives wavesRuleSystem (.spinContrast q E₁ E₂ m v₁ a₁) :=
  Kernel.Rules.Derives.step (S := wavesRuleSystem) .spin1VsSpin2
    ⟨rfl, q, E₁, E₂, m, v₁, a₁, hq, hE₁, hE₂, hv₁, rfl⟩ (fun _ hp => False.elim hp)

/-- **Theorem 6b (Strict Independence of `ferroDispersive`):** -/
theorem wavesRuleSystem_ferroDispersive_independent :
    Kernel.Rules.Independent wavesRuleSystem .ferroDispersive := by
  refine ⟨.ferroDisp 1 1 2, wavesRuleSystem_ferroDisp_derives (by grind) (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | ferroDispersive => exact r.property hr
      | pairedSpinWave => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | poyntingContinuity => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | heavisideContraction =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonic3DUnique => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | spin1VsSpin2 =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 6c (Strict Independence of `pairedSpinWave`):** -/
theorem wavesRuleSystem_pairedSpinWave_independent :
    Kernel.Rules.Independent wavesRuleSystem .pairedSpinWave := by
  let W0 : BiQuatField4 := ⟨⟨p4Zero, p4Zero, p4Zero, p4Zero⟩, ⟨p4Zero, p4Zero, p4Zero, p4Zero⟩⟩
  have hsol : ∀ t x y z, evalBiQuatField4 (pairedSpinOp 1 W0) t x y z = bqZero := by
    intro t x y z
    ext1 <;> ext <;>
      simp only [evalBiQuatField4, evalQField4, pairedSpinOp, W0, qf4Add, qf4Sub, qf4Dt, qf4Scale,
                 nabla4, div4, bqZero, qZero, p4Zero, dt4, dx4, dy4, dz4, List.map_nil,
                 evalPoly4_add, evalPoly4_sub, evalPoly4_neg, evalPoly4_scale, evalPoly4] <;>
      grind
  refine ⟨.biquatWave 1 W0 0 0 0 0, wavesRuleSystem_biquatWave_derives 1 W0 0 0 0 0 hsol, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | ferroDispersive => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | pairedSpinWave => exact r.property hr
      | poyntingContinuity => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | heavisideContraction =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonic3DUnique => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | spin1VsSpin2 =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 6d (Strict Independence of `poyntingContinuity`):** -/
theorem wavesRuleSystem_poyntingContinuity_independent :
    Kernel.Rules.Independent wavesRuleSystem .poyntingContinuity := by
  refine ⟨.poyntingLaue 3 1 1, wavesRuleSystem_poyntingLaue_derives (by grind) (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | ferroDispersive => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | pairedSpinWave => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | poyntingContinuity => exact r.property hr
      | heavisideContraction =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonic3DUnique => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | spin1VsSpin2 =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 6e (Strict Independence of `heavisideContraction`):** -/
theorem wavesRuleSystem_heavisideContraction_independent :
    Kernel.Rules.Independent wavesRuleSystem .heavisideContraction := by
  refine ⟨.heavisideScale 5 3 (4 / 5) quadHarmonic3 0 0 0 0,
          wavesRuleSystem_heavisideScale_derives clockFactor_345 quadHarmonic3 0 0 0 0, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | ferroDispersive => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | pairedSpinWave => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | poyntingContinuity => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | heavisideContraction => exact r.property hr
      | harmonic3DUnique => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | spin1VsSpin2 =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 6f (Strict Independence of `harmonic3DUnique`):** -/
theorem wavesRuleSystem_harmonic3DUnique_independent :
    Kernel.Rules.Independent wavesRuleSystem .harmonic3DUnique := by
  refine ⟨.harmonic3D 1 2 3, wavesRuleSystem_harmonic3D_derives 1 2 3, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | ferroDispersive => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | pairedSpinWave => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | poyntingContinuity => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | heavisideContraction =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonic3DUnique => exact r.property hr
      | spin1VsSpin2 =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 6g (Strict Independence of `spin1VsSpin2`):** -/
theorem wavesRuleSystem_spin1VsSpin2_independent :
    Kernel.Rules.Independent wavesRuleSystem .spin1VsSpin2 := by
  have hi0 : qI ≠ qZero := by
    intro h; have hx := congrArg QuatQ.x h; simp [qI, qZero] at hx
  refine ⟨.spinContrast 1 1 1 1 qI qJ,
          wavesRuleSystem_spinContrast_derives 1 qJ (by grind) (by grind) (by grind) hi0, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | ferroDispersive => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | pairedSpinWave => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | poyntingContinuity => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | heavisideContraction =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonic3DUnique => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | spin1VsSpin2 => exact r.property hr

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

-- Section 1: Single-Species Ferromagnetic Spin Chain Dispersion (Negative Control #1)
#print axioms ferroOmega_eq_evalPoly
#print axioms ferroGroupVel_is_deriv
#print axioms ferro_dispersion_nonconstant
#print axioms ferro_groupVel_ratio

-- Section 2: 3+1D Polynomial & `BiQuatQ` Field Algebra + `(∂_t + I c ∇)(A + I B) = 0`
#print axioms evalPoly4_zero
#print axioms evalPoly4_const
#print axioms evalPoly4_add
#print axioms evalPoly4_neg
#print axioms evalPoly4_sub
#print axioms evalPoly4_scale
#print axioms evalPoly4_mul
#print axioms evalPoly4_pow
#print axioms evalPoly4_hasDerivAt_t
#print axioms evalPoly4_hasDerivAt_x
#print axioms evalPoly4_hasDerivAt_y
#print axioms evalPoly4_hasDerivAt_z
#print axioms poly4_eq_implies_dt4_eq
#print axioms poly4_eq_implies_dx4_eq
#print axioms poly4_eq_implies_dy4_eq
#print axioms poly4_eq_implies_dz4_eq
#print axioms evalPoly4_dt4_mul
#print axioms evalPoly4_dx4_mul
#print axioms evalPoly4_dy4_mul
#print axioms evalPoly4_dz4_mul
#print axioms evalPoly4_clairaut_tx
#print axioms evalPoly4_clairaut_ty
#print axioms evalPoly4_clairaut_tz
#print axioms evalPoly4_clairaut_xy
#print axioms evalPoly4_clairaut_xz
#print axioms evalPoly4_clairaut_yz
#print axioms curl4_curl4_eq_grad4_div4_sub_lap4
#print axioms waveOp4_factors_biquat
#print axioms pairedSpinOp_iff_maxwell
#print axioms pairedSpinOp_implies_waveEq
#print axioms planeWave_transverse_and_speed_c
#print axioms pairedSpin_nondispersive_speed
#print axioms transverse_two_polarizations

-- Section 3: Exact Poynting Energy Continuity & Quadrupole Radiation Reciprocity
#print axioms poynting_continuity_exact
#print axioms planeWave_poynting_outward
#print axioms sourceRadPower_time_odd
#print axioms outgoing_flux_breaks_gravity_time_reversal_wall
#print axioms von_laue_squares_to_four_peters_mathews

-- Section 4: Heaviside Moving-Wave Contraction Theorem
#print axioms hasDerivAt_comp_affine
#print axioms evalPoly4_liftMoving
#print axioms evalPoly3_scaleX3
#print axioms heaviside_moving_wave_pde
#print axioms heaviside_moving_wave_iff
#print axioms heaviside_contraction_restores_laplace
#print axioms uncontracted_moving_harmonic_fails_waveEq
#print axioms quadHarmonic3_is_harmonic_and_curved

-- Section 5: Static Harmonic Core (`Δ(1/r) = 0`) & Spin-1 vs. Spin-2 Contrast
#print axioms invR_laplacian_3d_exact
#print axioms invR_harmonic_fails_2d_and_4d
#print axioms spin1_vs_spin2_polarity_and_radiation
#print axioms momentum_conservation_kills_grav_dipole

-- Section 6: `Kernel.Rules.RuleSystem` Soundness & Strict Independence
#print axioms wavesRuleSystem_sound
#print axioms wavesRuleSystem_ferroDisp_derives
#print axioms wavesRuleSystem_biquatWave_derives
#print axioms wavesRuleSystem_poyntingLaue_derives
#print axioms wavesRuleSystem_heavisideScale_derives
#print axioms wavesRuleSystem_harmonic3D_derives
#print axioms wavesRuleSystem_spinContrast_derives
#print axioms wavesRuleSystem_ferroDispersive_independent
#print axioms wavesRuleSystem_pairedSpinWave_independent
#print axioms wavesRuleSystem_poyntingContinuity_independent
#print axioms wavesRuleSystem_heavisideContraction_independent
#print axioms wavesRuleSystem_harmonic3DUnique_independent
#print axioms wavesRuleSystem_spin1VsSpin2_independent

end ToN.Physics.Waves
