/-
  ToN/kernel/Kernel/Conservation.lean — Core Kernel Module 4:
                                        Symmetric N-Spin Coupling, All Three Exact Noether
                                        Conservation Laws, and Continuous Trajectory Conservation

  Imports `Kernel.Algebra` and `Kernel.Analysis` only. Zero proof placeholders, zero custom axioms.
-/

import Kernel.Algebra
import Kernel.Analysis

set_option autoImplicit false

namespace Kernel.Conservation

open Kernel.Algebra
open Kernel.Analysis

-- =====================================================================
-- 1. SYMMETRIC N-SPIN COUPLING & ALL THREE EXACT NOETHER CONSERVATION LAWS
-- =====================================================================

/-- Symmetric pairwise coupling matrix (`J i j = J j i`, Newton's 3rd Law). -/
def SymCoupling (J : Nat → Nat → Rat) : Prop :=
  ∀ i j : Nat, J i j = J j i

/-- All `N` spins live in 3D pure imaginary space `Im(ℍ)`. -/
def AllPureIm (N : Nat) (s : Nat → QuatQ) : Prop :=
  ∀ i : Nat, i < N → PureIm (s i)

/-- Effective local field on spin `i`: `H_i = ∑_{j < N} J_{ij} · s_j`. -/
def localField (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ) (i : Nat) : QuatQ :=
  qSumFirst (fun j => qScale (J i j) (s j)) N

/-- Pure conservative Heisenberg / Landau–Lifshitz spin velocity: `ṡ_i = H_i × s_i`. -/
def spinVel (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ) (i : Nat) : QuatQ :=
  qCross (localField N J s i) (s i)

theorem localField_pureIm {N : Nat} (J : Nat → Nat → Rat) {s : Nat → QuatQ}
    (hs : AllPureIm N s) (i : Nat) :
    PureIm (localField N J s i) := by
  apply qSumFirst_pureIm
  intro j hj
  simp only [qScale, hs j hj]; grind

theorem spinVel_pureIm (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ) (i : Nat) :
    PureIm (spinVel N J s i) :=
  qCross_pureIm _ _

/-- On pure 3D spins, `spinVel` equals exact quaternion commutator torque `(1/2)[H_i, s_i]`. -/
theorem spinVel_eq_half_comm {N : Nat} (J : Nat → Nat → Rat) {s : Nat → QuatQ}
    (hs : AllPureIm N s) {i : Nat} (hi : i < N) :
    spinVel N J s i = qScale (1 / 2) (qComm (localField N J s i) (s i)) :=
  qCross_eq_half_qComm (localField_pureIm J hs i) (hs i hi)

/-- **Conservation Law 1 (Individual Spin Self-Energy — Every Spin Stays on Its Sphere Forever):** -/
theorem spinVel_conserves_selfEnergy (N : Nat) (J : Nat → Nat → Rat)
    (s : Nat → QuatQ) (i : Nat) :
    qDot (s i) (spinVel N J s i) = 0 :=
  qDot_left_qCross_right (s i) (localField N J s i)

/-- Pairwise torque antisymmetry (Newton's 3rd Law for symmetric couplings `J i j = J j i`). -/
theorem pairwise_torque_antisymm {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    (s : Nat → QuatQ) (i j : Nat) :
    qAdd (qScale (J i j) (qCross (s j) (s i))) (qScale (J j i) (qCross (s i) (s j))) = qZero := by
  rw [hJ i j, qCross_antisymm (s j) (s i)]
  ext <;> simp only [qAdd, qScale, qNeg, qZero] <;> grind

/-- **Conservation Law 2 (Total Universe Spin — Exact Noether Rotation Symmetry):**
    For EVERY `N : Nat` and EVERY symmetric coupling `J`, the sum of all spin velocities
    vanishes identically: `d/dt (∑_{i < N} s_i) = 0`! -/
theorem totalSpin_conserved (N : Nat) {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    (s : Nat → QuatQ) :
    qSumFirst (fun i => spinVel N J s i) N = qZero := by
  have hexpand :
      qSumFirst (fun i => spinVel N J s i) N =
      qSumFirst (fun i => qSumFirst (fun j => qScale (J i j) (qCross (s j) (s i))) N) N := by
    apply qSumFirst_congr
    intro i _
    unfold spinVel localField
    rw [qCross_qSumFirst_left]
    apply qSumFirst_congr
    intro j _
    exact qCross_scale_left (J i j) (s j) (s i)
  rw [hexpand]
  apply qSumFirst_antisymm_zero N
  intro i j _ _
  rw [hJ j i, qCross_antisymm (s i) (s j)]
  ext <;> simp only [qScale, qNeg] <;> grind


/-- Total Heisenberg interaction energy: `E(s) = -(1/2) ∑_{i,j < N} J_{ij} (s_i · s_j)`. -/
def totalEnergy (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ) : Rat :=
  -(1 / 2) * sumFirst (fun i => sumFirst (fun j => J i j * qDot (s i) (s j)) N) N

/-- Exact directional derivative of `totalEnergy` along velocity field `v`:
    `dE(s)[v] = -(1/2) ∑_{i,j < N} J_{ij} (v_i · s_j + s_i · v_j)`. -/
def dTotalEnergy (N : Nat) (J : Nat → Nat → Rat) (s v : Nat → QuatQ) : Rat :=
  -(1 / 2) * sumFirst (fun i => sumFirst (fun j => J i j * (qDot (v i) (s j) + qDot (s i) (v j))) N) N

/-- Exact finite-step Taylor expansion certifying that `dTotalEnergy` is the genuine
    first-order derivative of `totalEnergy` along ANY velocity field `v`:
    `E(s + ε·v) = E(s) + ε · dE(s)[v] + ε² · E(v)`. -/
theorem totalEnergy_taylor_exact (N : Nat) (J : Nat → Nat → Rat) (s v : Nat → QuatQ) (ε : Rat) :
    totalEnergy N J (fun i => qAdd (s i) (qScale ε (v i))) =
      totalEnergy N J s + ε * dTotalEnergy N J s v + (ε * ε) * totalEnergy N J v := by
  unfold totalEnergy dTotalEnergy
  have hinner :
      sumFirst (fun i => sumFirst (fun j =>
        J i j * qDot (qAdd (s i) (qScale ε (v i))) (qAdd (s j) (qScale ε (v j)))) N) N =
      sumFirst (fun i => sumFirst (fun j => J i j * qDot (s i) (s j)) N) N +
      ε * sumFirst (fun i => sumFirst (fun j =>
        J i j * (qDot (v i) (s j) + qDot (s i) (v j))) N) N +
      (ε * ε) * sumFirst (fun i => sumFirst (fun j => J i j * qDot (v i) (v j)) N) N := by
    have hsplit : ∀ i j : Nat,
        J i j * qDot (qAdd (s i) (qScale ε (v i))) (qAdd (s j) (qScale ε (v j))) =
        (J i j * qDot (s i) (s j) +
         ε * (J i j * (qDot (v i) (s j) + qDot (s i) (v j)))) +
        (ε * ε) * (J i j * qDot (v i) (v j)) := by
      intro i j
      rw [qDot_add_left, qDot_add_right, qDot_add_right,
          qDot_scale_left, qDot_scale_right, qDot_scale_left, qDot_scale_right]
      grind
    have hrew :
        sumFirst (fun i => sumFirst (fun j =>
          J i j * qDot (qAdd (s i) (qScale ε (v i))) (qAdd (s j) (qScale ε (v j)))) N) N =
        sumFirst (fun i => sumFirst (fun j =>
          (J i j * qDot (s i) (s j) +
           ε * (J i j * (qDot (v i) (s j) + qDot (s i) (v j)))) +
          (ε * ε) * (J i j * qDot (v i) (v j))) N) N := by
      apply sumFirst_congr; intro i _
      apply sumFirst_congr; intro j _
      exact hsplit i j
    rw [hrew]
    simp only [sumFirst_add_fn, sumFirst_mul_left]
  rw [hinner]
  grind

/-- Microscope limit certification: `d/dε |_{ε=0} E(s + ε·v) = dTotalEnergy N J s v`. -/
theorem totalEnergy_hasDerivAt (N : Nat) (J : Nat → Nat → Rat) (s v : Nat → QuatQ) :
    HasDerivAt (fun ε => totalEnergy N J (fun i => qAdd (s i) (qScale ε (v i)))) 0
      (dTotalEnergy N J s v) := by
  have hlin : LimAt (fun h => dTotalEnergy N J s v + h * totalEnergy N J v) 0
      (dTotalEnergy N J s v) := by
    have h := limAt_add (limAt_const (dTotalEnergy N J s v) 0)
      (limAt_mul (limAt_id 0) (limAt_const (totalEnergy N J v) 0))
    have hs : dTotalEnergy N J s v + 0 * totalEnergy N J v = dTotalEnergy N J s v := by grind
    rwa [hs] at h
  refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ hlin
  clear hlin
  dsimp only
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  have h0 : (fun i => qAdd (s i) (qScale 0 (v i))) = s := by
    funext i; rw [qScale_zero, qAdd_zero_right]
  have hadd0 : (0 : Rat) + h = h := by grind
  rw [hadd0, h0, totalEnergy_taylor_exact]
  grind

/-- **Exact Energy-Gradient Identity (for Symmetric Couplings `J i j = J j i`):**
    `dTotalEnergy N J s v = - ∑_{i < N} H_i · v_i`. -/
theorem dTotalEnergy_eq_neg_sum_field_dot (N : Nat) {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    (s v : Nat → QuatQ) :
    dTotalEnergy N J s v = - sumFirst (fun i => qDot (localField N J s i) (v i)) N := by
  unfold dTotalEnergy
  have hsplit :
      sumFirst (fun i => sumFirst (fun j => J i j * (qDot (v i) (s j) + qDot (s i) (v j))) N) N =
      sumFirst (fun i => sumFirst (fun j => J i j * qDot (v i) (s j)) N) N +
      sumFirst (fun i => sumFirst (fun j => J i j * qDot (s i) (v j)) N) N := by
    have h1 :
        sumFirst (fun i => sumFirst (fun j => J i j * (qDot (v i) (s j) + qDot (s i) (v j))) N) N =
        sumFirst (fun i => sumFirst (fun j =>
          J i j * qDot (v i) (s j) + J i j * qDot (s i) (v j)) N) N := by
      apply sumFirst_congr; intro i _
      apply sumFirst_congr; intro j _; grind
    rw [h1]
    simp only [sumFirst_add_fn]
  have hsym :
      sumFirst (fun i => sumFirst (fun j => J i j * qDot (s i) (v j)) N) N =
      sumFirst (fun i => sumFirst (fun j => J i j * qDot (v i) (s j)) N) N := by
    rw [sumFirst_swap]
    apply sumFirst_congr; intro i _
    apply sumFirst_congr; intro j _
    rw [hJ j i, qDot_comm (s j) (v i)]
  have hfield :
      sumFirst (fun i => sumFirst (fun j => J i j * qDot (v i) (s j)) N) N =
      sumFirst (fun i => qDot (localField N J s i) (v i)) N := by
    apply sumFirst_congr; intro i _
    unfold localField
    rw [qDot_qSumFirst_left]
    apply sumFirst_congr; intro j _
    rw [qDot_scale_left, qDot_comm (s j) (v i)]
  rw [hsplit, hsym, hfield]
  grind

/-- **Conservation Law 3 (Total Interaction Energy — Exact Noether Time-Translation Symmetry):**
    For EVERY `N : Nat` and EVERY symmetric coupling `J`, pure spin torque conserves
    total interaction energy identically: `dTotalEnergy N J s (spinVel N J s) = 0`! -/
theorem dTotalEnergy_spinVel_zero (N : Nat) {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    (s : Nat → QuatQ) :
    dTotalEnergy N J s (spinVel N J s) = 0 := by
  rw [dTotalEnergy_eq_neg_sum_field_dot N hJ]
  have hz : sumFirst (fun i => qDot (localField N J s i) (spinVel N J s i)) N = 0 := by
    have h0 : sumFirst (fun _ => (0 : Rat)) N = 0 := by rw [sumFirst_const]; grind
    rw [← h0]
    apply sumFirst_congr
    intro i _
    exact qDot_left_qCross_left (localField N J s i) (s i)
  rw [hz]
  grind


-- =====================================================================
-- 2. CONTINUOUS TRAJECTORY CONSERVATION (VIA `const_of_uniform_deriv_zero`)
-- =====================================================================

theorem hasUniformDeriv_add {f f' g g' : Rat → Rat} {a b : Rat}
    (hf : HasUniformDeriv f f' a b) (hg : HasUniformDeriv g g' a b) :
    HasUniformDeriv (fun t => f t + g t) (fun t => f' t + g' t) a b := by
  intro ε hε
  rcases hf (ε / 2) (by grind) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases hg (ε / 2) (by grind) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x h hax hxb hpos hlt => ?_⟩
  have hlt1 : ratAbs h < δ₁ := by simp only [δ] at hlt; split at hlt <;> grind
  have hlt2 : ratAbs h < δ₂ := by simp only [δ] at hlt; split at hlt <;> grind
  have h1 := hmod₁ x h hax hxb hpos hlt1
  have h2 := hmod₂ x h hax hxb hpos hlt2
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  have hsplit : (f (x + h) + g (x + h) - (f x + g x)) / h - (f' x + g' x) =
      ((f (x + h) - f x) / h - f' x) + ((g (x + h) - g x) / h - g' x) := by grind
  rw [hsplit]
  have htri := ratAbs_tri ((f (x + h) - f x) / h - f' x) ((g (x + h) - g x) / h - g' x)
  grind

/-- Uniform derivative of `t ↦ (f t)²` is `t ↦ 2 · f t · f' t` whenever `f` and `f'`
    are bounded on `[a, b]`. -/
theorem hasUniformDeriv_sq {f f' : Rat → Rat} {a b M : Rat}
    (hf : HasUniformDeriv f f' a b) (hM : 0 ≤ M)
    (hbd : ∀ x : Rat, a ≤ x → x ≤ b → ratAbs (f x) ≤ M ∧ ratAbs (f' x) ≤ M) :
    HasUniformDeriv (fun t => f t * f t) (fun t => 2 * f t * f' t) a b := by
  intro ε hε
  let K : Rat := M + 1
  have hK : (0 : Rat) < K := by simp only [K]; grind
  have hKK : (0 : Rat) < K * K := Rat.mul_pos hK hK
  have hK2 : (0 : Rat) < 2 * K * K := by grind
  rcases hf 1 (by grind) with ⟨δ₁, hδ₁, hmod₁⟩
  rcases hf (ε / (4 * K)) (rat_div_pos hε (by grind)) with ⟨δ₂, hδ₂, hmod₂⟩
  let δ₃ : Rat := ε / (2 * K * K)
  have hδ₃ : (0 : Rat) < δ₃ := rat_div_pos hε hK2
  let δ12 : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  let δ : Rat := if δ12 ≤ δ₃ then δ12 else δ₃
  have hδ_pos : (0 : Rat) < δ := by
    clear hf hbd hmod₁ hmod₂
    simp only [δ, δ12]; split <;> split <;> grind
  refine ⟨δ, hδ_pos, fun x h hax hxb hpos hlt => ?_⟩
  have hlt1 : ratAbs h < δ₁ := by
    clear hf hbd hmod₁ hmod₂
    simp only [δ, δ12] at hlt; split at hlt <;> split at hlt <;> grind
  have hlt2 : ratAbs h < δ₂ := by
    clear hf hbd hmod₁ hmod₂
    simp only [δ, δ12] at hlt; split at hlt <;> split at hlt <;> grind
  have hlt3 : ratAbs h < δ₃ := by
    clear hf hbd hmod₁ hmod₂
    simp only [δ, δ12] at hlt; split at hlt <;> grind
  have h1 := hmod₁ x h hax hxb hpos hlt1
  have h2 := hmod₂ x h hax hxb hpos hlt2
  have hfx : ratAbs (f x) ≤ M := (hbd x hax hxb).1
  have hf'x : ratAbs (f' x) ≤ M := (hbd x hax hxb).2
  clear hf hbd hmod₁ hmod₂ hax hxb hlt hlt1 hlt2 hδ₁ hδ₂ hδ_pos δ12 δ
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  let q := (f (x + h) - f x) / h
  have hq : ratAbs q ≤ K := by
    have hsp : q = (q - f' x) + f' x := by grind
    have htri := ratAbs_tri (q - f' x) (f' x)
    rw [← hsp] at htri
    simp only [q, K] at htri ⊢; grind
  have hsplit :
      (f (x + h) * f (x + h) - f x * f x) / h - 2 * f x * f' x =
      (q * q) * h + (2 * f x) * (q - f' x) := by
    simp only [q]; grind
  rw [hsplit]
  have htri := ratAbs_tri ((q * q) * h) ((2 * f x) * (q - f' x))
  have hterm1 : ratAbs ((q * q) * h) < ε / 2 := by
    rw [ratAbs_mul, ratAbs_mul]
    have hq_nn := ratAbs_nonneg q
    have hsq : ratAbs q * ratAbs q ≤ K * K := rat_mul_le_mul hq_nn hq_nn hq hq
    have hle := Rat.mul_le_mul_of_nonneg_right hsq (ratAbs_nonneg h)
    have hlt' := Rat.mul_lt_mul_of_pos_left hlt3 hKK
    have hKK_ne : K * K ≠ 0 := by grind
    have hc : (K * K) * δ₃ = ε / 2 := by simp only [δ₃]; grind
    grind
  have hterm2 : ratAbs ((2 * f x) * (q - f' x)) < ε / 2 := by
    rw [ratAbs_mul, ratAbs_mul]
    have h2abs : ratAbs 2 = 2 := by unfold ratAbs; split <;> grind
    rw [h2abs]
    have hle1 : 2 * ratAbs (f x) ≤ 2 * K := by simp only [K]; grind
    have hle := Rat.mul_le_mul_of_nonneg_right hle1 (ratAbs_nonneg (q - f' x))
    have hlt' := Rat.mul_lt_mul_of_pos_left h2 (by grind : (0 : Rat) < 2 * K)
    have hK_ne : K ≠ 0 := by grind
    have hc : (2 * K) * (ε / (4 * K)) = ε / 2 := by grind
    grind
  grind

/-- Componentwise uniform differentiability of a quaternion trajectory `γ : Rat → QuatQ`. -/
def QHasUniformDeriv (γ γ' : Rat → QuatQ) (a b : Rat) : Prop :=
  HasUniformDeriv (fun t => (γ t).w) (fun t => (γ' t).w) a b ∧
  HasUniformDeriv (fun t => (γ t).x) (fun t => (γ' t).x) a b ∧
  HasUniformDeriv (fun t => (γ t).y) (fun t => (γ' t).y) a b ∧
  HasUniformDeriv (fun t => (γ t).z) (fun t => (γ' t).z) a b

/-- Uniform coordinate bound on `[a, b]` for a quaternion trajectory and its velocity. -/
def QTrajBoundedOn (γ γ' : Rat → QuatQ) (a b M : Rat) : Prop :=
  0 ≤ M ∧ ∀ t : Rat, a ≤ t → t ≤ b →
    ratAbs (γ t).w ≤ M ∧ ratAbs (γ' t).w ≤ M ∧
    ratAbs (γ t).x ≤ M ∧ ratAbs (γ' t).x ≤ M ∧
    ratAbs (γ t).y ≤ M ∧ ratAbs (γ' t).y ≤ M ∧
    ratAbs (γ t).z ≤ M ∧ ratAbs (γ' t).z ≤ M

/-- Uniform derivative of `t ↦ ‖γ t‖²` equals `t ↦ 2 · ⟨γ t, γ' t⟩`. -/
theorem qNorm2_hasUniformDeriv {γ γ' : Rat → QuatQ} {a b M : Rat}
    (hd : QHasUniformDeriv γ γ' a b) (hbd : QTrajBoundedOn γ γ' a b M) :
    HasUniformDeriv (fun t => qNorm2 (γ t)) (fun t => 2 * qDot (γ t) (γ' t)) a b := by
  have hw := hasUniformDeriv_sq hd.1 hbd.1 (fun t h1 h2 => ⟨(hbd.2 t h1 h2).1, (hbd.2 t h1 h2).2.1⟩)
  have hx := hasUniformDeriv_sq hd.2.1 hbd.1 (fun t h1 h2 => ⟨(hbd.2 t h1 h2).2.2.1, (hbd.2 t h1 h2).2.2.2.1⟩)
  have hy := hasUniformDeriv_sq hd.2.2.1 hbd.1 (fun t h1 h2 => ⟨(hbd.2 t h1 h2).2.2.2.2.1, (hbd.2 t h1 h2).2.2.2.2.2.1⟩)
  have hz := hasUniformDeriv_sq hd.2.2.2 hbd.1 (fun t h1 h2 => ⟨(hbd.2 t h1 h2).2.2.2.2.2.2.1, (hbd.2 t h1 h2).2.2.2.2.2.2.2⟩)
  have hall := hasUniformDeriv_add (hasUniformDeriv_add (hasUniformDeriv_add hw hx) hy) hz
  have hf_eq : (fun t => (γ t).w * (γ t).w + (γ t).x * (γ t).x +
      (γ t).y * (γ t).y + (γ t).z * (γ t).z) = fun t => qNorm2 (γ t) := by
    funext t; simp only [qNorm2, qDot]
  have hd_eq : (fun t => 2 * (γ t).w * (γ' t).w + 2 * (γ t).x * (γ' t).x +
      2 * (γ t).y * (γ' t).y + 2 * (γ t).z * (γ' t).z) = fun t => 2 * qDot (γ t) (γ' t) := by
    funext t; simp only [qDot]; grind
  rwa [hf_eq, hd_eq] at hall

/-- **Continuous Trajectory Self-Energy Conservation via `const_of_uniform_deriv_zero`:**
    Any uniformly differentiable spin trajectory `γ` on `[a, b]` whose velocity stays
    orthogonal to its state (`γ(t) · γ'(t) = 0`) conserves exact energy `‖γ(b)‖² = ‖γ(a)‖²`! -/
theorem spin_traj_conserves_norm2 {γ γ' : Rat → QuatQ} {a b M : Rat}
    (hab : a ≤ b) (hd : QHasUniformDeriv γ γ' a b) (hbd : QTrajBoundedOn γ γ' a b M)
    (horth : ∀ t : Rat, a ≤ t → t ≤ b → qDot (γ t) (γ' t) = 0) :
    qNorm2 (γ b) = qNorm2 (γ a) := by
  have h0 : HasUniformDeriv (fun t => qNorm2 (γ t)) (fun _ => 0) a b := by
    intro ε hε
    rcases qNorm2_hasUniformDeriv hd hbd ε hε with ⟨δ, hδ, hmod⟩
    refine ⟨δ, hδ, fun x h hax hxb hpos hlt => ?_⟩
    have hq := hmod x h hax hxb hpos hlt
    dsimp only at hq
    rw [horth x hax hxb] at hq
    have hz : (2 : Rat) * 0 = 0 := by grind
    rwa [hz] at hq
  exact const_of_uniform_deriv_zero hab h0



-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms localField_pureIm
#print axioms spinVel_eq_half_comm
#print axioms spinVel_conserves_selfEnergy
#print axioms pairwise_torque_antisymm
#print axioms totalSpin_conserved
#print axioms totalEnergy_taylor_exact
#print axioms totalEnergy_hasDerivAt
#print axioms dTotalEnergy_eq_neg_sum_field_dot
#print axioms dTotalEnergy_spinVel_zero
#print axioms hasUniformDeriv_add
#print axioms hasUniformDeriv_sq
#print axioms qNorm2_hasUniformDeriv
#print axioms spin_traj_conserves_norm2

end Kernel.Conservation
