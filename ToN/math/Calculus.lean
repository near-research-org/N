/-
  ToN/math/Calculus.lean — Pillar 8 of the Foundation:
                        Static Operations Dissolve into Function Operators —
                        Strict Asymmetry of Calculus (`S_h`, `D`, `∫`),
                        Heisenberg `[D, X] = Id`, Constructive FTC & Conservation,
                        and 3D Spin Torque as the Spatial Twin of `D`

  Builds directly on `Kernel.Rules`, `Kernel.Halting`, `Kernel.E`, `Kernel.Numbers`,
  `Kernel.Infinity`, and `Kernel.Limits`.
  Zero proof placeholders, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Core Thesis (mirroring `Kernel.Rules`'s Lewis Carroll asymmetry at the operator level):
    Just as static axioms dissolve faithfully into inference rules — while proper
    inference rules cannot collapse back into axioms — static arithmetic operations
    dissolve faithfully into pointwise operators on trajectories, while genuine
    calculus operators (`S_h`, `D`, `∫`) and 3D spin torque (`[ω, ·]`) provably
    live one level up:

    1. Static Operations Dissolve into Function Operators (with Exact Continuity Boundary):
       - Every unary/binary static operation (`+`, `-`, `*`, `qAdd`, `qMul`, `qConj`, ...)
         lifts faithfully (`liftOp1`, `liftOp2`) to trajectory operators, recovering
         exact static values on constant trajectories (`liftOp_const`) and frozen
         snapshots (`liftOp_snapshot`), injectively (`liftOp1_injective`, `liftOp2_injective`).
       - Exact Continuity Boundary: lifting a unary static op preserves pointwise
         continuity (`liftOp1_preserves_continuous_iff`) and uniform continuity
         (`liftOp1_preserves_unifContinuous_iff`) IF AND ONLY IF the static op itself
         is continuous / uniformly continuous.
       - Honest Boundary #1: discontinuous static snapping (`thresholdOp` at `1/2`,
         plus `Kernel.Halting`'s `halfLens`) BREAKS continuity when lifted onto the smooth
         identity trajectory (`discontinuous_lift_breaks_continuity`), and reciprocal
         `1/x` breaks irreparably at the zero horizon `x = 0` (`inv_not_continuous_at_zero`,
         `inv_no_continuous_extension`) while remaining continuous everywhere off `0`.

    2. Strict Asymmetry — Calculus Operators Cannot Collapse Back to Static Pointwise Ops:
       - Time-Shift (`shift_not_pointwise`), Derivative (`deriv_not_pointwise`), and
         Integral (`integ_not_pointwise`) are PROVABLY NOT pointwise static lifts
         (nor even non-autonomous snapshot-local maps `t, f(t) ↦ op(t, f(t))`),
         proved constructively with ZERO axioms!

    3. Why `D` and `∫` Are Non-Arbitrary (Time-Shift Generator, `[D, X] = Id`, & FTC):
       - Time-Shift Group (`shiftOp_zero`, `shiftOp_comp`, `shiftOp_inv_right`, `shiftOp_inv_left`)
         and Time-Shift Invariance (`deriv_comm_shift`, `deriv_comm_shift_poly`).
       - Exact Operator Exponential (`shift_eq_exp_deriv_poly`): for EVERY polynomial `P`
         and EVERY shift `h`, `∑_{k=0}^{P.length} (h^k / k!) · (D^k P)(t) = P(t + h)` —
         proving `D` is literally the logarithmic generator of time-translation `S_h = exp(hD)`.
       - Heisenberg / Weyl Commutator (`heisenberg_commutator_poly`, `heisenberg_commutator_deriv`):
         `(D ∘ X - X ∘ D)(f) = f`, literally `[D, X] = Id` directly from Leibniz's rule.
       - Exact Inverse Pair (`D` ↔ `∫`), Telescoping (`sumFirst_telescope`), Exact Polynomial
         Integral (`deriv_integPoly`, `poly_ftc_algebraic`), Continuous Riemann Integral
         (`RiemannInt`: uniqueness, linearity), Constructive FTC for uniformly differentiable
         functions (`ftc_of_uniform_deriv`), Immediate Conservation Engine
         (`const_of_uniform_deriv_zero`: zero velocity forces `f b = f a`), and Polynomial
         Uniform Differentiability (`poly_hasUniformDeriv`, `riemannInt_poly_ftc`,
         `riemannInt_poly_eq_integPoly`).

    4. 3D Spin & Torque as the Spatial Twin of `D` (`QuatQ` / `DualQ`):
       - Spin-1/2 left action (`qSpinLeft`) vs. Spin-1 3D rotation action (`qSpinConj`):
         `qSpinConj_comp`, `qSpinConj_preserves_im`, `qSpinConj_preserves_norm`, and
         exact 2:1 double-cover kernel `spin_double_cover_kernel` (`S³ → SO(3)` kernel `{±1}`
         via `ToN.Math.Numbers.qCenter_iff`).
       - Zero-limit infinitesimal generator in `DualQ` (`dual_conj_generator_eq_commutator`):
         for pure imaginary `ω`, `(1 + εω) · v · conj(1 + εω) = v + ε · [ω, v]`, proving
         the infinitesimal generator of 3D rotation IS literally 3D spin torque `2(ω × v)`!
       - `qComm_leibniz` (exact same Leibniz derivation law as `D`!) and `qComm_jacobi`.

    5. Honest Boundary #2 (Nonlinear Coupling vs. Linear Calculus) & `Kernel.Rules` Integration:
       - `shiftOp`, `HasDerivAt`, `RiemannInt`, and `qComm ω` are linear, whereas static
         squaring `sqOp` is pointwise & continuous yet nonlinear (`sqOp_not_linear`, exact
         `2fg` cross-term witness `sqOp_cross_term`).
       - `calculusRuleSystem : Kernel.Rules.RuleSystem CalculusJudgment` unifying static lifts,
         time-shift exponential, differentiation, FTC, and spin-torque derivations, proving
         soundness (`calculusRuleSystem_sound`) and strict independence of genuine calculus
         rules (`calculusRuleSystem_deriv_independent`, `calculusRuleSystem_ftc_independent`,
         `calculusRuleSystem_spinTorque_independent`, `calculusRuleSystem_shiftExp_independent`).

    6. Dual Quaternion Unification (`+`, `×`, Distributivity, Rigid Frames `SE(3)`, &
       the 2-Quaternion Coupling Dichotomy):
       - Plain `qMul` alone CANNOT recover `+`: `qCubeScale q := qScale (qNorm2 q) q`
         is an injective `qMul`-homomorphism preserving `1`, `0`, and `qConj` yet breaking
         `qAdd` (`8 ≠ 2`, `qMul_cannot_define_add`).
       - ONE associative product `dMul` on `DualQ` (`ε² = 0`) fuses `×` (`dMul_real_slot`),
         `+` (`dMul_dual_slot_is_add`), `-` (`dMul_dual_slot_inv`), left/right/scalar
         distributivity via `dMul_assoc` (`dMul_left_distrib_from_assoc`,
         `dMul_right_distrib_from_assoc`, `dMul_scale_distrib_from_assoc`), 3D rotation
         distributivity via conjugation (`dMul_spin_conj_eq_distributivity`), and 3D
         rigid-body frames `SE(3)` (`rigidFrame_unit_norm`, `rigidFrame_comp`,
         `rigidFrame_conj_eq_inv`). Centrality of `ε` in `DualQ` makes inner conjugation
         strictly isometric (`dMul_inner_conj_preserves_norm`, `dMul_scalar_conj_central`),
         whereas the companion one-sided affine product `AffQ` (`[[u, a], [0, 1]]`) turns
         arbitrary scaling `r ≠ 0` and left multiplication into exact inner conjugation
         (`affMul_scale_conj`, `affMul_scale_conj_eq_distributivity`).
       - 2-Quaternion Coupling Dichotomy (`a + η·b`):
         • `η² = 0` central → `DualQ` (`SE(3)` rigid frames + velocity + `+`/`×` fusion).
         • `η² = +1` central → `SplitBiQuatQ ≅ QuatQ × QuatQ` (two independent spins:
           `splitToPair_mul`, `splitToPair_pairToSplit`, `pairToSplit_splitToPair`).
         • `I² = -1` central → `BiQuatQ = ℂ ⊗ ℍ` (3+1D Minkowski interval
           `biQuat_minkowski_interval` & exact light-cone zero divisor
           `biQuat_lightcone_zero_divisor`).
         • `l² = -1` twisted → `ToN.Math.Numbers.OctQ` (keeps division, breaks associativity).
-/

import Kernel
import ToN.Math.Halting
import ToN.Math.Numbers
import ToN.Math.Limits

set_option autoImplicit false

namespace ToN.Math.Calculus

open Kernel.Algebra
open Kernel.Analysis
open ToN.Math.Halting
open ToN.Math.Numbers
open ToN.Math.Limits


universe u v

-- =====================================================================
-- 1. STATIC OPERATIONS DISSOLVE INTO FUNCTION OPERATORS
--    (WITH EXACT CONTINUITY BOUNDARY)
-- =====================================================================

/-- Lift any unary static operation `op : α → β` pointwise onto trajectories `τ → α`. -/
def liftOp1 {τ : Type u} {α β : Type v} (op : α → β) (f : τ → α) : τ → β :=
  fun t => op (f t)

/-- Lift any binary static operation `op : α → β → γ` pointwise onto trajectories. -/
def liftOp2 {τ : Type u} {α β γ : Type v} (op : α → β → γ)
    (f : τ → α) (g : τ → β) : τ → γ :=
  fun t => op (f t) (g t)

/-- Constant (frozen) trajectory holding static value `a` at every time `t`. -/
def constTraj {τ : Type u} {α : Type v} (a : α) : τ → α :=
  fun _ => a

/-- **Theorem 1a (Static Values Recover Faithfully on Constant Trajectories):** -/
theorem liftOp_const {τ : Type u} {α β : Type v} (op : α → β) (a : α) :
    liftOp1 (τ := τ) op (constTraj a) = constTraj (op a) := rfl

theorem liftOp2_const {τ : Type u} {α β γ : Type v} (op : α → β → γ) (a : α) (b : β) :
    liftOp2 (τ := τ) op (constTraj a) (constTraj b) = constTraj (op a b) := rfl

/-- **Theorem 1b (Static Values Recover Faithfully at Every Frozen Snapshot):** -/
theorem liftOp_snapshot {τ : Type u} {α β : Type v} (op : α → β) (f : τ → α) (t : τ) :
    liftOp1 op f t = op (f t) := rfl

theorem liftOp2_snapshot {τ : Type u} {α β γ : Type v} (op : α → β → γ)
    (f : τ → α) (g : τ → β) (t : τ) :
    liftOp2 op f g t = op (f t) (g t) := rfl

/-- **Theorem 1c (Faithful Embedding of Static Operations into Trajectory Operators):**
    Whenever the time domain has at least one instant `t₀`, distinct static operations
    produce distinct lifted trajectory operators. -/
theorem liftOp1_injective {τ : Type u} {α β : Type v} (t₀ : τ) {op₁ op₂ : α → β}
    (h : liftOp1 (τ := τ) op₁ = liftOp1 (τ := τ) op₂) : op₁ = op₂ := by
  funext a
  exact congrFun (congrFun h (constTraj a)) t₀

theorem liftOp2_injective {τ : Type u} {α β γ : Type v} (t₀ : τ) {op₁ op₂ : α → β → γ}
    (h : liftOp2 (τ := τ) op₁ = liftOp2 (τ := τ) op₂) : op₁ = op₂ := by
  funext a b
  exact congrFun (congrFun (congrFun h (constTraj a)) (constTraj b)) t₀

theorem liftOp1_comp {τ : Type u} {α β γ : Type v} (g : β → γ) (f : α → β) (x : τ → α) :
    liftOp1 g (liftOp1 f x) = liftOp1 (fun a => g (f a)) x := rfl

theorem liftOp2_assoc {τ : Type u} {α : Type v} (op : α → α → α)
    (hassoc : ∀ a b c : α, op (op a b) c = op a (op b c)) (f g h : τ → α) :
    liftOp2 op (liftOp2 op f g) h = liftOp2 op f (liftOp2 op g h) := by
  funext t
  exact hassoc (f t) (g t) (h t)

theorem liftOp2_comm {τ : Type u} {α β : Type v} (op : α → α → β)
    (hcomm : ∀ a b : α, op a b = op b a) (f g : τ → α) :
    liftOp2 op f g = liftOp2 op g f := by
  funext t
  exact hcomm (f t) (g t)

-- Pointwise & Uniform Continuity on `Rat → Rat` (and 4D `Rat → QuatQ`):

/-- Exact bridge to `ToN.Math.Limits.LimAt`: `ContinuousAt f a ↔ LimAt f a (f a)`. -/
theorem continuousAt_iff_limAt (f : Rat → Rat) (a : Rat) :
    ContinuousAt f a ↔ LimAt f a (f a) := by
  constructor
  · intro hc ε hε
    rcases hc ε hε with ⟨δ, hδ, hmod⟩
    exact ⟨δ, hδ, fun x _ hlt => hmod x hlt⟩
  · intro hl ε hε
    rcases hl ε hε with ⟨δ, hδ, hmod⟩
    refine ⟨δ, hδ, fun x hlt => ?_⟩
    by_cases hxa : x = a
    · subst hxa; unfold ratAbs; split <;> grind
    · have hpos : (0 : Rat) < ratAbs (x - a) := by unfold ratAbs; split <;> grind
      exact hmod x hpos hlt

theorem continuous_of_unifContinuous {f : Rat → Rat} (hf : UnifContinuous f) :
    Continuous f := by
  intro a ε hε
  rcases hf ε hε with ⟨δ, hδ, hmod⟩
  exact ⟨δ, hδ, fun x hlt => hmod x a hlt⟩

theorem continuous_id : Continuous (fun x => x) :=
  fun _ ε hε => ⟨ε, hε, fun _ hlt => hlt⟩

theorem unifContinuous_id : UnifContinuous (fun x => x) :=
  fun ε hε => ⟨ε, hε, fun _ _ hlt => hlt⟩

theorem continuous_const (c : Rat) : Continuous (fun _ => c) :=
  fun _ _ hε => ⟨1, by grind, fun _ _ => by unfold ratAbs; split <;> grind⟩

theorem unifContinuous_const (c : Rat) : UnifContinuous (fun _ => c) :=
  fun _ hε => ⟨1, by grind, fun _ _ _ => by unfold ratAbs; split <;> grind⟩

theorem continuousAt_comp {g f : Rat → Rat} {a : Rat}
    (hg : ContinuousAt g (f a)) (hf : ContinuousAt f a) :
    ContinuousAt (fun t => g (f t)) a := by
  intro ε hε
  rcases hg ε hε with ⟨η, hη, hmodg⟩
  rcases hf η hη with ⟨δ, hδ, hmodf⟩
  exact ⟨δ, hδ, fun x hlt => hmodg (f x) (hmodf x hlt)⟩

/-- **Theorem 1d (EXACT CONTINUITY PRESERVATION IFF — Unary Static Lifts):**
    Lifting a unary static op `op : Rat → Rat` preserves pointwise continuity of
    trajectories IF AND ONLY IF `op` itself is continuous! -/
theorem liftOp1_preserves_continuous_iff (op : Rat → Rat) :
    (∀ f : Rat → Rat, Continuous f → Continuous (liftOp1 op f)) ↔ Continuous op := by
  constructor
  · intro h
    exact h (fun t => t) continuous_id
  · intro hop f hf a
    exact continuousAt_comp (g := op) (f := f) (hop (f a)) (hf a)

/-- **Theorem 1e (EXACT UNIFORM CONTINUITY PRESERVATION IFF — Unary Static Lifts):**
    Lifting a unary static op `op : Rat → Rat` preserves uniform continuity of
    trajectories IF AND ONLY IF `op` itself is uniformly continuous! -/
theorem liftOp1_preserves_unifContinuous_iff (op : Rat → Rat) :
    (∀ f : Rat → Rat, UnifContinuous f → UnifContinuous (liftOp1 op f)) ↔ UnifContinuous op := by
  constructor
  · intro h
    exact h (fun t => t) unifContinuous_id
  · intro hop f hf ε hε
    rcases hop ε hε with ⟨η, hη, hmodop⟩
    rcases hf η hη with ⟨δ, hδ, hmodf⟩
    exact ⟨δ, hδ, fun x y hlt => hmodop (f x) (f y) (hmodf x y hlt)⟩

/-- **Theorem 1f (Binary Static Lifts Preserve Continuity):** -/
theorem liftOp2_preserves_continuous {op : Rat → Rat → Rat} (hop : Continuous2 op)
    {f g : Rat → Rat} (hf : Continuous f) (hg : Continuous g) :
    Continuous (liftOp2 op f g) := by
  intro a ε hε
  rcases hop (f a) (g a) ε hε with ⟨η, hη, hmodop⟩
  rcases hf a η hη with ⟨δ₁, hδ₁, hmodf⟩
  rcases hg a η hη with ⟨δ₂, hδ₂, hmodg⟩
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x hlt => ?_⟩
  have h1 : ratAbs (x - a) < δ₁ := by simp only [δ] at hlt; split at hlt <;> grind
  have h2 : ratAbs (x - a) < δ₂ := by simp only [δ] at hlt; split at hlt <;> grind
  exact hmodop (f x) (g x) (hmodf x h1) (hmodg x h2)

theorem continuous_neg {f : Rat → Rat} (hf : Continuous f) :
    Continuous (fun t => -f t) := by
  intro a ε hε
  rcases hf a ε hε with ⟨δ, hδ, hmod⟩
  refine ⟨δ, hδ, fun x hlt => ?_⟩
  have hsp : -f x - -f a = -(f x - f a) := by grind
  rw [hsp, ratAbs_neg]
  exact hmod x hlt

theorem continuous2_add : Continuous2 (fun x y => x + y) := by
  intro a b ε hε
  refine ⟨ε / 2, by grind, fun x y hx hy => ?_⟩
  have hsp : x + y - (a + b) = (x - a) + (y - b) := by grind
  rw [hsp]
  have htri := ratAbs_tri (x - a) (y - b)
  grind

theorem continuous2_sub : Continuous2 (fun x y => x - y) := by
  intro a b ε hε
  refine ⟨ε / 2, by grind, fun x y hx hy => ?_⟩
  have hsp : x - y - (a - b) = (x - a) + -(y - b) := by grind
  rw [hsp]
  have htri := ratAbs_tri (x - a) (-(y - b))
  rw [ratAbs_neg] at htri
  grind

theorem continuous2_mul : Continuous2 (fun x y => x * y) := by
  intro a b ε hε
  let M : Rat := ratAbs a + ratAbs b + 1
  have hM : (0 : Rat) < M := by
    have := ratAbs_nonneg a; have := ratAbs_nonneg b; simp only [M]; grind
  let δ₁ : Rat := ε / (2 * (M + 1))
  have hδ₁ : (0 : Rat) < δ₁ := rat_div_pos hε (by grind)
  let δ : Rat := if δ₁ ≤ 1 then δ₁ else 1
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x y hx hy => ?_⟩
  have hx1 : ratAbs (x - a) < 1 := by simp only [δ] at hx; split at hx <;> grind
  have hxδ : ratAbs (x - a) < δ₁ := by simp only [δ] at hx; split at hx <;> grind
  have hyδ : ratAbs (y - b) < δ₁ := by simp only [δ] at hy; split at hy <;> grind
  have hxb : ratAbs x ≤ M + 1 := by
    have hsp : x = (x - a) + a := by grind
    have htri := ratAbs_tri (x - a) a
    rw [← hsp] at htri
    have := ratAbs_nonneg b
    simp only [M]; grind
  have hbb : ratAbs b ≤ M + 1 := by
    have := ratAbs_nonneg a; simp only [M]; grind
  have hsp : x * y - a * b = x * (y - b) + (x - a) * b := by grind
  rw [hsp]
  have htri := ratAbs_tri (x * (y - b)) ((x - a) * b)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have hM1 : (0 : Rat) < M + 1 := by grind
  have p1 : ratAbs x * ratAbs (y - b) < (M + 1) * δ₁ := by
    have hle := Rat.mul_le_mul_of_nonneg_right hxb (ratAbs_nonneg (y - b))
    have hlt := Rat.mul_lt_mul_of_pos_left hyδ hM1
    grind
  have p2 : ratAbs (x - a) * ratAbs b < δ₁ * (M + 1) := by
    have hle := Rat.mul_le_mul_of_nonneg_left hbb (ratAbs_nonneg (x - a))
    have hlt := Rat.mul_lt_mul_of_pos_right hxδ hM1
    grind
  have hM1_ne : M + 1 ≠ 0 := by grind
  have hc1 : (M + 1) * δ₁ = ε / 2 := by simp only [δ₁]; grind
  have hc2 : δ₁ * (M + 1) = ε / 2 := by simp only [δ₁]; grind
  grind

/-- Static arithmetic ops `+`, `-`, `*` dissolve cleanly into continuous trajectory operators. -/
theorem liftOp2_add_continuous {f g : Rat → Rat} (hf : Continuous f) (hg : Continuous g) :
    Continuous (liftOp2 (· + ·) f g) :=
  liftOp2_preserves_continuous continuous2_add hf hg

theorem liftOp2_sub_continuous {f g : Rat → Rat} (hf : Continuous f) (hg : Continuous g) :
    Continuous (liftOp2 (· - ·) f g) :=
  liftOp2_preserves_continuous continuous2_sub hf hg

theorem liftOp2_mul_continuous {f g : Rat → Rat} (hf : Continuous f) (hg : Continuous g) :
    Continuous (liftOp2 (· * ·) f g) :=
  liftOp2_preserves_continuous continuous2_mul hf hg

/-- Static 4D quaternion operations `qConj`, `qAdd`, `qMul` dissolve into continuous
    quaternion trajectory operators. -/
theorem liftOp1_qConj_continuous {f : Rat → QuatQ} (hf : QContinuous f) :
    QContinuous (liftOp1 qConj f) :=
  ⟨hf.1, continuous_neg hf.2.1, continuous_neg hf.2.2.1, continuous_neg hf.2.2.2⟩

theorem liftOp2_qAdd_continuous {f g : Rat → QuatQ} (hf : QContinuous f) (hg : QContinuous g) :
    QContinuous (liftOp2 qAdd f g) :=
  ⟨liftOp2_add_continuous hf.1 hg.1,
   liftOp2_add_continuous hf.2.1 hg.2.1,
   liftOp2_add_continuous hf.2.2.1 hg.2.2.1,
   liftOp2_add_continuous hf.2.2.2 hg.2.2.2⟩

theorem liftOp2_qMul_continuous {f g : Rat → QuatQ} (hf : QContinuous f) (hg : QContinuous g) :
    QContinuous (liftOp2 qMul f g) := by
  have cadd : ∀ {u v : Rat → Rat}, Continuous u → Continuous v → Continuous (fun t => u t + v t) :=
    fun hu hv => liftOp2_add_continuous hu hv
  have csub : ∀ {u v : Rat → Rat}, Continuous u → Continuous v → Continuous (fun t => u t - v t) :=
    fun hu hv => liftOp2_sub_continuous hu hv
  have cmul : ∀ {u v : Rat → Rat}, Continuous u → Continuous v → Continuous (fun t => u t * v t) :=
    fun hu hv => liftOp2_mul_continuous hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact csub (csub (csub (cmul hf.1 hg.1) (cmul hf.2.1 hg.2.1))
          (cmul hf.2.2.1 hg.2.2.1)) (cmul hf.2.2.2 hg.2.2.2)
  · exact csub (cadd (cadd (cmul hf.1 hg.2.1) (cmul hf.2.1 hg.1))
          (cmul hf.2.2.1 hg.2.2.2)) (cmul hf.2.2.2 hg.2.2.1)
  · exact cadd (cadd (csub (cmul hf.1 hg.2.2.1) (cmul hf.2.1 hg.2.2.2))
          (cmul hf.2.2.1 hg.1)) (cmul hf.2.2.2 hg.2.1)
  · exact cadd (csub (cadd (cmul hf.1 hg.2.2.2) (cmul hf.2.1 hg.2.2.1))
          (cmul hf.2.2.1 hg.2.1)) (cmul hf.2.2.2 hg.1)

-- Honest Boundary #1: Discontinuous Static Snapping & Zero-Horizon Pole Break Continuity!

/-- Static threshold snap: `1` for `x ≥ 1/2`, `0` for `x < 1/2`. -/
def thresholdOp (x : Rat) : Rat :=
  if (1 / 2 : Rat) ≤ x then 1 else 0

/-- **Theorem 1g (HONEST BOUNDARY #1a — Discontinuous Static Snapping Breaks Continuity):**
    Lifting `thresholdOp` onto the smooth identity trajectory `t ↦ t` destroys continuity
    at `t = 1/2`! -/
theorem thresholdOp_not_continuousAt_half : ¬ ContinuousAt thresholdOp (1 / 2) := by
  intro hc
  rcases hc (1 / 2) (by grind) with ⟨δ, hδ, hmod⟩
  let x : Rat := 1 / 2 - δ / 2
  have hdist : ratAbs (x - 1 / 2) < δ := by
    simp only [x]; unfold ratAbs; split <;> grind
  have hjump := hmod x hdist
  have hfx : thresholdOp x = 0 := by
    unfold thresholdOp; simp only [x]
    have hlt : ¬ ((1 / 2 : Rat) ≤ 1 / 2 - δ / 2) := by grind
    simp [hlt]
  have hfh : thresholdOp (1 / 2) = 1 := by
    unfold thresholdOp; simp
  rw [hfx, hfh] at hjump
  unfold ratAbs at hjump; split at hjump <;> grind

theorem discontinuous_lift_breaks_continuity :
    ¬ Continuous (liftOp1 thresholdOp (fun t => t)) :=
  fun h => thresholdOp_not_continuousAt_half (h (1 / 2))

theorem discontinuous_lift_breaks_unifContinuous :
    ¬ UnifContinuous (liftOp1 thresholdOp (fun t => t)) :=
  fun h => discontinuous_lift_breaks_continuity (continuous_of_unifContinuous h)

/-- Direct link to `ToN.Math.Halting.threshold_not_uniformlyContinuous`: lifting the snapped
    threshold negation lens onto the identity trajectory on `[0, 1]` breaks uniform continuity. -/
theorem halting_threshold_lift_breaks_unifContinuous :
    ¬ ToN.Math.Halting.UniformlyContinuous
        (liftOp1 (snappedNeg tZero tOne halfLens) (fun t : Truth01 => t)) :=
  ToN.Math.Halting.threshold_not_uniformlyContinuous

/-- Static reciprocal operation `x ↦ 1 / x`. -/
def invOp (x : Rat) : Rat := (1 : Rat) / x

/-- **Theorem 1h (HONEST BOUNDARY #1b — Reciprocal `1/x` Breaks Irreparably at the Zero Horizon):**
    No matter what value `c` is assigned at `x = 0` (including Lean's total `1/0 = 0`),
    `1/x` cannot be continuous at `0` — proved directly from `ToN.Math.Limits.inv_no_limAtRight_zero`! -/
theorem inv_no_continuous_extension (c : Rat) :
    ¬ ContinuousAt (fun x => if x = 0 then c else invOp x) 0 := by
  intro hc
  have hlim : LimAtRight invOp 0 c := by
    intro ε hε
    rcases hc ε hε with ⟨δ, hδ, hmod⟩
    refine ⟨δ, hδ, fun x hpos hlt => ?_⟩
    have hdist : ratAbs (x - 0) < δ := by unfold ratAbs; split <;> grind
    have hres := hmod x hdist
    have hne : x ≠ 0 := by grind
    dsimp only at hres
    simp only [hne, ite_false, ite_true] at hres
    exact hres
  exact ToN.Math.Limits.inv_no_limAtRight_zero ⟨c, hlim⟩

theorem inv_not_continuous_at_zero : ¬ ContinuousAt invOp 0 := by
  intro hc
  have hlim : LimAtRight invOp 0 (invOp 0) := by
    intro ε hε
    rcases hc ε hε with ⟨δ, hδ, hmod⟩
    exact ⟨δ, hδ, fun x hpos hlt => hmod x (by unfold ratAbs; split <;> grind)⟩
  exact ToN.Math.Limits.inv_no_limAtRight_zero ⟨invOp 0, hlim⟩

/-- Away from the zero horizon (`a ≠ 0`), reciprocal `1/x` IS continuous everywhere. -/
theorem inv_continuousAt_nonzero (a : Rat) (ha : a ≠ 0) : ContinuousAt invOp a := by
  intro ε hε
  have ha_pos : (0 : Rat) < ratAbs a := by unfold ratAbs; split <;> grind
  let δ₁ : Rat := ratAbs a / 2
  let δ₂ : Rat := ε * (ratAbs a * ratAbs a) / 2
  have hδ₁ : (0 : Rat) < δ₁ := by simp only [δ₁]; grind
  have hδ₂ : (0 : Rat) < δ₂ := by
    have hsq : (0 : Rat) < ratAbs a * ratAbs a := Rat.mul_pos ha_pos ha_pos
    have hprod : (0 : Rat) < ε * (ratAbs a * ratAbs a) := Rat.mul_pos hε hsq
    simp only [δ₂]; grind
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x hlt => ?_⟩
  have hlt1 : ratAbs (x - a) < δ₁ := by simp only [δ] at hlt; split at hlt <;> grind
  have hlt2 : ratAbs (x - a) < δ₂ := by simp only [δ] at hlt; split at hlt <;> grind
  have hax : ratAbs a / 2 < ratAbs x := by
    have hsp : a = (a - x) + x := by grind
    have htri := ratAbs_tri (a - x) x
    rw [← hsp, ratAbs_sub_comm a x] at htri
    simp only [δ₁] at hlt1; grind
  have hx_pos : (0 : Rat) < ratAbs x := by grind
  have hx_ne : x ≠ 0 := by unfold ratAbs at hx_pos; split at hx_pos <;> grind
  have hdiff : invOp x - invOp a = (a - x) / (x * a) := by
    unfold invOp; grind
  have hden_pos : (0 : Rat) < ratAbs (x * a) := by
    rw [ratAbs_mul]; exact Rat.mul_pos hx_pos ha_pos
  have hden_lo : ratAbs a * ratAbs a / 2 < ratAbs x * ratAbs a := by
    have h := Rat.mul_lt_mul_of_pos_right hax ha_pos
    grind
  have hnum_lt : ratAbs (a - x) < ε * (ratAbs x * ratAbs a) := by
    have h1 : ratAbs (a - x) < ε * (ratAbs a * ratAbs a / 2) := by
      rw [ratAbs_sub_comm]; simp only [δ₂] at hlt2; grind
    have h2 : ε * (ratAbs a * ratAbs a / 2) < ε * (ratAbs x * ratAbs a) :=
      Rat.mul_lt_mul_of_pos_left hden_lo hε
    grind
  rw [hdiff]
  have hdiv_eq : ratAbs ((a - x) / (x * a)) = ratAbs (a - x) / ratAbs (x * a) := by
    have hxa_ne : x * a ≠ 0 := by grind
    have hmul : ((a - x) / (x * a)) * (x * a) = a - x := by grind
    have habs := congrArg ratAbs hmul
    rw [ratAbs_mul] at habs
    have hden_ne : ratAbs (x * a) ≠ 0 := by grind
    grind
  rw [hdiv_eq, ratAbs_mul]
  exact (rat_div_lt_iff (Rat.mul_pos hx_pos ha_pos)).mpr hnum_lt

-- =====================================================================
-- 2. STRICT ASYMMETRY — CALCULUS OPERATORS CANNOT COLLAPSE BACK TO
--    STATIC POINTWISE OPERATIONS (ZERO AXIOMS!)
-- =====================================================================

/-- An operator `T : (Rat → Rat) → (Rat → Rat)` is a **static pointwise lift**
    if it equals `liftOp1 op` for some static function `op : Rat → Rat`. -/
def IsPointwiseOp (T : (Rat → Rat) → (Rat → Rat)) : Prop :=
  ∃ op : Rat → Rat, T = liftOp1 op

/-- More generally, `T` is **snapshot-local** if `(T f)(t)` depends only on `(t, f t)`.
    Every static pointwise lift is snapshot-local (`isSnapshotLocal_of_isPointwiseOp`). -/
def IsSnapshotLocal (T : (Rat → Rat) → (Rat → Rat)) : Prop :=
  ∃ op : Rat → Rat → Rat, ∀ f : Rat → Rat, ∀ t : Rat, T f t = op t (f t)

theorem isSnapshotLocal_of_isPointwiseOp {T : (Rat → Rat) → (Rat → Rat)}
    (h : IsPointwiseOp T) : IsSnapshotLocal T := by
  rcases h with ⟨op, rfl⟩
  exact ⟨fun _ y => op y, fun _ _ => rfl⟩

/-- **Abstract Operator Asymmetry (ZERO Axioms — Pure Type Theory!):**
    ANY operator `T : (τ → α) → (τ → β)` that separates two trajectories sharing the exact
    same frozen snapshot at `t₀` (`f₁ t₀ = f₂ t₀`, yet `T f₁ t₀ ≠ T f₂ t₀`) CANNOT collapse
    to any snapshot-local function `op : τ → α → β` (nor to any pointwise static lift)! -/
theorem not_snapshotLocal_of_sep {τ : Type u} {α β : Type v}
    {T : (τ → α) → (τ → β)} {f₁ f₂ : τ → α} {t₀ : τ}
    (hagree : f₁ t₀ = f₂ t₀) (hdiff : T f₁ t₀ ≠ T f₂ t₀) :
    ¬ ∃ op : τ → α → β, ∀ f : τ → α, ∀ t : τ, T f t = op t (f t) := by
  rintro ⟨op, hop⟩
  have h1 := hop f₁ t₀
  have h2 := hop f₂ t₀
  rw [hagree] at h1
  exact hdiff (h1.trans h2.symm)

theorem not_pointwise_of_sep {τ : Type u} {α β : Type v}
    {T : (τ → α) → (τ → β)} {f₁ f₂ : τ → α} {t₀ : τ}
    (hagree : f₁ t₀ = f₂ t₀) (hdiff : T f₁ t₀ ≠ T f₂ t₀) :
    ¬ ∃ op : α → β, T = liftOp1 op := by
  rintro ⟨op, rfl⟩
  exact not_snapshotLocal_of_sep hagree hdiff ⟨fun _ y => op y, fun _ _ => rfl⟩

/-- Time-Shift operator `S_h`: advances a trajectory `f` forward by time step `h`. -/
def shiftOp (h : Rat) (f : Rat → Rat) : Rat → Rat :=
  fun t => f (t + h)

/-- Formal algebraic antiderivative auxiliary: divides coefficient at index `k` by `k + 1`. -/
def integPolyAux (k : Nat) : List Rat → List Rat
  | []      => []
  | c :: cs => (c / ((k + 1 : Nat) : Rat)) :: integPolyAux (k + 1) cs

/-- Exact formal polynomial integral `∫₀^t P(s) ds` (`integPoly [c₀, c₁, ...] = [0, c₀/1, c₁/2, ...]`). -/
def integPoly (P : List Rat) : List Rat :=
  0 :: integPolyAux 0 P

/-- **Theorem 2a (STRICT ASYMMETRY #1 — Time-Shift Cannot Collapse to a Static Pointwise Op):**
    For EVERY nonzero shift `h ≠ 0`, `shiftOp h` is NOT snapshot-local and NOT pointwise:
    `f₁(t) = 0` and `f₂(t) = t` share the exact same snapshot `0` at `t = 0`, yet
    `(S_h f₁)(0) = 0 ≠ h = (S_h f₂)(0)`! -/
theorem shift_not_snapshotLocal {h : Rat} (hh : h ≠ 0) : ¬ IsSnapshotLocal (shiftOp h) :=
  not_snapshotLocal_of_sep (f₁ := fun _ => 0) (f₂ := fun t => t) (t₀ := 0) rfl
    (by simp only [shiftOp]; grind)

theorem shift_not_pointwise {h : Rat} (hh : h ≠ 0) : ¬ IsPointwiseOp (shiftOp h) :=
  fun hp => shift_not_snapshotLocal hh (isSnapshotLocal_of_isPointwiseOp hp)

/-- **Theorem 2b (STRICT ASYMMETRY #2 — Derivative Cannot Collapse to a Static Pointwise Op):**
    Two polynomials `P₁ = []` (`0`) and `P₂ = [0, 1]` (`t`) share the exact same frozen
    snapshot `0` at `t = 0`, yet have distinct velocities `0 ≠ 1`! -/
theorem derivPoly_not_snapshotLocal :
    ¬ ∃ op : Rat → Rat → Rat, ∀ P : List Rat, ∀ t : Rat,
        evalPoly (derivPoly P) t = op t (evalPoly P t) := by
  rintro ⟨op, hop⟩
  have h1 := hop [] 0
  have h2 := hop [0, 1] 0
  have hp1 : evalPoly [] 0 = (0 : Rat) := rfl
  have hp2 : evalPoly [0, 1] 0 = (0 : Rat) := by simp only [evalPoly]; grind
  have hd1 : evalPoly (derivPoly []) 0 = (0 : Rat) := rfl
  have hd2 : evalPoly (derivPoly [0, 1]) 0 = (1 : Rat) := by
    simp only [derivPoly, derivPolyAux, evalPoly]; grind
  rw [hp1, hd1] at h1
  rw [hp2, hd2] at h2
  grind

theorem deriv_not_snapshotLocal (D : (Rat → Rat) → (Rat → Rat))
    (hD : ∀ (f : Rat → Rat) (a f' : Rat), HasDerivAt f a f' → D f a = f') :
    ¬ IsSnapshotLocal D :=
  not_snapshotLocal_of_sep (f₁ := fun _ => 0) (f₂ := fun t => t) (t₀ := 0) rfl (by
    rw [hD (fun _ => 0) 0 0 (hasDerivAt_const 0 0), hD (fun t => t) 0 1 (hasDerivAt_id 0)]
    grind)

theorem deriv_not_pointwise (D : (Rat → Rat) → (Rat → Rat))
    (hD : ∀ (f : Rat → Rat) (a f' : Rat), HasDerivAt f a f' → D f a = f') :
    ¬ IsPointwiseOp D :=
  fun hp => deriv_not_snapshotLocal D hD (isSnapshotLocal_of_isPointwiseOp hp)

/-- **Theorem 2c (STRICT ASYMMETRY #3 — Integral Cannot Collapse to a Static Pointwise Op):**
    Two polynomials `P₁ = []` (`0`) and `P₂ = [1, -1]` (`1 - t`) share the exact same
    frozen snapshot `0` at `t = 1`, yet their accumulated histories on `[0, 1]` differ
    (`0 ≠ 1/2`)! -/
theorem integPoly_not_snapshotLocal :
    ¬ ∃ op : Rat → Rat → Rat, ∀ P : List Rat, ∀ t : Rat,
        evalPoly (integPoly P) t = op t (evalPoly P t) := by
  rintro ⟨op, hop⟩
  have h1 := hop [] 1
  have h2 := hop [1, -1] 1
  have hp1 : evalPoly [] 1 = (0 : Rat) := rfl
  have hp2 : evalPoly [1, -1] 1 = (0 : Rat) := by simp only [evalPoly]; grind
  have hi1 : evalPoly (integPoly []) 1 = (0 : Rat) := by
    simp only [integPoly, integPolyAux, evalPoly]; grind
  have hi2 : evalPoly (integPoly [1, -1]) 1 = (1 / 2 : Rat) := by
    simp only [integPoly, integPolyAux, evalPoly]; grind
  rw [hp1, hi1] at h1
  rw [hp2, hi2] at h2
  grind

theorem integ_not_snapshotLocal (I : (Rat → Rat) → (Rat → Rat))
    (hI : ∀ (P : List Rat) (t : Rat), I (evalPoly P) t = evalPoly (integPoly P) t) :
    ¬ IsSnapshotLocal I := by
  rintro ⟨op, hop⟩
  apply integPoly_not_snapshotLocal
  refine ⟨op, fun P t => ?_⟩
  rw [← hI P t]
  exact hop (evalPoly P) t

theorem integ_not_pointwise (I : (Rat → Rat) → (Rat → Rat))
    (hI : ∀ (P : List Rat) (t : Rat), I (evalPoly P) t = evalPoly (integPoly P) t) :
    ¬ IsPointwiseOp I :=
  fun hp => integ_not_snapshotLocal I hI (isSnapshotLocal_of_isPointwiseOp hp)

-- =====================================================================
-- 3. WHY `D` AND `∫` ARE NON-ARBITRARY:
--    TIME-SHIFT GENERATOR (`S_h = exp(hD)`), HEISENBERG `[D, X] = Id`,
--    TELESCOPING, RIEMANN INTEGRAL, CONSTRUCTIVE FTC & CONSERVATION ENGINE
-- =====================================================================

-- 3A. Time-Shift Group & Time-Shift Invariance of Differentiation:

/-- **Theorem 3a (Time-Shift Group Laws):** -/
theorem shiftOp_zero : shiftOp 0 = fun f => f := by
  funext f t; simp only [shiftOp]; grind

theorem shiftOp_comp (h₁ h₂ : Rat) (f : Rat → Rat) :
    shiftOp h₁ (shiftOp h₂ f) = shiftOp (h₁ + h₂) f := by
  funext t; simp only [shiftOp]; congr 1; grind

theorem shiftOp_inv_right (h : Rat) (f : Rat → Rat) :
    shiftOp h (shiftOp (-h) f) = f := by
  funext t; simp only [shiftOp]; congr 1; grind

theorem shiftOp_inv_left (h : Rat) (f : Rat → Rat) :
    shiftOp (-h) (shiftOp h f) = f := by
  funext t; simp only [shiftOp]; congr 1; grind

/-- **Theorem 3b (Time-Shift Invariance — `D ∘ S_h = S_h ∘ D`):**
    Shifting a trajectory in time commutes identically with taking its derivative! -/
theorem deriv_comm_shift (f : Rat → Rat) (a h f' : Rat) :
    HasDerivAt (shiftOp h f) a f' ↔ HasDerivAt f (a + h) f' := by
  constructor <;> intro hd
  · refine limAt_congr ⟨1, by grind, fun δ _ _ => ?_⟩ hd
    simp only [shiftOp]
    have heq : a + δ + h = a + h + δ := by grind
    rw [heq]
  · refine limAt_congr ⟨1, by grind, fun δ _ _ => ?_⟩ hd
    simp only [shiftOp]
    have heq : a + h + δ = a + δ + h := by grind
    rw [heq]

theorem deriv_comm_shift_poly (P : List Rat) (t h : Rat) :
    HasDerivAt (shiftOp h (evalPoly P)) t (shiftOp h (evalPoly (derivPoly P)) t) :=
  (deriv_comm_shift (evalPoly P) t h (evalPoly (derivPoly P) (t + h))).mpr
    (limit_poly_eq_derivPoly P (t + h))

-- 3B. Exact Operator Exponential (`S_h = exp(hD)` on EVERY polynomial!):

/-- **Theorem 3c (EXACT OPERATOR EXPONENTIAL — `S_h = exp(hD)` ON EVERY POLYNOMIAL!):**
    For EVERY polynomial `P` and EVERY shift `h` and time `t`:
    `∑_{k=0}^{P.length} (h^k / k!) · (D^k P)(t) = P(t + h)` —
    proving `D` is not an arbitrary rule, but literally the logarithmic generator of
    time-translation (`S_h = exp(hD)`)! -/
theorem shift_eq_exp_deriv_poly (P : List Rat) (h t : Rat) :
    expDerivPoly P h t = shiftOp h (evalPoly P) t := by
  induction P with
  | nil =>
      simp only [expDerivPoly, shiftOp, List.length_nil, sumFirst, iterDerivPoly, evalPoly]
      grind
  | cons c cs ih =>
      unfold expDerivPoly
      simp only [List.length_cons]
      rw [sumFirst_shift]
      have hterm0 : (ratPow h 0 / (fact 0 : Rat)) * evalPoly (iterDerivPoly 0 (c :: cs)) t =
          c + t * evalPoly cs t := by
        simp only [ratPow, fact, iterDerivPoly, evalPoly]
        have hf0 : ((1 : Nat) : Rat) = 1 := rfl
        rw [hf0]; grind
      rw [hterm0]
      have hstep :
          sumFirst
            (fun m => (ratPow h (m + 1) / (fact (m + 1) : Rat)) *
              evalPoly (iterDerivPoly (m + 1) (c :: cs)) t)
            (cs.length + 1) =
          sumFirst
            (fun m =>
              h * ((ratPow h m / (fact m : Rat)) * evalPoly (iterDerivPoly m cs) t) +
              t * ((ratPow h (m + 1) / (fact (m + 1) : Rat)) *
                evalPoly (iterDerivPoly (m + 1) cs) t))
            (cs.length + 1) := by
        apply sumFirst_congr
        intro m _
        rw [evalPoly_iterDerivPoly_cons]
        have hfac : ((fact (m + 1) : Nat) : Rat) =
            ((m + 1 : Nat) : Rat) * ((fact m : Nat) : Rat) := by
          simp only [fact, Rat.natCast_mul]
        have hm1_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) :=
          Rat.natCast_pos.mpr (Nat.succ_pos m)
        have hfm_pos : (0 : Rat) < ((fact m : Nat) : Rat) :=
          Rat.natCast_pos.mpr (fact_pos m)
        have hm1_ne : ((m + 1 : Nat) : Rat) ≠ 0 := by grind
        have hfm_ne : ((fact m : Nat) : Rat) ≠ 0 := by grind
        have hcancel :
            (ratPow h (m + 1) / (fact (m + 1) : Rat)) * ((m + 1 : Nat) : Rat) =
            h * (ratPow h m / (fact m : Rat)) := by
          rw [ratPow_succ, hfac]
          grind
        grind
      rw [hstep, sumFirst_add_fn, sumFirst_mul_left, sumFirst_mul_left]
      have hnil : evalPoly (iterDerivPoly (cs.length + 1) cs) t = 0 := by
        rw [iterDerivPoly_eq_nil_of_ge (Nat.le_succ cs.length)]; rfl
      have hcs_shift :
          t * evalPoly cs t +
          t * sumFirst
            (fun m => (ratPow h (m + 1) / (fact (m + 1) : Rat)) *
              evalPoly (iterDerivPoly (m + 1) cs) t)
            (cs.length + 1) =
          t * expDerivPoly cs h t := by
        have hfull :
            sumFirst
              (fun k => (ratPow h k / (fact k : Rat)) * evalPoly (iterDerivPoly k cs) t)
              (cs.length + 2) =
            evalPoly cs t +
            sumFirst
              (fun m => (ratPow h (m + 1) / (fact (m + 1) : Rat)) *
                evalPoly (iterDerivPoly (m + 1) cs) t)
              (cs.length + 1) := by
          rw [sumFirst_shift]
          have h0 : (ratPow h 0 / (fact 0 : Rat)) * evalPoly (iterDerivPoly 0 cs) t =
              evalPoly cs t := by
            simp only [ratPow, fact, iterDerivPoly]
            have hf0 : ((1 : Nat) : Rat) = 1 := rfl
            rw [hf0]; grind
          rw [h0]
        have htop :
            sumFirst
              (fun k => (ratPow h k / (fact k : Rat)) * evalPoly (iterDerivPoly k cs) t)
              (cs.length + 2) =
            expDerivPoly cs h t := by
          change sumFirst
              (fun k => (ratPow h k / (fact k : Rat)) * evalPoly (iterDerivPoly k cs) t)
              ((cs.length + 1) + 1) = expDerivPoly cs h t
          simp only [sumFirst, expDerivPoly, hnil]
          grind
        grind
      change c + t * evalPoly cs t +
        (h * expDerivPoly cs h t +
          t * sumFirst
            (fun m => (ratPow h (m + 1) / (fact (m + 1) : Rat)) *
              evalPoly (iterDerivPoly (m + 1) cs) t)
            (cs.length + 1)) = shiftOp h (evalPoly (c :: cs)) t
      have hrearr :
          c + t * evalPoly cs t +
          (h * expDerivPoly cs h t +
            t * sumFirst
              (fun m => (ratPow h (m + 1) / (fact (m + 1) : Rat)) *
                evalPoly (iterDerivPoly (m + 1) cs) t)
              (cs.length + 1)) =
          c + (t + h) * expDerivPoly cs h t := by grind
      rw [hrearr, ih]
      simp only [shiftOp, evalPoly]

/-- All higher-order truncations `N ≥ P.length` agree identically with `P(t + h)` because
    `D^k P = 0` for `k ≥ P.length`. -/
theorem expDerivPoly_ge_length (P : List Rat) (h t : Rat) {N : Nat} (hN : P.length ≤ N) :
    sumFirst (fun k => (ratPow h k / (fact k : Rat)) * evalPoly (iterDerivPoly k P) t) (N + 1) =
      shiftOp h (evalPoly P) t := by
  have hd : N + 1 = (P.length + 1) + (N - P.length) := by omega
  rw [hd, sumFirst_add]
  have htail :
      sumFirst (fun j => (ratPow h (P.length + 1 + j) / (fact (P.length + 1 + j) : Rat)) *
        evalPoly (iterDerivPoly (P.length + 1 + j) P) t) (N - P.length) = 0 := by
    have hz : sumFirst (fun _ => (0 : Rat)) (N - P.length) = 0 := by
      rw [sumFirst_const]; grind
    rw [← hz]
    apply sumFirst_congr
    intro j _
    rw [iterDerivPoly_eq_nil_of_ge (by omega)]
    simp only [evalPoly]; grind
  rw [htail]
  change expDerivPoly P h t + 0 = shiftOp h (evalPoly P) t
  rw [shift_eq_exp_deriv_poly]; grind

-- 3C. Heisenberg / Weyl Canonical Commutator `[D, X] = Id`:

/-- Position (multiplication-by-`t`) operator on trajectories: `(X f)(t) = t · f(t)`. -/
def mulXOp (f : Rat → Rat) : Rat → Rat :=
  fun t => t * f t

/-- Position operator on polynomial coefficient lists: `X(P) = 0 :: P`. -/
def mulXPoly (P : List Rat) : List Rat :=
  0 :: P

theorem evalPoly_mulXPoly (P : List Rat) (t : Rat) :
    evalPoly (mulXPoly P) t = t * evalPoly P t := by
  simp only [mulXPoly, evalPoly]; grind

/-- **Theorem 3d (HEISENBERG / WEYL COMMUTATOR ON POLYNOMIALS — `[D, X] = Id`):**
    For EVERY polynomial `P` and EVERY `t`, `(D ∘ X - X ∘ D)(P)(t) = P(t)`! -/
theorem heisenberg_commutator_poly (P : List Rat) (t : Rat) :
    evalPoly (derivPoly (mulXPoly P)) t - evalPoly (mulXPoly (derivPoly P)) t =
      evalPoly P t := by
  simp only [mulXPoly]
  rw [evalPoly_derivPoly_cons]
  simp only [evalPoly]
  grind

/-- **Theorem 3e (HEISENBERG / WEYL COMMUTATOR FOR ALL DIFFERENTIABLE FUNCTIONS):**
    Directly from Leibniz's product rule, `D(X f)(t) = f(t) + t · (D f)(t)`, so
    `(D ∘ X - X ∘ D)(f)(t) = f(t)`! -/
theorem hasDerivAt_mulX {f : Rat → Rat} {t f' : Rat} (hf : HasDerivAt f t f') :
    HasDerivAt (mulXOp f) t (f t + t * f') := by
  have h := hasDerivAt_mul (hasDerivAt_id t) hf
  have hval : 1 * f t + t * f' = f t + t * f' := by grind
  rw [hval] at h
  exact h

theorem heisenberg_commutator_deriv {f : Rat → Rat} {t f' dxf : Rat}
    (hf : HasDerivAt f t f') (hdxf : HasDerivAt (mulXOp f) t dxf) :
    dxf - t * f' = f t := by
  have heq := hasDerivAt_unique hdxf (hasDerivAt_mulX hf)
  grind

-- 3D. Exact Inverse Pair (`D` ↔ `∫`), Telescoping, Continuous Riemann Integral,
--     Constructive FTC & Zero-Velocity Conservation Engine:

private theorem derivPolyAux_integPolyAux (k : Nat) (P : List Rat) :
    derivPolyAux (k + 1) (integPolyAux k P) = P := by
  induction P generalizing k with
  | nil => rfl
  | cons c cs ih =>
      simp only [integPolyAux, derivPolyAux]
      have hk_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) :=
        Rat.natCast_pos.mpr (Nat.succ_pos k)
      have hk_ne : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
      have hhead : ((k + 1 : Nat) : Rat) * (c / ((k + 1 : Nat) : Rat)) = c := by grind
      rw [hhead, ih (k + 1)]

private theorem integPolyAux_derivPolyAux (k : Nat) (cs : List Rat) :
    integPolyAux k (derivPolyAux (k + 1) cs) = cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c rest ih =>
      simp only [derivPolyAux, integPolyAux]
      have hk_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) :=
        Rat.natCast_pos.mpr (Nat.succ_pos k)
      have hk_ne : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
      have hhead : (((k + 1 : Nat) : Rat) * c) / ((k + 1 : Nat) : Rat) = c := by grind
      rw [hhead, ih (k + 1)]

/-- **Theorem 3g (Exact Polynomial Inverse Pair — `D (∫ P) = P`):** -/
theorem deriv_integPoly (P : List Rat) : derivPoly (integPoly P) = P :=
  derivPolyAux_integPolyAux 0 P

/-- `∫ (D P)` recovers `P` identically up to zeroing its initial constant term `P[0]`. -/
theorem integPoly_derivPoly_cons (c : Rat) (cs : List Rat) :
    integPoly (derivPoly (c :: cs)) = 0 :: cs := by
  simp only [derivPoly, integPoly, integPolyAux_derivPolyAux]

theorem evalPoly_integPoly_zero (P : List Rat) : evalPoly (integPoly P) 0 = 0 := by
  simp only [integPoly, evalPoly]; grind

theorem evalPoly_integPoly_derivPoly (P : List Rat) (t : Rat) :
    evalPoly (integPoly (derivPoly P)) t = evalPoly P t - evalPoly P 0 := by
  cases P with
  | nil => simp only [derivPoly, integPoly, integPolyAux, evalPoly]; grind
  | cons c cs =>
      rw [integPoly_derivPoly_cons]
      simp only [evalPoly]; grind

/-- **Theorem 3h (Exact Algebraic FTC on Polynomials):** -/
theorem poly_ftc_algebraic (P : List Rat) (a b : Rat) :
    evalPoly (integPoly (derivPoly P)) b - evalPoly (integPoly (derivPoly P)) a =
      evalPoly P b - evalPoly P a := by
  rw [evalPoly_integPoly_derivPoly P b, evalPoly_integPoly_derivPoly P a]
  grind

-- Continuous Riemann Integral:

-- Polynomial Uniform Differentiability & Continuous-Algebraic Integral Equivalence:

/-- Every polynomial is bounded on every bounded interval `|x| ≤ R`. -/
theorem poly_bounded (P : List Rat) {R : Rat} (hR : 0 ≤ R) :
    ∃ B : Rat, 0 < B ∧ ∀ x : Rat, ratAbs x ≤ R → ratAbs (evalPoly P x) ≤ B := by
  induction P with
  | nil =>
      refine ⟨1, by grind, fun _ _ => ?_⟩
      simp only [evalPoly]; unfold ratAbs; split <;> grind
  | cons c cs ih =>
      rcases ih with ⟨B, hB, hmod⟩
      refine ⟨ratAbs c + R * B + 1, ?_, fun x hx => ?_⟩
      · have := ratAbs_nonneg c
        have := Rat.mul_nonneg hR (by grind : (0 : Rat) ≤ B)
        grind
      · simp only [evalPoly]
        have htri := ratAbs_tri c (x * evalPoly cs x)
        rw [ratAbs_mul] at htri
        have hprod : ratAbs x * ratAbs (evalPoly cs x) ≤ R * B :=
          rat_mul_le_mul (ratAbs_nonneg x) (ratAbs_nonneg _) hx (hmod x hx)
        grind

/-- Uniform differentiability with bounded derivative implies uniform continuity on `[a, b]`. -/
private theorem unifCont_of_uniformDeriv_bounded {Q Q' : Rat → Rat} {a b B : Rat}
    (hQ : HasUniformDeriv Q Q' a b) (hB : 0 < B)
    (hbd : ∀ x : Rat, a ≤ x → x ≤ b → ratAbs (Q' x) ≤ B) :
    ∀ ε : Rat, 0 < ε →
      ∃ δ : Rat, 0 < δ ∧
        ∀ x h : Rat, a ≤ x → x ≤ b → 0 < ratAbs h → ratAbs h < δ →
          ratAbs (Q (x + h) - Q x) < ε := by
  intro ε hε
  rcases hQ 1 (by grind) with ⟨δ₁, hδ₁, hmod⟩
  let δ₂ : Rat := ε / (B + 1)
  have hδ₂ : (0 : Rat) < δ₂ := rat_div_pos hε (by grind)
  let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
  refine ⟨δ, by simp only [δ]; split <;> grind, fun x h hax hxb hpos hlt => ?_⟩
  have hlt1 : ratAbs h < δ₁ := by simp only [δ] at hlt; split at hlt <;> grind
  have hlt2 : ratAbs h < δ₂ := by simp only [δ] at hlt; split at hlt <;> grind
  have hq := hmod x h hax hxb hpos hlt1
  have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
  have hqb : ratAbs ((Q (x + h) - Q x) / h) ≤ B + 1 := by
    have hsp : (Q (x + h) - Q x) / h = ((Q (x + h) - Q x) / h - Q' x) + Q' x := by grind
    have htri := ratAbs_tri ((Q (x + h) - Q x) / h - Q' x) (Q' x)
    rw [← hsp] at htri
    have hbx := hbd x hax hxb
    grind
  have heq : Q (x + h) - Q x = ((Q (x + h) - Q x) / h) * h := by grind
  rw [heq, ratAbs_mul]
  have h1 := Rat.mul_le_mul_of_nonneg_right hqb (ratAbs_nonneg h)
  have h2 := Rat.mul_lt_mul_of_pos_left hlt2 (by grind : (0 : Rat) < B + 1)
  have hc : (B + 1) * δ₂ = ε := by
    simp only [δ₂]
    have hB1 : B + 1 ≠ 0 := by grind
    grind
  grind

/-- **Theorem 3k (EVERY Polynomial Is Uniformly Differentiable on Every `[a, b]`):** -/
theorem poly_hasUniformDeriv (P : List Rat) (a b : Rat) :
    HasUniformDeriv (evalPoly P) (evalPoly (derivPoly P)) a b := by
  induction P with
  | nil =>
      intro ε hε
      refine ⟨1, by grind, fun _ _ _ _ _ _ => ?_⟩
      simp only [derivPoly, evalPoly]; unfold ratAbs; split <;> grind
  | cons c cs ih =>
      let M : Rat := ratAbs a + ratAbs b + 1
      have hM : (0 : Rat) < M := by
        have := ratAbs_nonneg a; have := ratAbs_nonneg b; simp only [M]; grind
      rcases poly_bounded (derivPoly cs) (by grind : (0 : Rat) ≤ M) with ⟨B, hB, hbd⟩
      have hbd_ab : ∀ x : Rat, a ≤ x → x ≤ b → ratAbs (evalPoly (derivPoly cs) x) ≤ B := by
        intro x hax hxb
        apply hbd x
        have ha : -ratAbs a ≤ a := by unfold ratAbs; split <;> grind
        have hb : b ≤ ratAbs b := by unfold ratAbs; split <;> grind
        have ha_nn := ratAbs_nonneg a
        have hb_nn := ratAbs_nonneg b
        simp only [M]; unfold ratAbs; split <;> grind
      have huc := unifCont_of_uniformDeriv_bounded ih hB hbd_ab
      intro ε hε
      rcases huc (ε / 2) (by grind) with ⟨δ₁, hδ₁, hmod₁⟩
      rcases ih (ε / (2 * M)) (rat_div_pos hε (by grind)) with ⟨δ₂, hδ₂, hmod₂⟩
      let δ : Rat := if δ₁ ≤ δ₂ then δ₁ else δ₂
      refine ⟨δ, by simp only [δ]; split <;> grind, fun x h hax hxb hpos hlt => ?_⟩
      have hlt1 : ratAbs h < δ₁ := by simp only [δ] at hlt; split at hlt <;> grind
      have hlt2 : ratAbs h < δ₂ := by simp only [δ] at hlt; split at hlt <;> grind
      have h1 := hmod₁ x h hax hxb hpos hlt1
      have h2 := hmod₂ x h hax hxb hpos hlt2
      have hxM : ratAbs x ≤ M := by
        have ha : -ratAbs a ≤ a := by unfold ratAbs; split <;> grind
        have hb : b ≤ ratAbs b := by unfold ratAbs; split <;> grind
        have ha_nn := ratAbs_nonneg a
        have hb_nn := ratAbs_nonneg b
        simp only [M]; unfold ratAbs; split <;> grind
      have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
      have hsplit :
          (evalPoly (c :: cs) (x + h) - evalPoly (c :: cs) x) / h -
            evalPoly (derivPoly (c :: cs)) x =
          (evalPoly cs (x + h) - evalPoly cs x) +
          x * ((evalPoly cs (x + h) - evalPoly cs x) / h - evalPoly (derivPoly cs) x) := by
        rw [evalPoly_derivPoly_cons]
        simp only [evalPoly]
        grind
      rw [hsplit]
      have htri := ratAbs_tri (evalPoly cs (x + h) - evalPoly cs x)
        (x * ((evalPoly cs (x + h) - evalPoly cs x) / h - evalPoly (derivPoly cs) x))
      rw [ratAbs_mul] at htri
      have hprod :
          ratAbs x * ratAbs ((evalPoly cs (x + h) - evalPoly cs x) / h -
            evalPoly (derivPoly cs) x) < M * (ε / (2 * M)) := by
        have hle := Rat.mul_le_mul_of_nonneg_right hxM
          (ratAbs_nonneg ((evalPoly cs (x + h) - evalPoly cs x) / h -
            evalPoly (derivPoly cs) x))
        have hlt' := Rat.mul_lt_mul_of_pos_left h2 hM
        grind
      have hc : M * (ε / (2 * M)) = ε / 2 := by
        have hM_ne : M ≠ 0 := by grind
        grind
      grind

/-- **Theorem 3l (Continuous Riemann FTC for ALL Polynomials):** -/
theorem riemannInt_poly_ftc {a b : Rat} (hab : a ≤ b) (P : List Rat) :
    RiemannInt (evalPoly (derivPoly P)) a b (evalPoly P b - evalPoly P a) :=
  ftc_of_uniform_deriv hab (poly_hasUniformDeriv P a b)

/-- **Theorem 3m (Continuous Riemann Integral Equals Exact Algebraic `integPoly` on ALL Polynomials):** -/
theorem riemannInt_poly_eq_integPoly {a b : Rat} (hab : a ≤ b) (P : List Rat) :
    RiemannInt (evalPoly P) a b (evalPoly (integPoly P) b - evalPoly (integPoly P) a) := by
  have h := riemannInt_poly_ftc hab (integPoly P)
  rwa [deriv_integPoly] at h

/-- **Corollary (Continuous Riemann Integral Operator Cannot Collapse to Static Pointwise Ops):**
    Any operator `I` computing `∫₀^t f(s) ds` whenever `RiemannInt f 0 t v` holds is
    strictly non-pointwise (even non-snapshot-local!). -/
theorem riemannInt_op_not_pointwise (I : (Rat → Rat) → (Rat → Rat))
    (hI : ∀ (f : Rat → Rat) (t v : Rat), RiemannInt f 0 t v → I f t = v) :
    ¬ IsPointwiseOp I := by
  have h01 : (0 : Rat) ≤ 1 := by grind
  have h1 : RiemannInt (evalPoly []) 0 1 (evalPoly (integPoly []) 1 - evalPoly (integPoly []) 0) :=
    riemannInt_poly_eq_integPoly h01 []
  have h2 : RiemannInt (evalPoly [1, -1]) 0 1
      (evalPoly (integPoly [1, -1]) 1 - evalPoly (integPoly [1, -1]) 0) :=
    riemannInt_poly_eq_integPoly h01 [1, -1]
  refine not_pointwise_of_sep (f₁ := evalPoly []) (f₂ := evalPoly [1, -1]) (t₀ := 1)
    (by simp only [evalPoly]; grind) ?_
  rw [hI _ 1 _ h1, hI _ 1 _ h2]
  simp only [integPoly, integPolyAux, evalPoly]
  grind

-- =====================================================================
-- 4. 3D SPIN & TORQUE AS THE SPATIAL TWIN OF `D` (`QuatQ` / `DualQ`)
-- =====================================================================

/-- Spin-1/2 action on `QuatQ`: single-sided quaternion multiplication (`ToN.Math.Numbers.qLeftAct`). -/
def qSpinLeft (u : QuatQ) : Action QuatQ :=
  qLeftAct u

theorem qSpinLeft_comp (u₁ u₂ : QuatQ) :
    qSpinLeft (qMul u₁ u₂) = actComp (qSpinLeft u₁) (qSpinLeft u₂) :=
  (qLeftAct_comp u₁ u₂).symm

theorem qSpinLeft_neg_one (q : QuatQ) : qSpinLeft (qNeg qOne) q = qNeg q := by
  simp only [qSpinLeft, qLeftAct, qMul_neg_left, qMul_one_left]

/-- **Theorem 4a (Spin-1/2 Sign Flip Under `360°` Rotation `u = -1`):**
    Under left spinor action, `-1` flips every nonzero spinor `q ↦ -q ≠ q`! -/
theorem qSpinLeft_neg_one_flips {q : QuatQ} (hq : q ≠ qZero) :
    qSpinLeft (qNeg qOne) q ≠ q := by
  rw [qSpinLeft_neg_one]
  intro heq
  apply hq
  have hw := congrArg QuatQ.w heq
  have hx := congrArg QuatQ.x heq
  have hy := congrArg QuatQ.y heq
  have hz := congrArg QuatQ.z heq
  simp only [qNeg] at hw hx hy hz
  ext <;> simp only [qZero] <;> grind

/-- **Theorem 4e (EXACT 2:1 SPIN DOUBLE-COVER KERNEL — `S³ → SO(3)` Has Kernel `{+1, -1}`!):**
    Using `ToN.Math.Numbers.qCenter_iff`, a unit quaternion `u ∈ S³` acts trivially on all
    3D vectors (`v.w = 0`) IF AND ONLY IF `u = +1` or `u = -1`! -/
theorem spin_double_cover_kernel {u : QuatQ} (hu : qNorm2 u = 1) :
    (∀ v : QuatQ, v.w = 0 → qSpinConj u v = v) ↔ u = qOne ∨ u = qNeg qOne := by
  constructor
  · intro hfix
    have hinv : qMul (qConj u) u = qOne := by
      rw [qConj_mul_self_eq_norm2, hu, qScale_one]
    have hcomm_im : ∀ v : QuatQ, v.w = 0 → qMul u v = qMul v u := by
      intro v hv
      have h1 := congrArg (fun q => qMul q u) (hfix v hv)
      simp only [qSpinConj] at h1
      rw [qMul_assoc, hinv, qMul_one_right] at h1
      exact h1
    have hcomm_all : ∀ r : QuatQ, qMul u r = qMul r u := by
      intro r
      let rIm : QuatQ := ⟨0, r.x, r.y, r.z⟩
      have hr : r = qAdd (qScale r.w qOne) rIm := by
        ext <;> simp only [qAdd, qScale, qOne, rIm] <;> grind
      rw [hr, qMul_add_right, qMul_add_left,
          (qMul_real_comm r.w u).symm, hcomm_im rIm rfl]
    rcases (qCenter_iff u).mp hcomm_all with ⟨hx, hy, hz⟩
    have hsq : u.w * u.w = 1 := by
      simp only [qNorm2, qDot, hx, hy, hz] at hu
      grind
    have hfac : (u.w - 1) * (u.w + 1) = 0 := by grind
    have hw : u.w = 1 ∨ u.w = -1 := by
      by_cases h1 : u.w = 1
      · exact Or.inl h1
      · right
        have hne : u.w - 1 ≠ 0 := by grind
        grind
    rcases hw with hw1 | hw2
    · left; ext <;> simp only [qOne, hw1, hx, hy, hz]
    · right; ext <;> simp only [qNeg, qOne, hw2, hx, hy, hz] <;> grind
  · rintro (rfl | rfl) v _
    · exact congrFun qSpinConj_one v
    · exact congrFun qSpinConj_neg_one v

/-- **Theorem 4f (INFINITESIMAL 3D ROTATION GENERATOR = EXACT SPIN TORQUE `[ω, v]` — ZERO LIMITS!):**
    In `DualQ` (`ε² = 0` from `Kernel.Limits`), conjugating `v` by the infinitesimal rotation
    `1 + ε·ω` (`ω.w = 0`) produces `v + ε · qComm ω v` identically! -/
theorem dual_conj_generator_eq_commutator {ω : QuatQ} (hω : ω.w = 0) (v : QuatQ) :
    dMul (dMul ⟨qOne, ω⟩ ⟨v, qZero⟩) (dConj ⟨qOne, ω⟩) = ⟨v, qComm ω v⟩ := by
  have hconj : qConj ω = qNeg ω := qConj_pureIm hω
  ext1
  · simp only [dMul, dConj, qConj_qOne, qMul_one_left, qMul_one_right]
  · simp only [dMul, dConj, qConj_qOne, hconj, qMul_one_left, qMul_one_right,
               qMul_zero_right, qAdd_zero_left, qMul_neg_right]
    ext <;> simp only [qAdd, qNeg, qComm, qSub] <;> grind

/-- Direct bridge to `ToN.Math.Limits.dExp`: conjugating `v` by `dExp(ε·ω, 1)` yields spin torque `[ω, v]`. -/
theorem dual_exp_conj_generator_eq_commutator {ω : QuatQ} (hω : ω.w = 0) (v : QuatQ) :
    dMul (dMul (dExp ⟨qZero, ω⟩ 1) ⟨v, qZero⟩) (dConj (dExp ⟨qZero, ω⟩ 1)) = ⟨v, qComm ω v⟩ := by
  rw [dExp_eps_step ω 1 (Nat.le_refl 1)]
  exact dual_conj_generator_eq_commutator hω v

-- =====================================================================
-- 5. HONEST BOUNDARY #2 (NONLINEAR COUPLING VS. LINEAR CALCULUS)
--    & UNIFIED WITH `Kernel.Rules` (`calculusRuleSystem`)
-- =====================================================================

/-- An operator `T : (Rat → Rat) → (Rat → Rat)` is **linear** if it preserves
    pointwise addition and scalar multiplication. -/
def IsLinearOp (T : (Rat → Rat) → (Rat → Rat)) : Prop :=
  (∀ f g : Rat → Rat, ∀ t : Rat, T (fun x => f x + g x) t = T f t + T g t) ∧
  (∀ c : Rat, ∀ f : Rat → Rat, ∀ t : Rat, T (fun x => c * f x) t = c * T f t)

/-- Time-shift `shiftOp h` IS linear and preserves continuity (even though for `h ≠ 0`
    it is NOT a static pointwise lift!). -/
theorem shiftOp_linear (h : Rat) : IsLinearOp (shiftOp h) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem shiftOp_preserves_continuous (h : Rat) {f : Rat → Rat} (hf : Continuous f) :
    Continuous (shiftOp h f) := by
  intro a ε hε
  rcases hf (a + h) ε hε with ⟨δ, hδ, hmod⟩
  refine ⟨δ, hδ, fun x hlt => ?_⟩
  have heq : (x + h) - (a + h) = x - a := by grind
  exact hmod (x + h) (by rw [heq]; exact hlt)

/-- Nonlinear squaring operator: `(sqOp f)(t) = (f t)²`. -/
def sqOp (f : Rat → Rat) : Rat → Rat :=
  liftOp1 (fun x => x * x) f

/-- `sqOp` IS a static pointwise lift AND preserves continuity, directly contrasting with
    both `shiftOp h` (linear, non-pointwise) and `thresholdOp` (pointwise, discontinuous). -/
theorem sqOp_isPointwiseOp : IsPointwiseOp sqOp :=
  ⟨fun x => x * x, rfl⟩

theorem sqOp_preserves_continuous {f : Rat → Rat} (hf : Continuous f) :
    Continuous (sqOp f) :=
  liftOp2_mul_continuous hf hf

/-- Exact nonlinear cross-term: `(f + g)² - (f² + g²) = 2 · f · g`. -/
theorem sqOp_cross_term (f g : Rat → Rat) (t : Rat) :
    sqOp (fun x => f x + g x) t - (sqOp f t + sqOp g t) = 2 * f t * g t := by
  simp only [sqOp, liftOp1]; grind

/-- **Theorem 5a (HONEST BOUNDARY #2 — Nonlinear Squaring Leaves Linear Calculus!):**
    Even though `sqOp` is a smooth static pointwise lift, `(f + g)² ≠ f² + g²` because of
    the `2fg` coupling term (`(1 + 1)² = 4 ≠ 2 = 1² + 1²`)! -/
theorem sqOp_not_linear : ¬ IsLinearOp sqOp := by
  rintro ⟨hadd, _⟩
  have h := hadd (fun _ => 1) (fun _ => 1) 0
  simp only [sqOp, liftOp1] at h
  grind

-- Unified with `Kernel.Rules.RuleSystem`:

/-- Judgments unifying continuous static lifts, time-shift exponential `S_h = exp(hD)`,
    differentiation, FTC integration, and 3D spin torque inside `Kernel.Rules.RuleSystem`. -/
inductive CalculusJudgment where
  | contTraj     : (Rat → Rat) → CalculusJudgment
  | shiftExpEq   : List Rat → Rat → Rat → CalculusJudgment
  | derivAt      : (Rat → Rat) → Rat → Rat → CalculusJudgment
  | unifDerivOn  : (Rat → Rat) → (Rat → Rat) → Rat → Rat → CalculusJudgment
  | integralOn   : (Rat → Rat) → Rat → Rat → Rat → CalculusJudgment
  | spinTorqueEq : QuatQ → QuatQ → QuatQ → CalculusJudgment

inductive CalculusRuleId where
  | observeBaseCont : CalculusRuleId
  | staticLift      : CalculusRuleId
  | shiftExp        : CalculusRuleId
  | polyDeriv       : CalculusRuleId
  | shiftDeriv      : CalculusRuleId
  | observeUnifD    : CalculusRuleId
  | ftcRule         : CalculusRuleId
  | spinTorque      : CalculusRuleId
  deriving DecidableEq, Repr

abbrev calculusRuleSystem : Kernel.Rules.RuleSystem.{0, 0} CalculusJudgment where
  Id := CalculusRuleId
  step
    | .observeBaseCont =>
        Kernel.Rules.axiomSchemaRule fun j =>
          j = .contTraj (fun t => t) ∨ ∃ c : Rat, j = .contTraj (constTraj c)
    | .staticLift => fun P c =>
        ∃ (op f : Rat → Rat),
          Continuous op ∧
          P = (fun p => p = .contTraj f) ∧
          c = .contTraj (liftOp1 op f)
    | .shiftExp =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (P : List Rat) (h t : Rat), j = .shiftExpEq P h t
    | .polyDeriv =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (P : List Rat) (a : Rat),
            j = .derivAt (evalPoly P) a (evalPoly (derivPoly P) a)
    | .shiftDeriv => fun P c =>
        ∃ (f : Rat → Rat) (a h f' : Rat),
          P = (fun p => p = .derivAt f (a + h) f') ∧
          c = .derivAt (shiftOp h f) a f'
    | .observeUnifD =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (f f' : Rat → Rat) (a b : Rat),
            j = .unifDerivOn f f' a b ∧ a ≤ b ∧ HasUniformDeriv f f' a b
    | .ftcRule => fun P c =>
        ∃ (f f' : Rat → Rat) (a b : Rat),
          P = (fun p => p = .unifDerivOn f f' a b) ∧
          c = .integralOn f' a b (f b - f a)
    | .spinTorque =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (ω v : QuatQ), ω.w = 0 ∧ j = .spinTorqueEq ω v (qComm ω v)

/-- **Theorem 5b (Soundness of `calculusRuleSystem`):**
    Every derivable judgment in `calculusRuleSystem` holds as a genuine theorem of
    continuous trajectory lifts, `S_h = exp(hD)`, differentiation, FTC, or 3D spin torque! -/
theorem calculusRuleSystem_sound {j : CalculusJudgment}
    (hd : Kernel.Rules.Derives calculusRuleSystem j) :
    match j with
    | .contTraj f           => Continuous f
    | .shiftExpEq P h t     => expDerivPoly P h t = shiftOp h (evalPoly P) t
    | .derivAt f a f'       => HasDerivAt f a f'
    | .unifDerivOn f f' a b => a ≤ b ∧ HasUniformDeriv f f' a b
    | .integralOn f a b I   => RiemannInt f a b I
    | .spinTorqueEq ω v τ   =>
        ω.w = 0 ∧ τ = qComm ω v ∧
        dMul (dMul ⟨qOne, ω⟩ ⟨v, qZero⟩) (dConj ⟨qOne, ω⟩) = ⟨v, τ⟩ := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | observeBaseCont =>
          rcases h with ⟨_, rfl | ⟨c, rfl⟩⟩
          · exact continuous_id
          · exact continuous_const c
      | staticLift =>
          rcases h with ⟨op, f, hop, rfl, rfl⟩
          exact (liftOp1_preserves_continuous_iff op).mpr hop f (ih (.contTraj f) rfl)
      | shiftExp =>
          rcases h with ⟨_, P, h', t, rfl⟩
          exact shift_eq_exp_deriv_poly P h' t
      | polyDeriv =>
          rcases h with ⟨_, P, a, rfl⟩
          exact limit_poly_eq_derivPoly P a
      | shiftDeriv =>
          rcases h with ⟨f, a, h', f', rfl, rfl⟩
          exact (deriv_comm_shift f a h' f').mpr (ih (.derivAt f (a + h') f') rfl)
      | observeUnifD =>
          rcases h with ⟨_, f, f', a, b, rfl, hab, hdu⟩
          exact ⟨hab, hdu⟩
      | ftcRule =>
          rcases h with ⟨f, f', a, b, rfl, rfl⟩
          have hprem := ih (.unifDerivOn f f' a b) rfl
          exact ftc_of_uniform_deriv hprem.1 hprem.2
      | spinTorque =>
          rcases h with ⟨_, ω, v, hω, rfl⟩
          exact ⟨hω, rfl, dual_conj_generator_eq_commutator hω v⟩

theorem calculusRuleSystem_staticLift_derives {op : Rat → Rat} (hop : Continuous op) :
    Kernel.Rules.Derives calculusRuleSystem (.contTraj (liftOp1 op (fun t => t))) := by
  refine Kernel.Rules.Derives.step (S := calculusRuleSystem) .staticLift
    ⟨op, fun t => t, hop, rfl, rfl⟩ ?_
  rintro p rfl
  exact Kernel.Rules.Derives.step (S := calculusRuleSystem) .observeBaseCont
    ⟨rfl, Or.inl rfl⟩ (fun _ hp => False.elim hp)

theorem calculusRuleSystem_polyDeriv_derives (P : List Rat) (a : Rat) :
    Kernel.Rules.Derives calculusRuleSystem (.derivAt (evalPoly P) a (evalPoly (derivPoly P) a)) :=
  Kernel.Rules.Derives.step (S := calculusRuleSystem) .polyDeriv
    ⟨rfl, P, a, rfl⟩ (fun _ hp => False.elim hp)

theorem calculusRuleSystem_ftc_derives {f f' : Rat → Rat} {a b : Rat}
    (hab : a ≤ b) (hdu : HasUniformDeriv f f' a b) :
    Kernel.Rules.Derives calculusRuleSystem (.integralOn f' a b (f b - f a)) := by
  refine Kernel.Rules.Derives.step (S := calculusRuleSystem) .ftcRule
    ⟨f, f', a, b, rfl, rfl⟩ ?_
  rintro p rfl
  exact Kernel.Rules.Derives.step (S := calculusRuleSystem) .observeUnifD
    ⟨rfl, f, f', a, b, rfl, hab, hdu⟩ (fun _ hp => False.elim hp)

theorem calculusRuleSystem_spinTorque_derives {ω : QuatQ} (hω : ω.w = 0) (v : QuatQ) :
    Kernel.Rules.Derives calculusRuleSystem (.spinTorqueEq ω v (qComm ω v)) :=
  Kernel.Rules.Derives.step (S := calculusRuleSystem) .spinTorque
    ⟨rfl, ω, v, hω, rfl⟩ (fun _ hp => False.elim hp)

theorem calculusRuleSystem_shiftExp_derives (P : List Rat) (h t : Rat) :
    Kernel.Rules.Derives calculusRuleSystem (.shiftExpEq P h t) :=
  Kernel.Rules.Derives.step (S := calculusRuleSystem) .shiftExp
    ⟨rfl, P, h, t, rfl⟩ (fun _ hp => False.elim hp)

/-- **Theorem 5c (Strict Independence of Differentiation from Static Pointwise Lifts):**
    Removing `.polyDeriv` makes EVERY `.derivAt` judgment unprovable — static lifts and
    base trajectories alone can never generate calculus derivatives! -/
private theorem no_derivAt_without_polyDeriv {j : CalculusJudgment}
    (hd : Kernel.Rules.Derives (calculusRuleSystem.without .polyDeriv) j) :
    ∀ f a f', j ≠ .derivAt f a f' := by
  induction hd with
  | step r hstep _ ih =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeBaseCont =>
          rw [hr] at hstep; rcases hstep with ⟨_, rfl | ⟨_, rfl⟩⟩ <;> intro _ _ _ heq <;> cases heq
      | staticLift =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, rfl⟩; intro _ _ _ heq; cases heq
      | shiftExp =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, rfl⟩; intro _ _ _ heq; cases heq
      | polyDeriv =>
          exact False.elim (r.property hr)
      | shiftDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨f₀, a₀, h₀, f'₀, rfl, rfl⟩
          exact False.elim (ih (.derivAt f₀ (a₀ + h₀) f'₀) rfl f₀ (a₀ + h₀) f'₀ rfl)
      | observeUnifD =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, rfl, _, _⟩; intro _ _ _ heq; cases heq
      | ftcRule =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, rfl⟩; intro _ _ _ heq; cases heq
      | spinTorque =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, rfl⟩; intro _ _ _ heq; cases heq

theorem calculusRuleSystem_deriv_independent :
    Kernel.Rules.Independent calculusRuleSystem .polyDeriv :=
  ⟨.derivAt (evalPoly [0, 1]) 0 (evalPoly (derivPoly [0, 1]) 0),
   calculusRuleSystem_polyDeriv_derives [0, 1] 0,
   fun hd => no_derivAt_without_polyDeriv hd _ _ _ rfl⟩

/-- **Theorem 5d (Strict Independence of the FTC Integration Rule):** -/
theorem calculusRuleSystem_ftc_independent :
    Kernel.Rules.Independent calculusRuleSystem .ftcRule := by
  refine ⟨.integralOn (evalPoly (derivPoly [0, 1])) 0 1 (evalPoly [0, 1] 1 - evalPoly [0, 1] 0),
          calculusRuleSystem_ftc_derives (by grind) (poly_hasUniformDeriv [0, 1] 0 1), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeBaseCont =>
          rw [hr] at hstep; rcases hstep with ⟨_, heq | ⟨_, heq⟩⟩ <;> cases heq
      | staticLift =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | shiftExp =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | polyDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | shiftDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | observeUnifD =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq, _, _⟩; cases heq
      | ftcRule =>
          exact r.property hr
      | spinTorque =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq

/-- **Theorem 5e (Strict Independence of 3D Spin-Torque Derivations):** -/
theorem calculusRuleSystem_spinTorque_independent :
    Kernel.Rules.Independent calculusRuleSystem .spinTorque := by
  refine ⟨.spinTorqueEq qI qJ (qComm qI qJ),
          calculusRuleSystem_spinTorque_derives rfl qJ, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeBaseCont =>
          rw [hr] at hstep; rcases hstep with ⟨_, heq | ⟨_, heq⟩⟩ <;> cases heq
      | staticLift =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | shiftExp =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | polyDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | shiftDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | observeUnifD =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq, _, _⟩; cases heq
      | ftcRule =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | spinTorque =>
          exact r.property hr

/-- **Theorem 5f (Strict Independence of Time-Shift Operator Exponential):** -/
theorem calculusRuleSystem_shiftExp_independent :
    Kernel.Rules.Independent calculusRuleSystem .shiftExp := by
  refine ⟨.shiftExpEq [0, 1] 1 0, calculusRuleSystem_shiftExp_derives [0, 1] 1 0, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeBaseCont =>
          rw [hr] at hstep; rcases hstep with ⟨_, heq | ⟨_, heq⟩⟩ <;> cases heq
      | staticLift =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | shiftExp =>
          exact r.property hr
      | polyDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | shiftDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | observeUnifD =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq, _, _⟩; cases heq
      | ftcRule =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | spinTorque =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq

/-- **Theorem 5g (Strict Independence of Pointwise Static Lifting from Base Trajectories):**
    Base trajectories (`constTraj c` and `id`) alone never produce `t ↦ t²`; lifting
    continuous static operations requires `.staticLift`. -/
theorem calculusRuleSystem_staticLift_independent :
    Kernel.Rules.Independent calculusRuleSystem .staticLift := by
  have hsq_cont : Continuous (fun x : Rat => x * x) :=
    liftOp2_mul_continuous continuous_id continuous_id
  refine ⟨.contTraj (liftOp1 (fun x : Rat => x * x) (fun t => t)),
          calculusRuleSystem_staticLift_derives hsq_cont, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeBaseCont =>
          rw [hr] at hstep
          rcases hstep with ⟨_, heq | ⟨c, heq⟩⟩
          · injection heq with hfn
            have h2 := congrFun hfn (2 : Rat)
            simp only [liftOp1] at h2; grind
          · injection heq with hfn
            have h0 := congrFun hfn (0 : Rat)
            have h1 := congrFun hfn (1 : Rat)
            simp only [liftOp1, constTraj] at h0 h1; grind
      | staticLift =>
          exact r.property hr
      | shiftExp =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | polyDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | shiftDeriv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | observeUnifD =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq, _, _⟩; cases heq
      | ftcRule =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | spinTorque =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq

-- =====================================================================
-- 6. DUAL QUATERNION UNIFICATION (`+`, `×`, DISTRIBUTIVITY, RIGID FRAMES
--    `SE(3)`, & THE 2-QUATERNION COUPLING DICHOTOMY)
-- =====================================================================

-- 6A. Plain `qMul` Alone CANNOT Recover `+`:

/-- Norm-cubing endomorphism `q ↦ ‖q‖² · q` on `QuatQ` (zero square roots!). -/
def qCubeScale (q : QuatQ) : QuatQ :=
  qScale (qNorm2 q) q

/-- **Theorem 6a (`qCubeScale` Is an Exact `qMul`-Homomorphism):** -/
theorem qCubeScale_mul (a b : QuatQ) :
    qCubeScale (qMul a b) = qMul (qCubeScale a) (qCubeScale b) := by
  simp only [qCubeScale, qNorm2_mul]
  exact (polar_scale_turn_decouple (qNorm2 a) (qNorm2 b) a b).symm

theorem qCubeScale_one : qCubeScale qOne = qOne := by
  ext <;> simp only [qCubeScale, qScale, qNorm2, qDot, qOne] <;> grind

theorem qCubeScale_zero : qCubeScale qZero = qZero := by
  ext <;> simp only [qCubeScale, qScale, qNorm2, qDot, qZero] <;> grind

theorem qCubeScale_conj (q : QuatQ) : qCubeScale (qConj q) = qConj (qCubeScale q) := by
  simp only [qCubeScale, qNorm2_conj_eq, qConj_scale]

private theorem rat_cube_inj_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x * x * x = y * y * y) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · rcases (by grind : x < y ∨ y < x) with hlt | hlt
    · have hy_pos : (0 : Rat) < y := by grind
      have hsq1 : x * x ≤ x * y := Rat.mul_le_mul_of_nonneg_left (by grind) hx
      have hsq2 : x * y < y * y := Rat.mul_lt_mul_of_pos_right hlt hy_pos
      have hsq : x * x < y * y := by grind
      have hxx_nn : (0 : Rat) ≤ x * x := rat_sq_nonneg x
      have hcb1 : (x * x) * x ≤ (x * x) * y := Rat.mul_le_mul_of_nonneg_left (by grind) hxx_nn
      have hcb2 : (x * x) * y < (y * y) * y := Rat.mul_lt_mul_of_pos_right hsq hy_pos
      grind
    · have hx_pos : (0 : Rat) < x := by grind
      have hsq1 : y * y ≤ y * x := Rat.mul_le_mul_of_nonneg_left (by grind) hy
      have hsq2 : y * x < x * x := Rat.mul_lt_mul_of_pos_right hlt hx_pos
      have hsq : y * y < x * x := by grind
      have hyy_nn : (0 : Rat) ≤ y * y := rat_sq_nonneg y
      have hcb1 : (y * y) * y ≤ (y * y) * x := Rat.mul_le_mul_of_nonneg_left (by grind) hyy_nn
      have hcb2 : (y * y) * x < (x * x) * x := Rat.mul_lt_mul_of_pos_right hsq hx_pos
      grind

/-- **Theorem 6b (`qCubeScale` Is Injective on `QuatQ`):**
    Taking `qNorm2` yields `(‖a‖²)³ = (‖b‖²)³` on nonnegative rationals, forcing
    `‖a‖² = ‖b‖²`; if zero, both equal `qZero`, otherwise cancel the nonzero scalar! -/
theorem qCubeScale_injective : Function.Injective qCubeScale := by
  intro a b h
  have hnorm : qNorm2 (qCubeScale a) = qNorm2 (qCubeScale b) := congrArg qNorm2 h
  simp only [qCubeScale, qNorm2_scale] at hnorm
  have hneq : qNorm2 a = qNorm2 b :=
    rat_cube_inj_nonneg (qNorm2_nonneg a) (qNorm2_nonneg b) hnorm
  by_cases h0 : qNorm2 a = 0
  · have ha0 : a = qZero := (qNorm2_eq_zero_iff a).mp h0
    have hb0 : b = qZero := (qNorm2_eq_zero_iff b).mp (hneq.symm.trans h0)
    exact ha0.trans hb0.symm
  · simp only [qCubeScale, ← hneq] at h
    have hw := congrArg QuatQ.w h
    have hx := congrArg QuatQ.x h
    have hy := congrArg QuatQ.y h
    have hz := congrArg QuatQ.z h
    simp only [qScale] at hw hx hy hz
    ext <;> grind

/-- **Theorem 6c (`qCubeScale` Breaks Addition — `8 ≠ 2`):** -/
theorem qCubeScale_breaks_add :
    qCubeScale (qAdd qOne qOne) ≠ qAdd (qCubeScale qOne) (qCubeScale qOne) := by
  intro h
  have hw := congrArg QuatQ.w h
  simp only [qCubeScale, qScale, qNorm2, qDot, qAdd, qOne] at hw
  grind

/-- **Theorem 6d (Plain `qMul` Alone CANNOT Define `+`):**
    There exists an injective endomorphism `Φ : QuatQ → QuatQ` preserving `1`, `0`,
    `qConj`, and the entire multiplication table `qMul` that fails to preserve `qAdd`.
    Hence pure quaternion multiplication cannot intrinsically determine addition! -/
theorem qMul_cannot_define_add :
    ∃ Φ : QuatQ → QuatQ,
      Function.Injective Φ ∧
      Φ qOne = qOne ∧
      Φ qZero = qZero ∧
      (∀ q : QuatQ, Φ (qConj q) = qConj (Φ q)) ∧
      (∀ a b : QuatQ, Φ (qMul a b) = qMul (Φ a) (Φ b)) ∧
      Φ (qAdd qOne qOne) ≠ qAdd (Φ qOne) (Φ qOne) :=
  ⟨qCubeScale, qCubeScale_injective, qCubeScale_one, qCubeScale_zero,
   qCubeScale_conj, qCubeScale_mul, qCubeScale_breaks_add⟩

-- 6B. ONE Single Product `dMul` on `DualQ` (`ε² = 0`) Fuses `×`, `+`, `-`,
--     Distributivity, & 3D Rigid-Body Frames (`SE(3)`):

/-- **Theorem 6e (`×` and 3D Spins Live in the Real Slot of `dMul`):** -/
theorem dMul_real_slot (u v : QuatQ) :
    dMul (dReal u) (dReal v) = dReal (qMul u v) := by
  ext1
  · rfl
  · simp only [dMul, dReal, qMul_zero_left, qMul_zero_right, qAdd_zero_left]

/-- **Theorem 6f (`+` IS Multiplication in the Dual Slot of `dMul`):** -/
theorem dMul_dual_slot_is_add (a b : QuatQ) :
    dMul (dTrans a) (dTrans b) = dTrans (qAdd a b) := by
  ext1
  · simp only [dMul, dTrans, qMul_one_left]
  · simp only [dMul, dTrans, qMul_one_left, qMul_one_right]
    exact qAdd_comm b a

/-- **Theorem 6g (`-` IS Multiplicative Inverse in the Dual Slot of `dMul`):** -/
theorem dMul_dual_slot_inv (a : QuatQ) :
    dMul (dTrans a) (dTrans (qNeg a)) = dOne := by
  rw [dMul_dual_slot_is_add]
  ext1
  · rfl
  · ext <;> simp only [dTrans, dOne, qAdd, qNeg, qZero] <;> grind

/-- **Theorem 6h (Left Distributivity `u(a + b) = ua + ub` IS Associativity of `dMul`):**
    Evaluating `(dReal u) · ((dTrans a) · (dTrans b)) = ((dReal u) · (dTrans a)) · (dTrans b)`
    reads `u · (a + b)` on the LHS dual slot and `u · a + u · b` on the RHS dual slot! -/
theorem dMul_left_distrib_from_assoc (u a b : QuatQ) :
    dMul (dReal u) (dMul (dTrans a) (dTrans b)) =
      dMul (dMul (dReal u) (dTrans a)) (dTrans b) ∧
    (dMul (dReal u) (dMul (dTrans a) (dTrans b))).eps = qMul u (qAdd a b) ∧
    (dMul (dMul (dReal u) (dTrans a)) (dTrans b)).eps = qAdd (qMul u a) (qMul u b) := by
  refine ⟨(dMul_assoc (dReal u) (dTrans a) (dTrans b)).symm, ?_, ?_⟩
  · rw [dMul_dual_slot_is_add]
    simp only [dMul, dReal, dTrans, qMul_zero_left, qAdd_zero_right]
  · simp only [dMul, dReal, dTrans, qMul_one_right, qAdd_zero_right]
    exact qAdd_comm (qMul u b) (qMul u a)

/-- **Theorem 6i (Right Distributivity `(a + b)v = av + bv` IS Associativity of `dMul`):** -/
theorem dMul_right_distrib_from_assoc (a b v : QuatQ) :
    dMul (dMul (dTrans a) (dTrans b)) (dReal v) =
      dMul (dTrans a) (dMul (dTrans b) (dReal v)) ∧
    (dMul (dMul (dTrans a) (dTrans b)) (dReal v)).eps = qMul (qAdd a b) v ∧
    (dMul (dTrans a) (dMul (dTrans b) (dReal v))).eps = qAdd (qMul a v) (qMul b v) := by
  refine ⟨dMul_assoc (dTrans a) (dTrans b) (dReal v), ?_, ?_⟩
  · rw [dMul_dual_slot_is_add]
    simp only [dMul, dReal, dTrans, qMul_zero_right, qAdd_zero_left]
  · simp only [dMul, dReal, dTrans, qMul_one_left, qMul_zero_right, qAdd_zero_left]
    exact qAdd_comm (qMul b v) (qMul a v)

/-- **Theorem 6j (Scalar Distributivity `r(a + b) = ra + rb` IS Associativity of `dMul`):** -/
theorem dMul_scale_distrib_from_assoc (r : Rat) (a b : QuatQ) :
    dMul (dReal (qScale r qOne)) (dMul (dTrans a) (dTrans b)) =
      dMul (dMul (dReal (qScale r qOne)) (dTrans a)) (dTrans b) ∧
    (dMul (dReal (qScale r qOne)) (dMul (dTrans a) (dTrans b))).eps = qScale r (qAdd a b) ∧
    (dMul (dMul (dReal (qScale r qOne)) (dTrans a)) (dTrans b)).eps =
      qAdd (qScale r a) (qScale r b) := by
  have h := dMul_left_distrib_from_assoc (qScale r qOne) a b
  simpa only [qMul_scale_left, qMul_one_left] using h

/-- **Theorem 6k (3D Spin Rotation & Distributivity as Inner Conjugation in `dMul`):**
    For any unit spin `u ∈ S³`, conjugating `dTrans a` by `dReal u` produces `dTrans (qSpinConj u a)`,
    and conjugation distributes over `dMul` purely by associativity + inverse! -/
theorem dMul_spin_conj {u : QuatQ} (hu : qNorm2 u = 1) (a : QuatQ) :
    dMul (dMul (dReal u) (dTrans a)) (dReal (qConj u)) = dTrans (qSpinConj u a) := by
  have hinv : qMul u (qConj u) = qOne := by
    rw [qMul_qConj_eq_norm2, hu, qScale_one]
  ext1
  · simp only [dMul, dReal, dTrans, qMul_one_right, hinv]
  · simp only [dMul, dReal, dTrans, qSpinConj, qMul_one_right,
               qMul_zero_right, qAdd_zero_left, qAdd_zero_right]

theorem dMul_spin_conj_eq_distributivity {u : QuatQ} (hu : qNorm2 u = 1) (a b : QuatQ) :
    dMul (dMul (dReal u) (dMul (dTrans a) (dTrans b))) (dReal (qConj u)) =
      dMul (dTrans (qSpinConj u a)) (dTrans (qSpinConj u b)) := by
  have hinv : dMul (dReal (qConj u)) (dReal u) = dOne := by
    rw [dMul_real_slot, qConj_mul_self_eq_norm2, hu, qScale_one]; rfl
  have h1 : ∀ x : DualQ, dMul dOne x = x := fun x => by
    ext1 <;> simp only [dMul, dOne, qMul_one_left, qMul_zero_left, qAdd_zero_right]
  rw [← dMul_spin_conj hu a, ← dMul_spin_conj hu b]
  calc
    dMul (dMul (dReal u) (dMul (dTrans a) (dTrans b))) (dReal (qConj u))
        = dMul (dReal u) (dMul (dTrans a) (dMul (dTrans b) (dReal (qConj u)))) := by
            simp only [dMul_assoc]
    _ = dMul (dReal u) (dMul (dTrans a) (dMul dOne (dMul (dTrans b) (dReal (qConj u))))) := by
            rw [h1]
    _ = dMul (dReal u) (dMul (dTrans a) (dMul (dMul (dReal (qConj u)) (dReal u))
          (dMul (dTrans b) (dReal (qConj u))))) := by
            rw [hinv]
    _ = dMul (dMul (dMul (dReal u) (dTrans a)) (dReal (qConj u)))
          (dMul (dMul (dReal u) (dTrans b)) (dReal (qConj u))) := by
            simp only [dMul_assoc]

/-- **Theorem 6l (HONEST BOUNDARY #3 — Central `ε` Makes Inner Conjugation in `DualQ` Strictly Isometric!):**
    Because `DualQ` has symmetric two-sided Leibniz multiplication `(u, a)·(v, b) = (uv, ub + av)`
    with central `ε`, EVERY inner conjugation `g · dTrans(a) · g⁻¹` in `DualQ` preserves `‖a‖²` —
    in particular, conjugating by a central real scalar `r ≠ 0` cancels `r · a · (1/r) = a`!
    This is precisely why `DualQ` captures isometric rigid motions `SE(3)`, while scaling-as-conjugation
    requires the one-sided affine semidirect product `AffQ` (`[[u, a], [0, 1]]`) immediately below! -/
theorem dMul_inner_conj_preserves_norm {g h : DualQ} (hinv : dMul g h = dOne) (a : QuatQ) :
    dMul (dMul g (dTrans a)) h = dTrans (qMul (qMul g.real a) h.real) ∧
    qNorm2 (qMul (qMul g.real a) h.real) = qNorm2 a := by
  have hre : qMul g.real h.real = qOne := congrArg DualQ.real hinv
  have hep : qAdd (qMul g.real h.eps) (qMul g.eps h.real) = qZero := congrArg DualQ.eps hinv
  refine ⟨?_, ?_⟩
  · ext1
    · simp only [dMul, dTrans, qMul_one_right, hre]
    · simp only [dMul, dTrans, qMul_one_right, qMul_add_left]
      have hrearr : qAdd (qMul g.real h.eps) (qAdd (qMul (qMul g.real a) h.real) (qMul g.eps h.real)) =
          qAdd (qAdd (qMul g.real h.eps) (qMul g.eps h.real)) (qMul (qMul g.real a) h.real) := by
        ext <;> simp only [qAdd] <;> grind
      rw [hrearr, hep, qAdd_zero_left]
  · have hn1 : qNorm2 g.real * qNorm2 h.real = 1 := by
      rw [← qNorm2_mul, hre]
      simp only [qNorm2, qDot, qOne]; grind
    rw [qNorm2_mul, qNorm2_mul]
    have hmul : qNorm2 g.real * qNorm2 a * qNorm2 h.real =
        (qNorm2 g.real * qNorm2 h.real) * qNorm2 a := by grind
    rw [hmul, hn1]
    grind

theorem dMul_scalar_conj_central {r : Rat} (hr : r ≠ 0) (a : QuatQ) :
    dMul (dMul (dReal (qScale r qOne)) (dTrans a)) (dReal (qScale (1 / r) qOne)) = dTrans a := by
  have hinv : dMul (dReal (qScale r qOne)) (dReal (qScale (1 / r) qOne)) = dOne := by
    rw [dMul_real_slot, polar_scale_turn_decouple, qMul_one_left]
    have hrr : r * (1 / r) = 1 := by grind
    rw [hrr, qScale_one]; rfl
  have h := (dMul_inner_conj_preserves_norm hinv a).1
  rw [h]
  congr 1
  simp only [dReal, qMul_scale_left, qMul_scale_right, qMul_one_left, qMul_one_right, ← qScale_mul]
  have hrr : (1 / r) * r = 1 := by grind
  rw [hrr, qScale_one]

-- Companion One-Sided Affine Semidirect Product `AffQ = ℍ ⋊ ℍ` (`[[u, a], [0, 1]]`):
-- Breaking `ε`-centrality turns BOTH scalar multiplication `r · a` AND general left
-- multiplication `u · a` into exact inner conjugation inside ONE associative product!

/-- **Theorem 6m (Scaling & Full Left-Multiplication Distributivity as Inner Conjugation in `AffQ`):**
    For every `r ≠ 0`, conjugating `affTrans a` by `affScale (qScale r qOne)` yields
    `affTrans (qScale r a)` — so scalar distributivity `r(a + b) = ra + rb` IS literally
    conjugation inside ONE associative product `affMul`! -/
theorem affMul_scale_conj {r : Rat} (hr : r ≠ 0) (a : QuatQ) :
    affMul (affMul (affScale (qScale r qOne)) (affTrans a)) (affScale (qScale (1 / r) qOne)) =
      affTrans (qScale r a) := by
  have hrr : r * (1 / r) = 1 := by grind
  ext1
  · simp only [affMul, affScale, affTrans, qMul_one_right,
               polar_scale_turn_decouple, hrr, qScale_one]
  · simp only [affMul, affScale, affTrans, qMul_zero_right, qAdd_zero_left,
               qAdd_zero_right, qMul_scale_left, qMul_one_left]

theorem affMul_scale_conj_eq_distributivity {r : Rat} (hr : r ≠ 0) (a b : QuatQ) :
    affMul (affMul (affScale (qScale r qOne)) (affMul (affTrans a) (affTrans b)))
        (affScale (qScale (1 / r) qOne)) =
      affMul (affTrans (qScale r a)) (affTrans (qScale r b)) := by
  have hrr : (1 / r) * r = 1 := by grind
  have hinv : affMul (affScale (qScale (1 / r) qOne)) (affScale (qScale r qOne)) = affOne := by
    rw [affMul_scale_slot, polar_scale_turn_decouple, qMul_one_left, hrr, qScale_one]; rfl
  have h1 : ∀ x : AffQ, affMul affOne x = x := fun x => by
    ext1 <;> simp only [affMul, affOne, qMul_one_left, qAdd_zero_left]
  rw [← affMul_scale_conj hr a, ← affMul_scale_conj hr b]
  calc
    affMul (affMul (affScale (qScale r qOne)) (affMul (affTrans a) (affTrans b)))
        (affScale (qScale (1 / r) qOne))
        = affMul (affScale (qScale r qOne))
            (affMul (affTrans a) (affMul (affTrans b) (affScale (qScale (1 / r) qOne)))) := by
              simp only [affMul_assoc]
    _ = affMul (affScale (qScale r qOne))
            (affMul (affTrans a) (affMul affOne
              (affMul (affTrans b) (affScale (qScale (1 / r) qOne))))) := by
              rw [h1]
    _ = affMul (affScale (qScale r qOne))
            (affMul (affTrans a)
              (affMul (affMul (affScale (qScale (1 / r) qOne)) (affScale (qScale r qOne)))
                (affMul (affTrans b) (affScale (qScale (1 / r) qOne))))) := by
              rw [hinv]
    _ = affMul (affMul (affMul (affScale (qScale r qOne)) (affTrans a))
            (affScale (qScale (1 / r) qOne)))
          (affMul (affMul (affScale (qScale r qOne)) (affTrans b))
            (affScale (qScale (1 / r) qOne))) := by
              simp only [affMul_assoc]

theorem affMul_leftMul_conj {u : QuatQ} (hu : qNorm2 u ≠ 0) (a : QuatQ) :
    affMul (affMul (affScale u) (affTrans a)) (affScale (qScale (1 / qNorm2 u) (qConj u))) =
      affTrans (qMul u a) := by
  have hrr : (1 / qNorm2 u) * qNorm2 u = 1 := by grind
  ext1
  · simp only [affMul, affScale, affTrans, qMul_one_right, qMul_scale_right,
               qMul_qConj_eq_norm2, ← qScale_mul, hrr, qScale_one]
  · simp only [affMul, affScale, affTrans, qMul_zero_right, qAdd_zero_left, qAdd_zero_right]

theorem affMul_leftMul_conj_eq_distributivity {u : QuatQ} (hu : qNorm2 u ≠ 0) (a b : QuatQ) :
    affMul (affMul (affScale u) (affMul (affTrans a) (affTrans b)))
        (affScale (qScale (1 / qNorm2 u) (qConj u))) =
      affMul (affTrans (qMul u a)) (affTrans (qMul u b)) := by
  rw [affMul_trans_slot_is_add, affMul_trans_slot_is_add, affMul_leftMul_conj hu, qMul_add_right]

-- 6C. 3D Rigid-Body Frames (`SE(3)` — Unbolting Spins from the Origin Inside `DualQ`!):

-- 6D. The 2-Quaternion Coupling Dichotomy (`a + η·b` for `η² ∈ {0, +1, -1}`):
--
-- Coupling two copies of `ℍ` as `a + η·b` yields exactly four structural regimes:
--   1. Central `ε² = 0`   → `DualQ` (`SE(3)` rigid frames + velocity + `+`/`×` fusion, above)
--   2. Central `η² = +1`  → `SplitBiQuatQ ≅ QuatQ × QuatQ` (two decoupled independent spins!)
--   3. Central `I² = -1`  → `BiQuatQ = ℂ ⊗ ℍ` (3+1D Minkowski spacetime & light-cone zero divisors!)
--   4. Twisted `l² = -1`  → `ToN.Math.Numbers.OctQ` (Cayley–Dickson twist: keeps division `octNorm2_mul`,
--                           sacrifices associativity `oct_not_assoc`!)

/-- Exact splitting isomorphism `a + η·b ↦ (a + b, a - b)` into two independent spins `ℍ × ℍ`. -/
def splitToPair (x : SplitBiQuatQ) : QuatQ × QuatQ :=
  (qAdd x.lo x.hi, qSub x.lo x.hi)

/-- Inverse splitting isomorphism `(p, q) ↦ (p + q)/2 + η·(p - q)/2`. -/
def pairToSplit (p : QuatQ × QuatQ) : SplitBiQuatQ :=
  ⟨qScale (1 / 2) (qAdd p.1 p.2), qScale (1 / 2) (qSub p.1 p.2)⟩

/-- **Theorem 6q (Central `η² = +1` Decouples Exactly into Two Independent Spins `QuatQ × QuatQ`):** -/
theorem splitToPair_mul (x y : SplitBiQuatQ) :
    splitToPair (sbqMul x y) =
      (qMul (splitToPair x).1 (splitToPair y).1,
       qMul (splitToPair x).2 (splitToPair y).2) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  apply Prod.ext
  · simp only [splitToPair, sbqMul, qMul_add_left, qMul_add_right]
    ext <;> simp only [qAdd] <;> grind
  · simp only [splitToPair, sbqMul]
    have hsub : qMul (qSub a b) (qSub c d) =
        qSub (qAdd (qMul a c) (qMul b d)) (qAdd (qMul a d) (qMul b c)) := by
      ext <;> simp only [qMul, qAdd, qSub] <;> grind
    exact hsub.symm

theorem splitToPair_add (x y : SplitBiQuatQ) :
    splitToPair (sbqAdd x y) =
      (qAdd (splitToPair x).1 (splitToPair y).1,
       qAdd (splitToPair x).2 (splitToPair y).2) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  apply Prod.ext <;> ext <;> simp only [splitToPair, sbqAdd, qAdd, qSub] <;> grind

theorem splitToPair_one : splitToPair sbqOne = (qOne, qOne) := by
  apply Prod.ext <;> ext <;> simp only [splitToPair, sbqOne, qAdd, qSub, qOne, qZero] <;> grind

theorem splitToPair_pairToSplit (p : QuatQ × QuatQ) :
    splitToPair (pairToSplit p) = p := by
  rcases p with ⟨p₁, p₂⟩
  apply Prod.ext <;> ext <;> simp only [splitToPair, pairToSplit, qAdd, qSub, qScale] <;> grind

theorem pairToSplit_splitToPair (x : SplitBiQuatQ) :
    pairToSplit (splitToPair x) = x := by
  rcases x with ⟨a, b⟩
  ext1 <;> ext <;> simp only [splitToPair, pairToSplit, qAdd, qSub, qScale] <;> grind

theorem splitBiQuat_zero_divisor :
    (⟨qOne, qOne⟩ : SplitBiQuatQ) ≠ sbqZero ∧
    (⟨qOne, qNeg qOne⟩ : SplitBiQuatQ) ≠ sbqZero ∧
    sbqMul ⟨qOne, qOne⟩ ⟨qOne, qNeg qOne⟩ = sbqZero := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hw := congrArg (fun x => x.lo.w) h
    simp only [sbqZero, qOne, qZero] at hw; grind
  · intro h
    have hw := congrArg (fun x => x.lo.w) h
    simp only [sbqZero, qOne, qZero] at hw; grind
  · ext1 <;> ext <;> simp only [sbqMul, sbqZero, qAdd, qMul, qNeg, qOne, qZero] <;> grind

/-- **Theorem 6s (EXACT RELATIVISTIC LIGHT-CONE ZERO DIVISOR IN `BiQuatQ`):**
    Central `I² = -1` collides with quaternion `i² = -1`: `(1 + I·i) ≠ 0` and `(1 - I·i) ≠ 0`,
    yet `(1 + I·i) · (1 - I·i) = 1² - (I·i)² = 1 - 1 = 0` — the exact null light-cone `t² - x² = 0`!
    (Contrast with the Cayley–Dickson twist `l² = -1, l·q = q̄·l` in `ToN.Math.Numbers.OctQ`,
    which avoids zero divisors via `octNorm2_mul` at the exact cost of losing associativity
    `oct_not_assoc`!) -/
theorem biQuat_lightcone_zero_divisor :
    (⟨qOne, qI⟩ : BiQuatQ) ≠ bqZero ∧
    (⟨qOne, qNeg qI⟩ : BiQuatQ) ≠ bqZero ∧
    bqMul ⟨qOne, qI⟩ ⟨qOne, qNeg qI⟩ = bqZero := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hw := congrArg (fun x => x.re.w) h
    simp only [bqZero, qOne, qZero] at hw; grind
  · intro h
    have hw := congrArg (fun x => x.re.w) h
    simp only [bqZero, qOne, qZero] at hw; grind
  · ext1 <;> ext <;> simp only [bqMul, bqZero, qSub, qAdd, qMul, qNeg, qOne, qI, qZero] <;> grind

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms liftOp_const
#print axioms liftOp_snapshot
#print axioms liftOp1_injective
#print axioms liftOp2_injective
#print axioms continuousAt_iff_limAt
#print axioms liftOp1_preserves_continuous_iff
#print axioms liftOp1_preserves_unifContinuous_iff
#print axioms liftOp2_preserves_continuous
#print axioms liftOp2_add_continuous
#print axioms liftOp2_sub_continuous
#print axioms liftOp2_mul_continuous
#print axioms liftOp1_qConj_continuous
#print axioms liftOp2_qAdd_continuous
#print axioms liftOp2_qMul_continuous
#print axioms thresholdOp_not_continuousAt_half
#print axioms discontinuous_lift_breaks_continuity
#print axioms discontinuous_lift_breaks_unifContinuous
#print axioms halting_threshold_lift_breaks_unifContinuous
#print axioms inv_no_continuous_extension
#print axioms inv_not_continuous_at_zero
#print axioms inv_continuousAt_nonzero
#print axioms not_snapshotLocal_of_sep
#print axioms not_pointwise_of_sep
#print axioms shift_not_snapshotLocal
#print axioms shift_not_pointwise
#print axioms derivPoly_not_snapshotLocal
#print axioms deriv_not_snapshotLocal
#print axioms deriv_not_pointwise
#print axioms integPoly_not_snapshotLocal
#print axioms integ_not_snapshotLocal
#print axioms integ_not_pointwise
#print axioms shiftOp_zero
#print axioms shiftOp_comp
#print axioms shiftOp_inv_right
#print axioms shiftOp_inv_left
#print axioms deriv_comm_shift
#print axioms deriv_comm_shift_poly
#print axioms shift_eq_exp_deriv_poly
#print axioms expDerivPoly_ge_length
#print axioms heisenberg_commutator_poly
#print axioms hasDerivAt_mulX
#print axioms heisenberg_commutator_deriv
#print axioms deriv_integPoly
#print axioms integPoly_derivPoly_cons
#print axioms evalPoly_integPoly_derivPoly
#print axioms poly_ftc_algebraic
#print axioms poly_bounded
#print axioms poly_hasUniformDeriv
#print axioms riemannInt_poly_ftc
#print axioms riemannInt_poly_eq_integPoly
#print axioms riemannInt_op_not_pointwise
#print axioms qSpinLeft_comp
#print axioms qSpinLeft_neg_one_flips
#print axioms spin_double_cover_kernel
#print axioms dual_conj_generator_eq_commutator
#print axioms dual_exp_conj_generator_eq_commutator
#print axioms shiftOp_linear
#print axioms shiftOp_preserves_continuous
#print axioms sqOp_isPointwiseOp
#print axioms sqOp_preserves_continuous
#print axioms sqOp_cross_term
#print axioms sqOp_not_linear
#print axioms calculusRuleSystem_sound
#print axioms calculusRuleSystem_deriv_independent
#print axioms calculusRuleSystem_ftc_independent
#print axioms calculusRuleSystem_spinTorque_independent
#print axioms calculusRuleSystem_shiftExp_independent
#print axioms calculusRuleSystem_staticLift_independent
#print axioms qCubeScale_mul
#print axioms qCubeScale_one
#print axioms qCubeScale_zero
#print axioms qCubeScale_conj
#print axioms qCubeScale_injective
#print axioms qCubeScale_breaks_add
#print axioms qMul_cannot_define_add
#print axioms dMul_real_slot
#print axioms dMul_dual_slot_is_add
#print axioms dMul_dual_slot_inv
#print axioms dMul_left_distrib_from_assoc
#print axioms dMul_right_distrib_from_assoc
#print axioms dMul_scale_distrib_from_assoc
#print axioms dMul_spin_conj
#print axioms dMul_spin_conj_eq_distributivity
#print axioms dMul_inner_conj_preserves_norm
#print axioms dMul_scalar_conj_central
#print axioms affMul_scale_conj
#print axioms affMul_scale_conj_eq_distributivity
#print axioms affMul_leftMul_conj
#print axioms affMul_leftMul_conj_eq_distributivity
#print axioms splitToPair_mul
#print axioms splitToPair_add
#print axioms splitToPair_one
#print axioms splitToPair_pairToSplit
#print axioms pairToSplit_splitToPair
#print axioms splitBiQuat_zero_divisor
#print axioms biQuat_lightcone_zero_divisor

end ToN.Math.Calculus
