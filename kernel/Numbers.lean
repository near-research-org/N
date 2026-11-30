/-
  kernel/Numbers.lean — Pillar 5 of the Foundation:
                       Numbers Dissolve into Composable Actions & Flow Snapshots
                       (Cayley, Frobenius Ceiling `ℝ ⊂ ℂ ⊂ ℍ`, Octonion `Cl(0, 6)` Chains,
                       and the Sedenion Collapse `𝕊`)

  Builds directly on `Kernel.Axioms`, `Kernel.Halting`, and `Kernel.E`.
  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Core Thesis (dissolving the arbitrary static ladder `ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ ⊂ ℂ ⊂ ℍ ⊂ 𝕆 ⊂ 𝕊`):
    Static "numbers" are frozen single-step actions (`L_a(x) = a * x`) or time-snapshots
    of continuous flows (`qFlowSnap Ω t = qExp (t · Ω)`). Function composition on
    `Action α := α → α` is ALWAYS associative (`actComp_assoc`). That single fact cleanly
    separates every classical "number system" by what happens when you compose actions:

    1. Actions, Discrete Counting, Cayley's Wall & Continuous Flow Snapshots:
       - `Action α := α → α` with `actId`, `actComp`, `iterAction` (`iterAction_add`,
         `iterAction_mul`): discrete counting `ℕ` lives natively inside action iteration.
       - `cayley_leftAct_hom_iff_assoc` & `no_faithful_action_embedding_of_not_assoc`:
         an algebra embeds faithfully into composable actions iff it is associative.
       - `qLeftAct` & `qFlowSnap`: quaternion actions self-close (`qLeftAct_comp`), and
         `Kernel.E`'s unit-motion operator turns time-composition into multiplication
         (`qFlowSnap_time_comp`), recovers `e` at `Ω = 1, t = 1` (`qFlowSnap_real_one_eq_e`),
         and preserves norm `1` on every imaginary axis (`qFlowSnap_pureIm_unit_norm`).

    2. Self-Closing No-Collapse Actions Force `ℝ ⊂ ℂ ⊂ ℍ` (Frobenius Ceiling):
       - Intrinsic commutativity slices of `ℍ` (zero arbitrary coordinate-zeroing):
         • Center = `ℝ` (`qCenter_iff`, `qCenter_iff_scalar`).
         • Centralizer of ANY unit turning axis `ω̂ ∈ S²` = `ℂ` (`qCentralizer_iff`,
           `qCentralizer_complex_mul`).
         • Any two non-commuting imaginary axes immediately span all 4D of `ℍ` —
           no 3D subalgebra exists (`no_3d_subalgebra_in_H`).
       - Abstract Frobenius wall (`NoCollapseAssocAlg`, zero Mathlib):
         • Two anticommuting unit axes force a third (`frobenius_two_axes_force_third`).
         • A fourth nonzero axis anticommuting with `i`, `j`, and `i·j` is impossible
           (`frobenius_no_fourth_im_axis` — 4-line associativity kill-shot, not even
           needing `ij = -ji`!).
       - Scale vs. Turn & Superposition inside `ℍ`:
         • Unit turns stay closed (`unit_mul_preserves_norm`) and decouple cleanly from
           real scale (`polar_scale_turn_decouple`).
         • Superposition (`qAdd`) manufactures `0` (`superposition_creates_zero`),
           counting `ℕ` (`superposition_creates_nat`), and irrational scales escaping `ℚ`
           (`superposition_creates_irrational_scale`, `no_rat_sq_eq_two`) — marking the
           honest boundary where exact polar normalization requires Cauchy completion `ℝ`.
         • Every `q ∈ ℍ` satisfies a real quadratic (`quat_universal_quadratic`), while
           `q² + 1 = 0` has an entire 2-sphere of roots (`quat_sq_add_one_sphere`).

    3. Octonion Action Chains (`𝕆 → Cl(0, 6)`) vs. Sedenion Collapse (`𝕊`):
       - Cayley–Dickson doubling `OctQ` preserves multiplicative norm (`octNorm2_mul`),
         breaks associativity (`oct_not_assoc`), hence admits NO faithful action embedding
         (`oct_no_faithful_action_embedding`), yet stays left/right alternative
         (`oct_left_alt`, `oct_right_alt`).
       - Left-action operator chains `octLeft a` are associative (`octLeft_chain_assoc`),
         norm-preserving for unit octonions (`octLeft_unit_preserves_norm`), do NOT
         collapse to single octonions (`octLeft_chain_no_single_collapse`), satisfy the
         general Clifford relation `L_u L_v + L_v L_u = -2⟨u, v⟩ Id`
         (`octLeft_clifford_general`, `octLeft_clifford_sq`, `octLeft_clifford_anticomm`),
         and collapse the 7th generator onto the 6-fold chain `L_{e₇} = L_{e₁}∘⋯∘L_{e₆}`
         (`octLeft_e7_eq_six_chain`) — exact realization of `Cl(0, 6)`.
       - One more Cayley–Dickson doubling (`SedQ`) hits a total cliff: explicit
         pure-imaginary zero divisors `sedA, sedB` (`sed_zero_divisor`, norm² `2` each,
         product `0`) immediately shatter norm multiplicativity (`sed_norm_not_mul`) and
         BOTH left and right alternativity (`sed_not_left_alt`, `sed_not_right_alt`).

    4. Unified with `Kernel.Axioms` (`actionRuleSystem`):
       - Encodes quaternion self-closing actions and octonion norm-preserving chains
         inside `Kernel.Axioms.RuleSystem`, proving soundness (`actionRuleSystem_sound`),
         **redundancy** of quaternion composition (`actionRuleSystem_qComp_redundant` —
         self-closure!), and **strict independence** of octonion chain composition
         (`actionRuleSystem_octChainComp_independent` — non-collapsing `Cl(0, 6)` chains!).
-/

import Kernel.Axioms
import Kernel.Halting
import Kernel.E

set_option autoImplicit false

namespace Kernel.Numbers

open Kernel.Halting
open Kernel.E

universe u v

-- =====================================================================
-- 1. ACTIONS, COMPOSITION, ITERATION & CONTINUOUS FLOW SNAPSHOTS
-- =====================================================================

/-- An action (transformation / endomorphism) on state space `α`. -/
abbrev Action (α : Type u) : Type u := α → α

/-- The neutral (do-nothing) action. -/
def actId {α : Type u} : Action α := fun x => x

/-- Action composition: apply `g`, then apply `f` (`(f ∘ g)(x) = f(g(x))`). -/
def actComp {α : Type u} (f g : Action α) : Action α := fun x => f (g x)

/-- Action composition is ALWAYS associative (zero axioms, definitional `rfl`). -/
theorem actComp_assoc {α : Type u} (f g h : Action α) :
    actComp (actComp f g) h = actComp f (actComp g h) := rfl

theorem actComp_id_left {α : Type u} (f : Action α) :
    actComp actId f = f := rfl

theorem actComp_id_right {α : Type u} (f : Action α) :
    actComp f actId = f := rfl

/-- Discrete counting natively inside actions: repeat action `f` exactly `n` times. -/
def iterAction {α : Type u} : Nat → Action α → Action α
  | 0,     _ => actId
  | n + 1, f => actComp f (iterAction n f)

theorem iterAction_zero {α : Type u} (f : Action α) :
    iterAction 0 f = actId := rfl

theorem iterAction_one {α : Type u} (f : Action α) :
    iterAction 1 f = f := rfl

theorem iterAction_succ_right {α : Type u} (n : Nat) (f : Action α) :
    iterAction (n + 1) f = actComp (iterAction n f) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change actComp f (iterAction (n + 1) f) = actComp (actComp f (iterAction n f)) f
      rw [ih, actComp_assoc]

/-- **Theorem 1a (Counting Addition = Action Composition):**
    Repeating `f` `(m + n)` times is identically composing `f^m` after `f^n`. -/
theorem iterAction_add {α : Type u} (m n : Nat) (f : Action α) :
    iterAction (m + n) f = actComp (iterAction m f) (iterAction n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change iterAction ((m + n) + 1) f = actComp (iterAction m f) (iterAction (n + 1) f)
      rw [iterAction_succ_right (m + n) f, iterAction_succ_right n f, ih, actComp_assoc]

/-- **Theorem 1b (Counting Multiplication = Nested Action Iteration):**
    Repeating `f` `(m * n)` times is identically repeating `(f^n)` exactly `m` times. -/
theorem iterAction_mul {α : Type u} (m n : Nat) (f : Action α) :
    iterAction (m * n) f = iterAction m (iterAction n f) := by
  induction m with
  | zero =>
      rw [Nat.zero_mul]
      rfl
  | succ m ih =>
      rw [Nat.succ_mul, iterAction_add, ih, iterAction_succ_right]

/-- A minimal algebraic carrier with a binary product and two-sided unit (NOT assuming associativity). -/
structure UnitalMagma (α : Type u) where
  mul : α → α → α
  one : α
  one_mul : ∀ a : α, mul one a = a
  mul_one : ∀ a : α, mul a one = a

/-- Left-multiplication action `L_a(x) = a · x` induced by a unital magma. -/
def leftAct {α : Type u} (M : UnitalMagma α) (a : α) : Action α :=
  fun x => M.mul a x

/-- **Theorem 1c (Faithfulness of Left Actions):**
    In any unital magma, every element is uniquely recoverable from its left action (`L_a(1) = a`). -/
theorem leftAct_injective {α : Type u} (M : UnitalMagma α) {a b : α}
    (h : leftAct M a = leftAct M b) : a = b := by
  have h1 := congrFun h M.one
  simp only [leftAct, M.mul_one] at h1
  exact h1

/-- **Theorem 1d (Cayley's Exact Associativity Characterization):**
    Left actions close multiplicatively (`L_a ∘ L_b = L_{a·b}`) IF AND ONLY IF
    the product is associative! -/
theorem cayley_leftAct_hom_iff_assoc {α : Type u} (M : UnitalMagma α) :
    (∀ a b : α, actComp (leftAct M a) (leftAct M b) = leftAct M (M.mul a b)) ↔
    (∀ a b c : α, M.mul (M.mul a b) c = M.mul a (M.mul b c)) := by
  constructor
  · intro hhom a b c
    exact (congrFun (hhom a b) c).symm
  · intro hassoc a b
    funext c
    exact (hassoc a b c).symm

/-- **Theorem 1e (Universal Non-Associative Obstruction — Cayley's Wall):**
    If a magma has ANY non-associative triple `(a·b)·c ≠ a·(b·c)`, then NO injective
    homomorphism `Φ : α → Action β` into composable actions on ANY state space `β` can exist! -/
theorem no_faithful_action_embedding_of_not_assoc {α : Type u} {β : Type v}
    (M : UnitalMagma α)
    (hnot : ∃ a b c : α, M.mul (M.mul a b) c ≠ M.mul a (M.mul b c)) :
    ¬ ∃ Φ : α → Action β,
        (∀ a b : α, Φ a = Φ b → a = b) ∧
        (∀ a b : α, Φ (M.mul a b) = actComp (Φ a) (Φ b)) := by
  rintro ⟨Φ, hinj, hhom⟩
  rcases hnot with ⟨a, b, c, hne⟩
  have h1 : Φ (M.mul (M.mul a b) c) = actComp (actComp (Φ a) (Φ b)) (Φ c) := by
    rw [hhom, hhom]
  have h2 : Φ (M.mul a (M.mul b c)) = actComp (Φ a) (actComp (Φ b) (Φ c)) := by
    rw [hhom, hhom]
  have heq : Φ (M.mul (M.mul a b) c) = Φ (M.mul a (M.mul b c)) := by
    rw [h1, h2, actComp_assoc]
  exact hne (hinj _ _ heq)

-- Quaternion actions & continuous flow snapshots (bridging directly to `Kernel.E`):

def qUnitalMagma : UnitalMagma QuatQ where
  mul := qMul
  one := qOne
  one_mul := qMul_one_left
  mul_one := qMul_one_right

/-- Left quaternion action `L_q(x) = q · x` (self-closing inside `ℍ`). -/
def qLeftAct (q : QuatQ) : Action QuatQ := fun x => qMul q x

theorem qLeftAct_comp (a b : QuatQ) :
    actComp (qLeftAct a) (qLeftAct b) = qLeftAct (qMul a b) := by
  funext x
  exact (qMul_assoc a b x).symm

theorem qLeftAct_injective {a b : QuatQ} (h : qLeftAct a = qLeftAct b) : a = b :=
  leftAct_injective qUnitalMagma h

/-- Continuous time-flow snapshot `qFlowSnap Ω t N = qExp (t · Ω) N` at rational time `t`
    and Taylor truncation order `N`. Static numbers are snapshots of this continuous flow. -/
def qFlowSnap (Ω : QuatQ) (t : Rat) (N : Nat) : QuatQ :=
  qExp (qScale t Ω) N

/-- **Theorem 1f (Zero-Time Snapshot = Neutral Identity):** -/
theorem qFlowSnap_zero (Ω : QuatQ) (N : Nat) : qFlowSnap Ω 0 N = qOne := by
  simp only [qFlowSnap, qScale_zero, qExp_zero_gen]

/-- **Theorem 1g (Time Composition = Quaternion Multiplication):**
    Along any fixed generator `Ω ∈ ℍ`, composing snapshots at times `t₁` and `t₂`
    equals the single snapshot at time `t₁ + t₂` in the Cauchy limit. -/
theorem qFlowSnap_time_comp (Ω : QuatQ) (t₁ t₂ : Rat) :
    QCauchyEq (fun N => qMul (qFlowSnap Ω t₁ N) (qFlowSnap Ω t₂ N))
              (qFlowSnap Ω (t₁ + t₂)) := by
  have hcomm : qMul (qScale t₁ Ω) (qScale t₂ Ω) = qMul (qScale t₂ Ω) (qScale t₁ Ω) := by
    rw [qMul_scale_left, qMul_scale_right, qMul_scale_left, qMul_scale_right,
        ← qScale_mul, ← qScale_mul]
    congr 1
    grind
  have h := qExp_mul_comm hcomm
  have hadd : qAdd (qScale t₁ Ω) (qScale t₂ Ω) = qScale (t₁ + t₂) Ω :=
    (qScale_add t₁ t₂ Ω).symm
  rw [hadd] at h
  exact h

/-- **Theorem 1h (Unit Real Flow Snapshot at `t = 1` Recovers `e`):** -/
theorem qFlowSnap_real_one_eq_e (N : Nat) :
    qFlowSnap qOne 1 N = qScale (expSeries 1 N) qOne :=
  qExp_real 1 N

/-- **Theorem 1i (Pure Imaginary Flow Snapshots Stay on the Unit Sphere `S³`):**
    For every pure imaginary generator `Ω` (`Ω.w = 0`) and every time `t`,
    `‖qFlowSnap Ω t‖² = 1` in the Cauchy limit (pure turning, zero scale drift). -/
theorem qFlowSnap_pureIm_unit_norm {Ω : QuatQ} (hΩ : Ω.w = 0) (t : Rat) :
    CauchyEq (fun N => qNorm2 (qFlowSnap Ω t N)) (fun _ => 1) := by
  have ht : (qScale t Ω).w = 0 := by
    simp only [qScale, hΩ]
    grind
  exact qExp_pureIm_unit_norm ht

-- =====================================================================
-- 2. SELF-CLOSING NO-COLLAPSE ACTIONS FORCE `ℝ ⊂ ℂ ⊂ ℍ` (FROBENIUS CEILING)
-- =====================================================================

-- Extra quaternion algebraic helpers (reusing `Kernel.Halting` and `Kernel.E` primitives):

theorem qNorm2_eq_zero_iff (q : QuatQ) : qNorm2 q = 0 ↔ q = qZero := by
  constructor
  · intro h
    simp only [qNorm2, qDot] at h
    have hw := rat_sq_nonneg q.w
    have hx := rat_sq_nonneg q.x
    have hy := rat_sq_nonneg q.y
    have hz := rat_sq_nonneg q.z
    have hw0 : q.w * q.w = 0 := by grind
    have hx0 : q.x * q.x = 0 := by grind
    have hy0 : q.y * q.y = 0 := by grind
    have hz0 : q.z * q.z = 0 := by grind
    ext <;> simp only [qZero] <;> grind
  · rintro rfl
    simp only [qNorm2, qDot, qZero]
    grind

theorem qScale_eq_zero_iff (s : Rat) (q : QuatQ) :
    qScale s q = qZero ↔ s = 0 ∨ q = qZero := by
  constructor
  · intro h
    by_cases hs : s = 0
    · exact Or.inl hs
    · right
      have hw : s * q.w = 0 := congrArg QuatQ.w h
      have hx : s * q.x = 0 := congrArg QuatQ.x h
      have hy : s * q.y = 0 := congrArg QuatQ.y h
      have hz : s * q.z = 0 := congrArg QuatQ.z h
      ext <;> simp only [qZero] <;> grind
  · rintro (rfl | rfl)
    · exact qScale_zero q
    · exact qScale_qZero s

theorem qDot_add_left (a b c : QuatQ) : qDot (qAdd a b) c = qDot a c + qDot b c := by
  simp only [qDot, qAdd]; grind

theorem qDot_scale_left (s : Rat) (a b : QuatQ) : qDot (qScale s a) b = s * qDot a b := by
  simp only [qDot, qScale]; grind

theorem qComm_self (a : QuatQ) : qComm a a = qZero := qSub_self (qMul a a)

theorem qComm_zero_left (a : QuatQ) : qComm qZero a = qZero := by
  simp only [qComm, qMul_zero_left, qMul_zero_right, qSub_self]

theorem qComm_zero_right (a : QuatQ) : qComm a qZero = qZero := by
  simp only [qComm, qMul_zero_left, qMul_zero_right, qSub_self]

theorem qComm_add_left (a b c : QuatQ) : qComm (qAdd a b) c = qAdd (qComm a c) (qComm b c) := by
  ext <;> simp only [qComm, qSub, qAdd, qMul] <;> grind

theorem qComm_add_right (a b c : QuatQ) : qComm a (qAdd b c) = qAdd (qComm a b) (qComm a c) := by
  ext <;> simp only [qComm, qSub, qAdd, qMul] <;> grind

theorem qComm_scale_left (s : Rat) (a b : QuatQ) : qComm (qScale s a) b = qScale s (qComm a b) := by
  ext <;> simp only [qComm, qSub, qScale, qMul] <;> grind

theorem qComm_scale_right (s : Rat) (a b : QuatQ) : qComm a (qScale s b) = qScale s (qComm a b) := by
  ext <;> simp only [qComm, qSub, qScale, qMul] <;> grind

/-- **Theorem 2a (Intrinsic Center of `ℍ` IS `ℝ` — Zero Arbitrary Coordinate-Zeroing):**
    A quaternion commutes with every quaternion iff its imaginary turning parts vanish. -/
theorem qCenter_iff (q : QuatQ) :
    (∀ r : QuatQ, qMul q r = qMul r q) ↔ q.x = 0 ∧ q.y = 0 ∧ q.z = 0 := by
  constructor
  · intro h
    have hI := h qI
    have hJ := h qJ
    have hIy := congrArg QuatQ.y hI
    have hIz := congrArg QuatQ.z hI
    have hJz := congrArg QuatQ.z hJ
    simp only [qMul, qI, qJ] at hIy hIz hJz
    exact ⟨by grind, by grind, by grind⟩
  · rintro ⟨hx, hy, hz⟩ r
    ext <;> simp only [qMul, hx, hy, hz] <;> grind

theorem qCenter_iff_scalar (q : QuatQ) :
    (∀ r : QuatQ, qMul q r = qMul r q) ↔ ∃ w : Rat, q = qScale w qOne := by
  rw [qCenter_iff]
  constructor
  · rintro ⟨hx, hy, hz⟩
    refine ⟨q.w, ?_⟩
    ext <;> simp only [qScale, qOne, hx, hy, hz] <;> grind
  · rintro ⟨w, rfl⟩
    simp only [qScale, qOne]
    exact ⟨by grind, by grind, by grind⟩

/-- **Theorem 2b (Intrinsic Centralizer of ANY 3D Axis `ω̂ ∈ S²` IS `ℂ`):**
    The quaternions commuting with any pure imaginary unit axis `ω̂` are precisely
    the 2D plane `a·1 + b·ω̂` — showing `ℂ` is not one special plane, but EVERY
    commutative single-axis slice of `ℍ`. -/
theorem qCentralizer_iff {ω : QuatQ} (hω : IsPureUnitIm ω) (q : QuatQ) :
    qMul q ω = qMul ω q ↔ ∃ a b : Rat, q = qAdd (qScale a qOne) (qScale b ω) := by
  constructor
  · intro h
    have hx := congrArg QuatQ.x h
    have hy := congrArg QuatQ.y h
    have hz := congrArg QuatQ.z h
    simp only [qMul] at hx hy hz
    have hxy : q.x * ω.y = q.y * ω.x := by grind
    have hxz : q.x * ω.z = q.z * ω.x := by grind
    have hyz : q.y * ω.z = q.z * ω.y := by grind
    have hωw : ω.w = 0 := hω.1
    have hωn : ω.x * ω.x + ω.y * ω.y + ω.z * ω.z = 1 := by
      have hn := hω.2
      simp only [qNorm2, qDot, hωw] at hn
      grind
    let b : Rat := q.x * ω.x + q.y * ω.y + q.z * ω.z
    refine ⟨q.w, b, ?_⟩
    ext
    · simp only [qAdd, qScale, qOne, hωw]; grind
    · simp only [qAdd, qScale, qOne, b]
      have h1 : (q.x * ω.x + q.y * ω.y + q.z * ω.z) * ω.x =
          q.x * (ω.x * ω.x) + (q.y * ω.x) * ω.y + (q.z * ω.x) * ω.z := by grind
      rw [← hxy, ← hxz] at h1
      have h2 : q.x * (ω.x * ω.x) + (q.x * ω.y) * ω.y + (q.x * ω.z) * ω.z =
          q.x * (ω.x * ω.x + ω.y * ω.y + ω.z * ω.z) := by grind
      rw [h2, hωn] at h1
      grind
    · simp only [qAdd, qScale, qOne, b]
      have h1 : (q.x * ω.x + q.y * ω.y + q.z * ω.z) * ω.y =
          (q.x * ω.y) * ω.x + q.y * (ω.y * ω.y) + (q.z * ω.y) * ω.z := by grind
      rw [hxy, ← hyz] at h1
      have h2 : (q.y * ω.x) * ω.x + q.y * (ω.y * ω.y) + (q.y * ω.z) * ω.z =
          q.y * (ω.x * ω.x + ω.y * ω.y + ω.z * ω.z) := by grind
      rw [h2, hωn] at h1
      grind
    · simp only [qAdd, qScale, qOne, b]
      have h1 : (q.x * ω.x + q.y * ω.y + q.z * ω.z) * ω.z =
          (q.x * ω.z) * ω.x + (q.y * ω.z) * ω.y + q.z * (ω.z * ω.z) := by grind
      rw [hxz, hyz] at h1
      have h2 : (q.z * ω.x) * ω.x + (q.z * ω.y) * ω.y + q.z * (ω.z * ω.z) =
          q.z * (ω.x * ω.x + ω.y * ω.y + ω.z * ω.z) := by grind
      rw [h2, hωn] at h1
      grind
  · rintro ⟨a, b, rfl⟩
    rw [qMul_add_left, qMul_add_right, qMul_scale_left, qMul_scale_left,
        qMul_scale_right, qMul_scale_right, qMul_one_left, qMul_one_right]

/-- **Theorem 2c (Exact `ℂ`-Isomorphism Along Any Axis `ω̂ ∈ S²`):** -/
theorem qCentralizer_complex_mul {ω : QuatQ} (hω : IsPureUnitIm ω) (a b c d : Rat) :
    qMul (qAdd (qScale a qOne) (qScale b ω)) (qAdd (qScale c qOne) (qScale d ω)) =
      qAdd (qScale (a * c - b * d) qOne) (qScale (a * d + b * c) ω) := by
  rw [qMul_add_left, qMul_add_right, qMul_add_right,
      qMul_scale_left, qMul_scale_left, qMul_scale_left, qMul_scale_left,
      qMul_scale_right, qMul_scale_right, qMul_scale_right, qMul_scale_right,
      qMul_one_left, qMul_one_left, qMul_one_right, qMul_pureUnitIm_sq hω]
  ext <;> simp only [qAdd, qScale, qOne, qNegOne] <;> grind

/-- **Theorem 2d (No 3D Subalgebra Exists Inside `ℍ`):**
    If two pure imaginary turning axes `u, v` do not commute (`[u, v] ≠ 0`), then
    `{1, u, v, [u, v]}` are linearly independent over `ℚ` — so any subalgebra containing
    two independent turning axes immediately spans all 4 dimensions of `ℍ`! -/
theorem no_3d_subalgebra_in_H {u v : QuatQ} (hu : u.w = 0) (hv : v.w = 0)
    (hcomm : qComm u v ≠ qZero) :
    ∀ a b c d : Rat,
      qAdd (qAdd (qScale a qOne) (qScale b u))
           (qAdd (qScale c v) (qScale d (qComm u v))) = qZero →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro a b c d hlin
  have hcw : (qComm u v).w = 0 := by
    simp only [qComm, qSub, qMul]; grind
  have ha : a = 0 := by
    have hw := congrArg QuatQ.w hlin
    simp only [qAdd, qScale, qOne, qZero, hu, hv, hcw] at hw
    grind
  have hdot1 : qDot qOne (qComm u v) = 0 := by
    simp only [qDot, qOne, hcw]; grind
  have hdotu : qDot u (qComm u v) = 0 := by
    simp only [qDot, qComm, qSub, qMul, hu, hv]; grind
  have hdotv : qDot v (qComm u v) = 0 := by
    simp only [qDot, qComm, qSub, qMul, hu, hv]; grind
  have hdot_all : qDot (qAdd (qAdd (qScale a qOne) (qScale b u))
                             (qAdd (qScale c v) (qScale d (qComm u v)))) (qComm u v) = 0 := by
    rw [hlin]
    simp only [qDot, qZero]; grind
  rw [qDot_add_left, qDot_add_left, qDot_add_left,
      qDot_scale_left, qDot_scale_left, qDot_scale_left, qDot_scale_left,
      hdot1, hdotu, hdotv] at hdot_all
  have hnorm_ne : qNorm2 (qComm u v) ≠ 0 := by
    intro h0
    exact hcomm ((qNorm2_eq_zero_iff (qComm u v)).mp h0)
  have hd : d = 0 := by
    change a * 0 + b * 0 + (c * 0 + d * qNorm2 (qComm u v)) = 0 at hdot_all
    grind
  subst ha hd
  have hbc : qAdd (qScale b u) (qScale c v) = qZero := by
    simpa only [qScale_zero, qAdd_zero_left, qAdd_zero_right] using hlin
  have hb_comm : qScale b (qComm u v) = qZero := by
    have h1 : qComm (qAdd (qScale b u) (qScale c v)) v = qComm qZero v :=
      congrArg (fun x => qComm x v) hbc
    rw [qComm_add_left, qComm_scale_left, qComm_scale_left, qComm_self,
        qScale_qZero, qAdd_zero_right, qComm_zero_left] at h1
    exact h1
  have hc_comm : qScale c (qComm u v) = qZero := by
    have h1 : qComm u (qAdd (qScale b u) (qScale c v)) = qComm u qZero :=
      congrArg (fun x => qComm u x) hbc
    rw [qComm_add_right, qComm_scale_right, qComm_scale_right, qComm_self,
        qScale_qZero, qAdd_zero_left, qComm_zero_right] at h1
    exact h1
  have hb : b = 0 := by
    rcases (qScale_eq_zero_iff b (qComm u v)).mp hb_comm with h | h
    · exact h
    · exact False.elim (hcomm h)
  have hc : c = 0 := by
    rcases (qScale_eq_zero_iff c (qComm u v)).mp hc_comm with h | h
    · exact h
    · exact False.elim (hcomm h)
  exact ⟨rfl, hb, hc, rfl⟩

-- Abstract Frobenius 4-Line Wall (zero Mathlib):

/-- Minimal abstract associative algebra with no collapse (no zero divisors, `char ≠ 2`). -/
structure NoCollapseAssocAlg (α : Type u) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : α, mul one a = a
  mul_one : ∀ a : α, mul a one = a
  add_neg_self : ∀ a : α, add a (neg a) = zero
  neg_neg : ∀ a : α, neg (neg a) = a
  neg_mul : ∀ a b : α, mul (neg a) b = neg (mul a b)
  mul_neg : ∀ a b : α, mul a (neg b) = neg (mul a b)
  char_ne_two : ∀ x : α, add x x = zero → x = zero
  no_zero_div : ∀ x y : α, mul x y = zero → x = zero ∨ y = zero

/-- `QuatQ` is a concrete witness of `NoCollapseAssocAlg` (confirming non-vacuity). -/
def quatNoCollapseAssocAlg : NoCollapseAssocAlg QuatQ where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  mul_assoc := qMul_assoc
  one_mul := qMul_one_left
  mul_one := qMul_one_right
  add_neg_self a := by ext <;> simp only [qAdd, qNeg, qZero] <;> grind
  neg_neg a := by ext <;> simp only [qNeg] <;> grind
  neg_mul := qMul_neg_left
  mul_neg := qMul_neg_right
  char_ne_two x hx := by
    have hw := congrArg QuatQ.w hx
    have hx' := congrArg QuatQ.x hx
    have hy := congrArg QuatQ.y hx
    have hz := congrArg QuatQ.z hx
    simp only [qAdd, qZero] at hw hx' hy hz
    ext <;> simp only [qZero] <;> grind
  no_zero_div x y hxy := by
    have h0 : qNorm2 (qMul x y) = 0 := (qNorm2_eq_zero_iff _).mpr hxy
    rw [qNorm2_mul] at h0
    by_cases hx : qNorm2 x = 0
    · exact Or.inl ((qNorm2_eq_zero_iff x).mp hx)
    · exact Or.inr ((qNorm2_eq_zero_iff y).mp (by grind))

/-- **Theorem 2e (Two Turning Axes Force a Third — Why 3D Total Is Impossible):**
    In any associative algebra `A`, if `i² = -1`, `j² = -1`, and `ij = -ji`, then
    `k := ij` is automatically a third anticommuting unit imaginary axis (`k² = -1`,
    `ik = -ki`, `jk = -kj`). -/
theorem frobenius_two_axes_force_third {α : Type u} (A : NoCollapseAssocAlg α)
    {i j : α} (hi : A.mul i i = A.neg A.one) (hj : A.mul j j = A.neg A.one)
    (hij : A.mul i j = A.neg (A.mul j i)) :
    let k := A.mul i j
    A.mul k k = A.neg A.one ∧
    A.mul i k = A.neg (A.mul k i) ∧
    A.mul j k = A.neg (A.mul k j) := by
  intro k
  have hji : A.mul j i = A.neg (A.mul i j) := by
    have := congrArg A.neg hij
    rw [A.neg_neg] at this
    exact this.symm
  have hk2 : A.mul k k = A.neg A.one := by
    change A.mul (A.mul i j) (A.mul i j) = A.neg A.one
    rw [A.mul_assoc, ← A.mul_assoc j i j, hji, A.neg_mul, A.mul_neg,
        A.mul_assoc, ← A.mul_assoc i i, hi, hj,
        A.neg_mul, A.mul_neg, A.neg_neg, A.one_mul]
  have hik : A.mul i k = A.neg (A.mul k i) := by
    change A.mul i (A.mul i j) = A.neg (A.mul (A.mul i j) i)
    rw [← A.mul_assoc i i j, hi, A.neg_mul, A.one_mul,
        A.mul_assoc i j i, hji, A.mul_neg, A.neg_neg,
        ← A.mul_assoc i i j, hi, A.neg_mul, A.one_mul]
  have hjk : A.mul j k = A.neg (A.mul k j) := by
    change A.mul j (A.mul i j) = A.neg (A.mul (A.mul i j) j)
    rw [← A.mul_assoc j i j, hji, A.neg_mul, A.mul_assoc i j j, hj,
        A.mul_neg, A.mul_one, A.neg_neg]
  exact ⟨hk2, hik, hjk⟩

/-- **Theorem 2f (Frobenius's 4-Line Associativity Wall — Ceiling at `ℍ`):**
    In ANY associative algebra with no zero divisors and `char ≠ 2`, NO nonzero fourth
    axis `e` can simultaneously anticommute with nonzero `i`, `j`, and `i·j`!
    (Notice: the proof doesn't even require `ij = -ji` — two sign flips `(ij)e = +e(ij)`
    directly collide with `(ij)e = -e(ij)`!) -/
theorem frobenius_no_fourth_im_axis {α : Type u} (A : NoCollapseAssocAlg α)
    {i j e : α} (hi : i ≠ A.zero) (hj : j ≠ A.zero) (he : e ≠ A.zero)
    (hei : A.mul e i = A.neg (A.mul i e))
    (hej : A.mul e j = A.neg (A.mul j e))
    (heij : A.mul e (A.mul i j) = A.neg (A.mul (A.mul i j) e)) :
    False := by
  have hie : A.mul i e = A.neg (A.mul e i) := by
    have := congrArg A.neg hei; rw [A.neg_neg] at this; exact this.symm
  have hje : A.mul j e = A.neg (A.mul e j) := by
    have := congrArg A.neg hej; rw [A.neg_neg] at this; exact this.symm
  -- Two sign flips cancel under associativity: `(i·j)·e = +e·(i·j)`.
  have hpos : A.mul (A.mul i j) e = A.mul e (A.mul i j) := by
    rw [A.mul_assoc, hje, A.mul_neg, ← A.mul_assoc, hie, A.neg_mul, A.neg_neg, A.mul_assoc]
  -- Collide `(i·j)·e = +e·(i·j)` with `e·(i·j) = -(i·j)·e` to get `2·((i·j)·e) = 0`.
  have hself : A.mul (A.mul i j) e = A.neg (A.mul (A.mul i j) e) :=
    hpos.trans heij
  have hzero : A.mul (A.mul i j) e = A.zero := by
    apply A.char_ne_two
    calc
      A.add (A.mul (A.mul i j) e) (A.mul (A.mul i j) e)
          = A.add (A.mul (A.mul i j) e) (A.neg (A.mul (A.mul i j) e)) := by
              exact congrArg (A.add (A.mul (A.mul i j) e)) hself
      _ = A.zero := A.add_neg_self _
  rcases A.no_zero_div _ _ hzero with hij0 | he0
  · rcases A.no_zero_div _ _ hij0 with hi0 | hj0
    · exact hi hi0
    · exact hj hj0
  · exact he he0

-- Scale vs. Turn & Superposition inside `ℍ`:

/-- **Theorem 2g (Pure Turns Stay Pure Turns):**
    Composing unit quaternions (`‖u‖² = 1`) never introduces scale. -/
theorem unit_mul_preserves_norm {u v : QuatQ} (hu : qNorm2 u = 1) (hv : qNorm2 v = 1) :
    qNorm2 (qMul u v) = 1 := by
  rw [qNorm2_mul, hu, hv]
  grind

/-- **Theorem 2h (Polar Scale–Turn Decoupling):**
    Real scaling factors commute cleanly past quaternion turning composition. -/
theorem polar_scale_turn_decouple (r₁ r₂ : Rat) (u₁ u₂ : QuatQ) :
    qMul (qScale r₁ u₁) (qScale r₂ u₂) = qScale (r₁ * r₂) (qMul u₁ u₂) := by
  rw [qMul_scale_left, qMul_scale_right, ← qScale_mul]

/-- **Theorem 2i (Superposition Manufactures `0` — Destructive Interference):**
    While multiplication of nonzero actions never collapses (`qExp_never_zero`),
    adding opposite unit actions `1 + (-1)` creates exact zero. -/
theorem superposition_creates_zero :
    qAdd qOne (qNeg qOne) = qZero ∧ qNorm2 (qAdd qOne (qNeg qOne)) = 0 := by
  have h : qAdd qOne (qNeg qOne) = qZero := by
    ext <;> simp only [qAdd, qNeg, qOne, qZero] <;> grind
  exact ⟨h, (qNorm2_eq_zero_iff _).mpr h⟩

/-- Iterated additive superposition `n · q` inside `QuatQ`. -/
def iterAdd : Nat → QuatQ → QuatQ
  | 0,     _ => qZero
  | n + 1, q => qAdd (iterAdd n q) q

theorem iterAdd_eq_scale (n : Nat) (q : QuatQ) :
    iterAdd n q = qScale (n : Rat) q := by
  induction n with
  | zero => exact (qScale_zero q).symm
  | succ n ih =>
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      simp only [iterAdd, ih, Rat.natCast_add, h1, qScale_add, qScale_one]

/-- **Theorem 2j (Superposition Manufactures Discrete Counting `ℕ`):** -/
theorem superposition_creates_nat (n : Nat) :
    iterAdd n qOne = qScale (n : Rat) qOne ∧
    qNorm2 (iterAdd n qOne) = (n : Rat) * (n : Rat) := by
  have h := iterAdd_eq_scale n qOne
  refine ⟨h, ?_⟩
  rw [h, qNorm2_scale]
  have h1 : qNorm2 qOne = 1 := by simp only [qNorm2, qDot, qOne]; grind
  rw [h1]
  grind

/-- **Theorem 2k (Irrationality of `√2` in Pure Lean Core — Zero Mathlib):** -/
theorem no_rat_sq_eq_two : ¬ ∃ r : Rat, r * r = 2 := by
  rintro ⟨r, hr⟩
  have hden_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hden_rat_pos : (0 : Rat) < (r.den : Rat) := Rat.natCast_pos.mpr hden_pos
  have hden_ne : (r.den : Rat) ≠ 0 := by grind
  have hrat_eq : (r.num : Rat) * (r.num : Rat) = 2 * ((r.den : Rat) * (r.den : Rat)) := by
    have hdiv := rat_eq_num_div_den r
    rw [hdiv] at hr
    have hmul : ((r.num : Rat) / (r.den : Rat) * ((r.num : Rat) / (r.den : Rat))) *
        ((r.den : Rat) * (r.den : Rat)) = 2 * ((r.den : Rat) * (r.den : Rat)) :=
      congrArg (fun x => x * ((r.den : Rat) * (r.den : Rat))) hr
    grind
  let a : Nat := r.num.natAbs
  let b : Nat := r.den
  have ha_sq : ((a * a : Nat) : Rat) = (r.num : Rat) * (r.num : Rat) := by
    have h1 : ((a : Int) * (a : Int)) = r.num * r.num := Int.natAbs_mul_self' r.num
    have h2 : (((a : Int) * (a : Int) : Int) : Rat) = ((r.num * r.num : Int) : Rat) :=
      congrArg (fun z : Int => (z : Rat)) h1
    rw [Rat.intCast_mul, Rat.intCast_mul] at h2
    have h3 : ((a * a : Nat) : Rat) = (a : Rat) * (a : Rat) := Rat.natCast_mul a a
    have h4 : ((a : Int) : Rat) = (a : Rat) := rfl
    rw [h4] at h2
    exact h3.trans h2
  have hcast_eq : ((a * a : Nat) : Rat) = ((2 * (b * b) : Nat) : Rat) := by
    rw [ha_sq, hrat_eq]
    have h2 : ((2 : Nat) : Rat) = 2 := by decide
    rw [Rat.natCast_mul, Rat.natCast_mul, h2]
  have hnat_eq : a * a = 2 * (b * b) := by
    have hle1 : a * a ≤ 2 * (b * b) := Rat.natCast_le_natCast.mp (by rw [hcast_eq]; grind)
    have hle2 : 2 * (b * b) ≤ a * a := Rat.natCast_le_natCast.mp (by rw [hcast_eq]; grind)
    omega
  have heven_of_sq : ∀ n : Nat, (n * n) % 2 = 0 → 2 ∣ n := by
    intro n hn
    have hmod : (n % 2) * (n % 2) % 2 = 0 := by
      rw [← Nat.mul_mod]; exact hn
    have hnm : n % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact h0
      · rw [h1] at hmod; omega
    exact Nat.dvd_of_mod_eq_zero hnm
  have ha2 : 2 ∣ a := heven_of_sq a (by rw [hnat_eq]; omega)
  rcases ha2 with ⟨k, hk⟩
  have hb_eq : b * b = 2 * (k * k) := by
    have h1 : (2 * k) * (2 * k) = 2 * (b * b) := by rw [← hk, hnat_eq]
    have h2 : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
    have h3 : 2 * (2 * (k * k)) = 2 * (b * b) := h2.symm.trans h1
    omega
  have hb2 : 2 ∣ b := heven_of_sq b (by rw [hb_eq]; omega)
  have hgcd_dvd : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ⟨k, hk⟩ hb2
  have hcop : Nat.gcd a b = 1 := r.reduced
  rw [hcop] at hgcd_dvd
  rcases hgcd_dvd with ⟨m, hm⟩
  omega

/-- **Theorem 2l (Honest Boundary — Superposition Escapes Rational Scale):**
    Adding two orthogonal unit turns (`1 + i`) gives squared norm `2`, which has NO
    rational square root — proving that exact polar normalization of arbitrary
    superpositions requires Cauchy completion `ℝ`! -/
theorem superposition_creates_irrational_scale :
    qNorm2 (qAdd qOne qI) = 2 ∧ ¬ ∃ r : Rat, r * r = 2 := by
  refine ⟨?_, no_rat_sq_eq_two⟩
  simp only [qNorm2, qDot, qAdd, qOne, qI]
  grind

/-- **Theorem 2m (Universal Quadratic Identity of `ℍ`):**
    Every quaternion `q ∈ ℍ` satisfies `q² - 2·w·q + ‖q‖²·1 = 0`. -/
theorem quat_universal_quadratic (q : QuatQ) :
    qAdd (qSub (qMul q q) (qScale (2 * q.w) q)) (qScale (qNorm2 q) qOne) = qZero := by
  ext <;> simp only [qAdd, qSub, qMul, qScale, qNorm2, qDot, qOne, qZero] <;> grind

/-- **Theorem 2n (Entire 2-Sphere of Square Roots of `-1`):**
    Every pure imaginary unit axis `ω̂ ∈ S²` solves `ω² + 1 = 0`. -/
theorem quat_sq_add_one_sphere {ω : QuatQ} (hω : IsPureUnitIm ω) :
    qAdd (qMul ω ω) qOne = qZero := by
  rw [qMul_pureUnitIm_sq hω]
  ext <;> simp only [qAdd, qNegOne, qOne, qZero] <;> grind

theorem quat_sq_add_one_distinct_roots :
    qAdd (qMul qI qI) qOne = qZero ∧
    qAdd (qMul qJ qJ) qOne = qZero ∧
    qAdd (qMul qK qK) qOne = qZero ∧
    qI ≠ qJ ∧ qJ ≠ qK ∧ qI ≠ qK := by
  refine ⟨quat_sq_add_one_sphere qI_pureUnitIm,
          quat_sq_add_one_sphere qJ_pureUnitIm,
          quat_sq_add_one_sphere qK_pureUnitIm, ?_, ?_, ?_⟩
  · intro h; have := congrArg QuatQ.x h; simp only [qI, qJ] at this; grind
  · intro h; have := congrArg QuatQ.y h; simp only [qJ, qK] at this; grind
  · intro h; have := congrArg QuatQ.x h; simp only [qI, qK] at this; grind

-- =====================================================================
-- 3. OCTONION ACTION CHAINS (`𝕆 → Cl(0, 6)`) VS. SEDENION COLLAPSE (`𝕊`)
-- =====================================================================

-- Extra fast algebraic quaternion identities (keeping OctQ proofs coordinate-free & < 1s!):

private theorem qConj_conj (a : QuatQ) : qConj (qConj a) = a := by
  ext <;> simp only [qConj] <;> grind

private theorem qConj_sub (a b : QuatQ) : qConj (qSub a b) = qSub (qConj a) (qConj b) := by
  ext <;> simp only [qConj, qSub] <;> grind

private theorem qNorm2_conj (a : QuatQ) : qNorm2 (qConj a) = qNorm2 a := by
  simp only [qNorm2, qDot, qConj]; grind

private theorem qNorm2_add (u v : QuatQ) :
    qNorm2 (qAdd u v) = qNorm2 u + qNorm2 v + 2 * qDot u v := by
  simp only [qNorm2, qDot, qAdd]; grind

private theorem qNorm2_sub (u v : QuatQ) :
    qNorm2 (qSub u v) = qNorm2 u + qNorm2 v - 2 * qDot u v := by
  simp only [qNorm2, qDot, qSub]; grind

private theorem qMul_w_comm (a b : QuatQ) : (qMul a b).w = (qMul b a).w := by
  simp only [qMul]; grind

private theorem qDot_oct_cross (a b c d : QuatQ) :
    qDot (qMul a c) (qMul (qConj d) b) = qDot (qMul d a) (qMul b (qConj c)) := by
  rw [← qRel_w_eq_dot, ← qRel_w_eq_dot]
  simp only [qRel, qConj_mul, qConj_conj]
  rw [← qMul_assoc (qMul a c) (qConj b) d, qMul_w_comm,
      ← qMul_assoc d (qMul a c) (qConj b), ← qMul_assoc d a c, qMul_assoc (qMul d a) c (qConj b)]

private theorem qAdd_conj_eq_scale (p : QuatQ) :
    qAdd p (qConj p) = qScale (2 * p.w) qOne := by
  ext <;> simp only [qAdd, qConj, qScale, qOne] <;> grind

private theorem qMul_conj_left_eq_norm2 (q : QuatQ) :
    qMul (qConj q) q = qScale (qNorm2 q) qOne := by
  ext <;> simp only [qMul, qConj, qScale, qOne, qNorm2, qDot] <;> grind

private theorem qMul_sub_left (a b c : QuatQ) :
    qMul (qSub a b) c = qSub (qMul a c) (qMul b c) := by
  ext <;> simp only [qMul, qSub] <;> grind

private theorem qMul_sub_right (a b c : QuatQ) :
    qMul a (qSub b c) = qSub (qMul a b) (qMul a c) := by
  ext <;> simp only [qMul, qSub] <;> grind

/-- Octonions over `ℚ`: Cayley–Dickson doubling of `QuatQ`. -/
@[ext]
structure OctQ where
  lo : QuatQ
  hi : QuatQ

def octZero : OctQ := ⟨qZero, qZero⟩
def octOne  : OctQ := ⟨qOne, qZero⟩

def octAdd (x y : OctQ) : OctQ := ⟨qAdd x.lo y.lo, qAdd x.hi y.hi⟩
def octNeg (x : OctQ) : OctQ := ⟨qNeg x.lo, qNeg x.hi⟩
def octSub (x y : OctQ) : OctQ := ⟨qSub x.lo y.lo, qSub x.hi y.hi⟩
def octScale (s : Rat) (x : OctQ) : OctQ := ⟨qScale s x.lo, qScale s x.hi⟩
def octConj (x : OctQ) : OctQ := ⟨qConj x.lo, qNeg x.hi⟩

/-- Cayley–Dickson octonion product:
    `(a, b) · (c, d) = (a·c - d̄·b,  d·a + b·c̄)`. -/
def octMul (x y : OctQ) : OctQ :=
  ⟨qSub (qMul x.lo y.lo) (qMul (qConj y.hi) x.hi),
   qAdd (qMul y.hi x.lo) (qMul x.hi (qConj y.lo))⟩

def octDot (x y : OctQ) : Rat := qDot x.lo y.lo + qDot x.hi y.hi
def octNorm2 (x : OctQ) : Rat := qNorm2 x.lo + qNorm2 x.hi

/-- Standard orthonormal octonion basis `e₀ = 1`, `e₁..e₃ = i, j, k`,
    `e₄ = l`, `e₅..e₇ = i·l, j·l, k·l`. -/
def octBasis : Fin 8 → OctQ
  | ⟨0, _⟩ => ⟨qOne, qZero⟩
  | ⟨1, _⟩ => ⟨qI, qZero⟩
  | ⟨2, _⟩ => ⟨qJ, qZero⟩
  | ⟨3, _⟩ => ⟨qK, qZero⟩
  | ⟨4, _⟩ => ⟨qZero, qOne⟩
  | ⟨5, _⟩ => ⟨qZero, qI⟩
  | ⟨6, _⟩ => ⟨qZero, qJ⟩
  | ⟨7, _⟩ => ⟨qZero, qK⟩

theorem octMul_one_left (x : OctQ) : octMul octOne x = x := by
  apply OctQ.ext
  · simp only [octMul, octOne, qMul_one_left, qMul_zero_right]
    ext <;> simp only [qSub, qZero] <;> grind
  · simp only [octMul, octOne, qMul_one_right, qMul_zero_left, qAdd_zero_right]

theorem octMul_one_right (x : OctQ) : octMul x octOne = x := by
  apply OctQ.ext
  · simp only [octMul, octOne, qConj_qZero, qMul_one_right, qMul_zero_left]
    ext <;> simp only [qSub, qZero] <;> grind
  · simp only [octMul, octOne, qConj_qOne, qMul_zero_left, qMul_one_right, qAdd_zero_left]

def octUnitalMagma : UnitalMagma OctQ where
  mul := octMul
  one := octOne
  one_mul := octMul_one_left
  mul_one := octMul_one_right

private theorem qConj_neg (a : QuatQ) : qConj (qNeg a) = qNeg (qConj a) := by
  ext <;> simp only [qConj, qNeg] <;> grind

theorem octConj_conj (x : OctQ) : octConj (octConj x) = x := by
  apply OctQ.ext
  · exact qConj_conj x.lo
  · ext <;> simp only [octConj, qNeg] <;> grind

theorem octConj_mul (x y : OctQ) : octConj (octMul x y) = octMul (octConj y) (octConj x) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  apply OctQ.ext
  · simp only [octConj, octMul, qConj_sub, qConj_mul, qConj_conj, qConj_neg,
               qMul_neg_left, qMul_neg_right]
    ext <;> simp only [qSub, qNeg] <;> grind
  · simp only [octConj, octMul, qConj_conj, qMul_neg_left, qMul_neg_right]
    ext <;> simp only [qNeg, qAdd] <;> grind

theorem octMul_add_left (x y z : OctQ) :
    octMul (octAdd x y) z = octAdd (octMul x z) (octMul y z) := by
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  rcases z with ⟨c, d⟩
  apply OctQ.ext
  · simp only [octMul, octAdd, qMul_add_left, qMul_add_right]
    ext <;> simp only [qSub, qAdd] <;> grind
  · simp only [octMul, octAdd, qMul_add_left, qMul_add_right]
    ext <;> simp only [qAdd] <;> grind

theorem octMul_add_right (x y z : OctQ) :
    octMul x (octAdd y z) = octAdd (octMul x y) (octMul x z) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c₁, d₁⟩
  rcases z with ⟨c₂, d₂⟩
  apply OctQ.ext
  · simp only [octMul, octAdd, qConj_add, qMul_add_left, qMul_add_right]
    ext <;> simp only [qSub, qAdd] <;> grind
  · simp only [octMul, octAdd, qConj_add, qMul_add_left, qMul_add_right]
    ext <;> simp only [qAdd] <;> grind

theorem octMul_scale_left (s : Rat) (x y : OctQ) :
    octMul (octScale s x) y = octScale s (octMul x y) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  apply OctQ.ext
  · simp only [octMul, octScale, qMul_scale_left, qMul_scale_right]
    ext <;> simp only [qSub, qScale] <;> grind
  · simp only [octMul, octScale, qMul_scale_left, qMul_scale_right]
    ext <;> simp only [qAdd, qScale] <;> grind

theorem octMul_scale_right (s : Rat) (x y : OctQ) :
    octMul x (octScale s y) = octScale s (octMul x y) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  apply OctQ.ext
  · simp only [octMul, octScale, qConj_scale, qMul_scale_left, qMul_scale_right]
    ext <;> simp only [qSub, qScale] <;> grind
  · simp only [octMul, octScale, qConj_scale, qMul_scale_left, qMul_scale_right]
    ext <;> simp only [qAdd, qScale] <;> grind

theorem octMul_neg_right (x y : OctQ) : octMul x (octNeg y) = octNeg (octMul x y) := by
  have h : ∀ z : OctQ, octNeg z = octScale (-1) z := by
    intro z; ext <;> simp only [octNeg, octScale, qNeg, qScale] <;> grind
  rw [h y, octMul_scale_right, ← h]

theorem octMul_zero_left (x : OctQ) : octMul octZero x = octZero := by
  have h : octZero = octScale 0 octOne := by
    ext <;> simp only [octZero, octScale, octOne, qScale, qZero, qOne] <;> grind
  rw [h, octMul_scale_left]
  ext <;> simp only [octScale, qScale] <;> grind

/-- **Theorem 3a (Octonion Norm Multiplicativity — Degen's Eight-Square Identity):**
    `‖x · y‖² = ‖x‖² · ‖y‖²` for all `x, y ∈ 𝕆`, proved algebraically in `< 1s`
    with zero 8×8 coordinate explosion! -/
theorem octNorm2_mul (x y : OctQ) : octNorm2 (octMul x y) = octNorm2 x * octNorm2 y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [octNorm2, octMul]
  rw [qNorm2_sub, qNorm2_add, qDot_oct_cross a b c d,
      qNorm2_mul, qNorm2_mul, qNorm2_mul, qNorm2_mul, qNorm2_conj, qNorm2_conj]
  grind

/-- **Theorem 3b (Octonions Break Associativity):**
    Explicit witness `(e₁ · e₂) · e₄ ≠ e₁ · (e₂ · e₄)`. -/
theorem oct_not_assoc :
    ∃ a b c : OctQ, octMul (octMul a b) c ≠ octMul a (octMul b c) := by
  refine ⟨octBasis 1, octBasis 2, octBasis 4, ?_⟩
  intro h
  have hz := congrArg (fun o => o.hi.z) h
  simp only [octBasis, octMul, qMul, qConj, qSub, qAdd, qI, qJ, qOne, qZero] at hz
  grind

/-- **Theorem 3c (Octonions Have NO Faithful Single-Action Embedding):**
    Direct corollary of Cayley's Wall (`no_faithful_action_embedding_of_not_assoc`). -/
theorem oct_no_faithful_action_embedding {β : Type v} :
    ¬ ∃ Φ : OctQ → Action β,
        (∀ a b : OctQ, Φ a = Φ b → a = b) ∧
        (∀ a b : OctQ, Φ (octMul a b) = actComp (Φ a) (Φ b)) :=
  no_faithful_action_embedding_of_not_assoc octUnitalMagma oct_not_assoc

/-- **Theorem 3d (Octonion Left Alternativity — `a · (a · x) = (a · a) · x`):**
    Proved purely via associative quaternion identities (central trace `p + p̄`
    and central norm `q̄·q = q·q̄`), zero coordinate blowup! -/
theorem oct_left_alt (a x : OctQ) : octMul a (octMul a x) = octMul (octMul a a) x := by
  rcases a with ⟨p, q⟩
  rcases x with ⟨r, s⟩
  apply OctQ.ext
  · -- `.lo` component:
    -- LHS = p·(p·r - s̄·q) - conj(s·p + q·r̄)·q
    -- RHS = (p·p - q̄·q)·r - s̄·(q·p + q·p̄)
    simp only [octMul, qConj_add, qConj_mul, qConj_conj,
               qMul_sub_left, qMul_sub_right, qMul_add_left, qMul_add_right]
    rw [← qMul_assoc p p r,
        qMul_assoc (qConj p) (qConj s) q, qMul_assoc r (qConj q) q,
        qMul_conj_left_eq_norm2 q, ← qMul_real_comm (qNorm2 q) r]
    -- Combine `p·(s̄·q) + p̄·(s̄·q) = (p + p̄)·(s̄·q)` vs `s̄·(q·(p + p̄))`:
    have htr : qAdd (qMul p (qMul (qConj s) q)) (qMul (qConj p) (qMul (qConj s) q)) =
        qAdd (qMul (qConj s) (qMul q p)) (qMul (qConj s) (qMul q (qConj p))) := by
      rw [← qMul_add_left, ← qMul_add_right (qConj s), ← qMul_add_right q,
          qAdd_conj_eq_scale p, qMul_scale_left, qMul_one_left,
          qMul_scale_right, qMul_scale_right, qMul_one_right]
    generalize qMul (qMul p p) r = A
    generalize qMul (qScale (qNorm2 q) qOne) r = B
    have hA : qSub (qSub A (qMul p (qMul (qConj s) q)))
                   (qAdd (qMul (qConj p) (qMul (qConj s) q)) B) =
              qSub (qSub A B)
                   (qAdd (qMul p (qMul (qConj s) q)) (qMul (qConj p) (qMul (qConj s) q))) := by
      ext <;> simp only [qAdd, qSub] <;> grind
    rw [hA, htr]
  · -- `.hi` component:
    -- LHS = (s·p + q·r̄)·p + q·conj(p·r - s̄·q)
    -- RHS = s·(p·p - q̄·q) + (q·p + q·p̄)·r̄
    simp only [octMul, qConj_sub, qConj_mul, qConj_conj,
               qMul_sub_left, qMul_sub_right, qMul_add_left, qMul_add_right]
    rw [qMul_assoc s p p, qMul_assoc q (qConj r) p,
        ← qMul_assoc q (qConj r) (qConj p), ← qMul_assoc q (qConj q) s,
        qMul_qConj_eq_norm2 q, qMul_conj_left_eq_norm2 q, qMul_real_comm (qNorm2 q) s]
    have htr : qAdd (qMul q (qMul (qConj r) p)) (qMul (qMul q (qConj r)) (qConj p)) =
        qAdd (qMul (qMul q p) (qConj r)) (qMul (qMul q (qConj p)) (qConj r)) := by
      rw [← qMul_assoc q (qConj r) p, ← qMul_add_right (qMul q (qConj r)),
          ← qMul_add_left (qMul q p), ← qMul_add_right q,
          qAdd_conj_eq_scale p, qMul_scale_right, qMul_one_right,
          qMul_scale_right, qMul_scale_left, qMul_one_right]
    generalize qMul s (qMul p p) = A
    generalize qMul s (qScale (qNorm2 q) qOne) = B
    have hB : qAdd (qAdd A (qMul q (qMul (qConj r) p)))
                   (qSub (qMul (qMul q (qConj r)) (qConj p)) B) =
              qAdd (qSub A B)
                   (qAdd (qMul q (qMul (qConj r) p)) (qMul (qMul q (qConj r)) (qConj p))) := by
      ext <;> simp only [qAdd, qSub] <;> grind
    rw [hB, htr]

/-- **Theorem 3e (Octonion Right Alternativity — `(x · a) · a = x · (a · a)`):**
    4-line corollary of `oct_left_alt` via anti-involution `octConj_mul`! -/
theorem oct_right_alt (x a : OctQ) : octMul (octMul x a) a = octMul x (octMul a a) := by
  have h := oct_left_alt (octConj a) (octConj x)
  have hconj := congrArg octConj h
  simp only [octConj_mul, octConj_conj] at hconj
  exact hconj

-- Octonion Left-Action Operator Chains (`𝕆 → Cl(0, 6)`):

/-- Octonion left-multiplication operator `L_a(x) = a · x`. -/
def octLeft (a : OctQ) : Action OctQ := fun x => octMul a x

/-- **Theorem 3f (Octonion Operator Chains ARE Associative):** -/
theorem octLeft_chain_assoc (a b c : OctQ) :
    actComp (actComp (octLeft a) (octLeft b)) (octLeft c) =
      actComp (octLeft a) (actComp (octLeft b) (octLeft c)) := rfl

/-- **Theorem 3g (Unit Octonion Actions Preserve Norm):** -/
theorem octLeft_unit_preserves_norm {u : OctQ} (hu : octNorm2 u = 1) (x : OctQ) :
    octNorm2 (octLeft u x) = octNorm2 x := by
  simp only [octLeft, octNorm2_mul, hu]
  grind

/-- **Theorem 3h (Operator Chains Do NOT Collapse to a Single Octonion):**
    Composing `L_{e₁}` and `L_{e₂}` produces a genuine 2-step operator that equals
    NO single `L_c`! -/
theorem octLeft_chain_no_single_collapse :
    ∃ a b : OctQ, ¬ ∃ c : OctQ, actComp (octLeft a) (octLeft b) = octLeft c := by
  refine ⟨octBasis 1, octBasis 2, ?_⟩
  rintro ⟨c, hc⟩
  have hc_eq : octMul (octBasis 1) (octBasis 2) = c := by
    have h1 := congrFun hc octOne
    simp only [actComp, octLeft, octMul_one_right] at h1
    exact h1
  have h4 := congrFun hc (octBasis 4)
  simp only [actComp, octLeft] at h4
  rw [← hc_eq] at h4
  have hz := congrArg (fun o => o.hi.z) h4
  simp only [octBasis, octMul, qMul, qConj, qSub, qAdd, qI, qJ, qOne, qZero] at hz
  grind

/-- **Theorem 3i (Polarized Left Alternativity):**
    `L_a(L_b(x)) + L_b(L_a(x)) = L_{ab + ba}(x)` for all `a, b, x ∈ 𝕆`. -/
theorem octLeft_polarized_alt (a b x : OctQ) :
    octAdd (octLeft a (octLeft b x)) (octLeft b (octLeft a x)) =
      octLeft (octAdd (octMul a b) (octMul b a)) x := by
  have h := oct_left_alt (octAdd a b) x
  have ha := oct_left_alt a x
  have hb := oct_left_alt b x
  simp only [octLeft]
  rw [octMul_add_left a b (octMul (octAdd a b) x),
      octMul_add_left a b x,
      octMul_add_right a (octMul a x) (octMul b x),
      octMul_add_right b (octMul a x) (octMul b x),
      octMul_add_right (octAdd a b) a b,
      octMul_add_left a b a, octMul_add_left a b b,
      octMul_add_left, octMul_add_left, octMul_add_left,
      ha, hb] at h
  rw [octMul_add_left]
  -- Cancel `(a·a)·x` and `(b·b)·x` from both sides:
  generalize octMul (octMul a a) x = AA at h
  generalize octMul (octMul b b) x = BB at h
  generalize octMul a (octMul b x) = ABx at h ⊢
  generalize octMul b (octMul a x) = BAx at h ⊢
  generalize octMul (octMul a b) x = AB_x at h ⊢
  generalize octMul (octMul b a) x = BA_x at h ⊢
  apply OctQ.ext
  · have hlo := congrArg OctQ.lo h
    ext
    · have := congrArg QuatQ.w hlo; simp only [octAdd, qAdd] at this ⊢; grind
    · have := congrArg QuatQ.x hlo; simp only [octAdd, qAdd] at this ⊢; grind
    · have := congrArg QuatQ.y hlo; simp only [octAdd, qAdd] at this ⊢; grind
    · have := congrArg QuatQ.z hlo; simp only [octAdd, qAdd] at this ⊢; grind
  · have hhi := congrArg OctQ.hi h
    ext
    · have := congrArg QuatQ.w hhi; simp only [octAdd, qAdd] at this ⊢; grind
    · have := congrArg QuatQ.x hhi; simp only [octAdd, qAdd] at this ⊢; grind
    · have := congrArg QuatQ.y hhi; simp only [octAdd, qAdd] at this ⊢; grind
    · have := congrArg QuatQ.z hhi; simp only [octAdd, qAdd] at this ⊢; grind

/-- Pure imaginary octonions satisfy `u² = -‖u‖² · 1`. -/
theorem oct_pureIm_sq {u : OctQ} (hu : u.lo.w = 0) :
    octMul u u = octScale (-octNorm2 u) octOne := by
  rcases u with ⟨p, q⟩
  simp only at hu
  apply OctQ.ext
  · simp only [octMul, octScale, octOne, octNorm2]
    have hp2 : qMul p p = qScale (-qNorm2 p) qOne := by
      have hc := qConj_pureIm hu
      have h1 := qMul_qConj_eq_norm2 p
      rw [hc, qMul_neg_right] at h1
      have h2 := congrArg qNeg h1
      ext <;> simp only [qNeg, qScale, qOne] at h2 ⊢ <;> grind
    rw [hp2, qMul_conj_left_eq_norm2 q]
    ext <;> simp only [qSub, qScale, qOne] <;> grind
  · simp only [octMul, octScale, octOne, qConj_pureIm hu, qMul_neg_right]
    ext <;> simp only [qAdd, qNeg, qScale, qZero] <;> grind

/-- **Theorem 3j (Coordinate-Free Clifford Relation on All of `Im(𝕆)`):**
    For ANY two pure imaginary octonions `u, v` (`u.lo.w = 0`, `v.lo.w = 0`),
      `L_u ∘ L_v + L_v ∘ L_u = (-2 ⟨u, v⟩) · Id`! -/
theorem octLeft_clifford_general {u v : OctQ} (hu : u.lo.w = 0) (hv : v.lo.w = 0) (x : OctQ) :
    octAdd (octLeft u (octLeft v x)) (octLeft v (octLeft u x)) =
      octScale (-2 * octDot u v) x := by
  rw [octLeft_polarized_alt]
  have huv_im : (octAdd u v).lo.w = 0 := by simp only [octAdd, qAdd, hu, hv]; grind
  have hsq_sum := oct_pureIm_sq huv_im
  have hsq_u := oct_pureIm_sq hu
  have hsq_v := oct_pureIm_sq hv
  rw [octMul_add_left, octMul_add_right, octMul_add_right, hsq_u, hsq_v] at hsq_sum
  have hnorm_add : octNorm2 (octAdd u v) = octNorm2 u + octNorm2 v + 2 * octDot u v := by
    simp only [octNorm2, octDot, octAdd, qNorm2_add]; grind
  rw [hnorm_add] at hsq_sum
  have hanti : octAdd (octMul u v) (octMul v u) = octScale (-2 * octDot u v) octOne := by
    generalize octMul u v = UV at hsq_sum ⊢
    generalize octMul v u = VU at hsq_sum ⊢
    apply OctQ.ext
    · have hlo := congrArg OctQ.lo hsq_sum
      ext
      · have := congrArg QuatQ.w hlo; simp only [octAdd, octScale, octOne, qAdd, qScale, qOne] at this ⊢; grind
      · have := congrArg QuatQ.x hlo; simp only [octAdd, octScale, octOne, qAdd, qScale, qOne] at this ⊢; grind
      · have := congrArg QuatQ.y hlo; simp only [octAdd, octScale, octOne, qAdd, qScale, qOne] at this ⊢; grind
      · have := congrArg QuatQ.z hlo; simp only [octAdd, octScale, octOne, qAdd, qScale, qOne] at this ⊢; grind
    · have hhi := congrArg OctQ.hi hsq_sum
      ext
      · have := congrArg QuatQ.w hhi; simp only [octAdd, octScale, octOne, qAdd, qScale, qZero] at this ⊢; grind
      · have := congrArg QuatQ.x hhi; simp only [octAdd, octScale, octOne, qAdd, qScale, qZero] at this ⊢; grind
      · have := congrArg QuatQ.y hhi; simp only [octAdd, octScale, octOne, qAdd, qScale, qZero] at this ⊢; grind
      · have := congrArg QuatQ.z hhi; simp only [octAdd, octScale, octOne, qAdd, qScale, qZero] at this ⊢; grind
  simp only [octLeft]
  rw [hanti, octMul_scale_left, octMul_one_left]

theorem octBasis_pureIm (k : Fin 8) (hk : k.val ≠ 0) : (octBasis k).lo.w = 0 := by
  match k with
  | ⟨0, _⟩ => exact False.elim (hk rfl)
  | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

theorem octBasis_norm2 (k : Fin 8) : octNorm2 (octBasis k) = 1 := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
      simp only [octBasis, octNorm2, qNorm2, qDot, qOne, qI, qJ, qK, qZero]
      grind

theorem octBasis_dot_zero {j k : Fin 8} (hjk : j ≠ k) :
    octDot (octBasis j) (octBasis k) = 0 := by
  match j, k with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
  | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ | ⟨7, _⟩, ⟨7, _⟩ =>
      exact False.elim (hjk rfl)
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩ | ⟨0, _⟩, ⟨6, _⟩ | ⟨0, _⟩, ⟨7, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩ | ⟨1, _⟩, ⟨6, _⟩ | ⟨1, _⟩, ⟨7, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩ | ⟨2, _⟩, ⟨6, _⟩ | ⟨2, _⟩, ⟨7, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩ | ⟨3, _⟩, ⟨6, _⟩ | ⟨3, _⟩, ⟨7, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨5, _⟩ | ⟨4, _⟩, ⟨6, _⟩ | ⟨4, _⟩, ⟨7, _⟩
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩ | ⟨5, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨6, _⟩ | ⟨5, _⟩, ⟨7, _⟩
  | ⟨6, _⟩, ⟨0, _⟩ | ⟨6, _⟩, ⟨1, _⟩ | ⟨6, _⟩, ⟨2, _⟩ | ⟨6, _⟩, ⟨3, _⟩ | ⟨6, _⟩, ⟨4, _⟩ | ⟨6, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨7, _⟩
  | ⟨7, _⟩, ⟨0, _⟩ | ⟨7, _⟩, ⟨1, _⟩ | ⟨7, _⟩, ⟨2, _⟩ | ⟨7, _⟩, ⟨3, _⟩ | ⟨7, _⟩, ⟨4, _⟩ | ⟨7, _⟩, ⟨5, _⟩ | ⟨7, _⟩, ⟨6, _⟩ =>
      simp only [octBasis, octDot, qDot, qOne, qI, qJ, qK, qZero]
      grind

/-- **Theorem 3k (Clifford Squares: `L_{e_k}² = -Id` for every `k ∈ {1..7}`):** -/
theorem octLeft_clifford_sq (k : Fin 8) (hk : k.val ≠ 0) (x : OctQ) :
    octLeft (octBasis k) (octLeft (octBasis k) x) = octNeg x := by
  simp only [octLeft]
  rw [oct_left_alt, oct_pureIm_sq (octBasis_pureIm k hk), octBasis_norm2 k,
      octMul_scale_left, octMul_one_left]
  ext <;> simp only [octScale, octNeg, qScale, qNeg] <;> grind

/-- **Theorem 3l (Clifford Anticommutation: `L_{e_j} L_{e_k} + L_{e_k} L_{e_j} = 0` for `j ≠ k`):** -/
theorem octLeft_clifford_anticomm (j k : Fin 8) (hj : j.val ≠ 0) (hk : k.val ≠ 0)
    (hjk : j ≠ k) (x : OctQ) :
    octAdd (octLeft (octBasis j) (octLeft (octBasis k) x))
           (octLeft (octBasis k) (octLeft (octBasis j) x)) = octZero := by
  rw [octLeft_clifford_general (octBasis_pureIm j hj) (octBasis_pureIm k hk) x,
      octBasis_dot_zero hjk]
  ext <;> simp only [octScale, octZero, qScale, qZero] <;> grind

/-- **Theorem 3m (Exact `Cl(0, 6)` Collapse — Volume Relation `L_{e₁}⋯L_{e₇} = -Id`):**
    The 7-fold product of all 7 imaginary octonion left actions is `-Id`, so the 7th
    generator is ALREADY generated by the 6-step chain `L_{e₇} = L_{e₁} ∘ L_{e₂} ∘ L_{e₃} ∘ L_{e₄} ∘ L_{e₅} ∘ L_{e₆}`!
    This explains precisely why octonion action chains form `Cl(0, 6)` (dimension `2⁶ = 64 = 8×8`)
    rather than `Cl(0, 7)` (dimension `128`). -/
theorem octLeft_volume_seven_eq_neg (x : OctQ) :
    octLeft (octBasis 1) (octLeft (octBasis 2) (octLeft (octBasis 3)
      (octLeft (octBasis 4) (octLeft (octBasis 5) (octLeft (octBasis 6)
        (octLeft (octBasis 7) x)))))) = octNeg x := by
  ext <;>
    simp only [octLeft, octBasis, octMul, octNeg, qMul, qConj, qSub, qAdd, qNeg,
               qOne, qI, qJ, qK, qZero] <;> grind

theorem octLeft_e7_eq_six_chain :
    actComp (octLeft (octBasis 1))
      (actComp (octLeft (octBasis 2))
        (actComp (octLeft (octBasis 3))
          (actComp (octLeft (octBasis 4))
            (actComp (octLeft (octBasis 5)) (octLeft (octBasis 6)))))) =
      octLeft (octBasis 7) := by
  funext x
  have hvol := octLeft_volume_seven_eq_neg (octLeft (octBasis 7) x)
  have hsq := octLeft_clifford_sq 7 (by decide) x
  rw [hsq] at hvol
  -- Pull `octNeg` out of each linear `octLeft`:
  simp only [octLeft] at hvol ⊢
  rw [octMul_neg_right, octMul_neg_right, octMul_neg_right,
      octMul_neg_right, octMul_neg_right, octMul_neg_right] at hvol
  have hneg_inj : ∀ u v : OctQ, octNeg u = octNeg v → u = v := by
    intro u v huv
    have h1 := congrArg octNeg huv
    have hnn : ∀ w : OctQ, octNeg (octNeg w) = w := by
      intro w; ext <;> simp only [octNeg, qNeg] <;> grind
    rw [hnn, hnn] at h1
    exact h1
  exact hneg_inj _ _ hvol

-- Sedenions `SedQ` (Cayley–Dickson doubling of `OctQ` — the total cliff):

/-- Sedenions over `ℚ`: Cayley–Dickson doubling of `OctQ`. -/
@[ext]
structure SedQ where
  lo : OctQ
  hi : OctQ

def sedZero : SedQ := ⟨octZero, octZero⟩
def sedOne  : SedQ := ⟨octOne, octZero⟩

def sedAdd (x y : SedQ) : SedQ := ⟨octAdd x.lo y.lo, octAdd x.hi y.hi⟩
def sedNeg (x : SedQ) : SedQ := ⟨octNeg x.lo, octNeg x.hi⟩
def sedSub (x y : SedQ) : SedQ := ⟨octSub x.lo y.lo, octSub x.hi y.hi⟩
def sedScale (s : Rat) (x : SedQ) : SedQ := ⟨octScale s x.lo, octScale s x.hi⟩
def sedConj (x : SedQ) : SedQ := ⟨octConj x.lo, octNeg x.hi⟩

/-- Cayley–Dickson sedenion product (identical doubling formula). -/
def sedMul (x y : SedQ) : SedQ :=
  ⟨octSub (octMul x.lo y.lo) (octMul (octConj y.hi) x.hi),
   octAdd (octMul y.hi x.lo) (octMul x.hi (octConj y.lo))⟩

def sedNorm2 (x : SedQ) : Rat := octNorm2 x.lo + octNorm2 x.hi

/-- Standard 16-dimensional orthonormal sedenion basis `e₀..e₁₅`. -/
def sedBasis : Fin 16 → SedQ
  | ⟨0, _⟩  => ⟨octBasis 0, octZero⟩
  | ⟨1, _⟩  => ⟨octBasis 1, octZero⟩
  | ⟨2, _⟩  => ⟨octBasis 2, octZero⟩
  | ⟨3, _⟩  => ⟨octBasis 3, octZero⟩
  | ⟨4, _⟩  => ⟨octBasis 4, octZero⟩
  | ⟨5, _⟩  => ⟨octBasis 5, octZero⟩
  | ⟨6, _⟩  => ⟨octBasis 6, octZero⟩
  | ⟨7, _⟩  => ⟨octBasis 7, octZero⟩
  | ⟨8, _⟩  => ⟨octZero, octBasis 0⟩
  | ⟨9, _⟩  => ⟨octZero, octBasis 1⟩
  | ⟨10, _⟩ => ⟨octZero, octBasis 2⟩
  | ⟨11, _⟩ => ⟨octZero, octBasis 3⟩
  | ⟨12, _⟩ => ⟨octZero, octBasis 4⟩
  | ⟨13, _⟩ => ⟨octZero, octBasis 5⟩
  | ⟨14, _⟩ => ⟨octZero, octBasis 6⟩
  | ⟨15, _⟩ => ⟨octZero, octBasis 7⟩
  | ⟨_ + 16, h⟩ => absurd h (by omega)

/-- Explicit pure-imaginary sedenion zero-divisor pair `sedA = e₁ + e₁₁`, `sedB = e₄ + e₁₄`. -/
def sedA : SedQ := sedAdd (sedBasis 1) (sedBasis 11)
def sedB : SedQ := sedAdd (sedBasis 4) (sedBasis 14)

/-- **Theorem 3n (Sedenion Collapse — Explicit Nonzero Zero Divisors):**
    `sedA` and `sedB` each have squared norm `2` (nonzero!), yet `sedA · sedB = 0`! -/
theorem sed_zero_divisor :
    sedA ≠ sedZero ∧ sedB ≠ sedZero ∧
    sedNorm2 sedA = 2 ∧ sedNorm2 sedB = 2 ∧
    sedMul sedA sedB = sedZero := by
  have hA_ne : sedA ≠ sedZero := by
    intro h
    have hx := congrArg (fun s => s.lo.lo.x) h
    simp only [sedA, sedAdd, sedBasis, sedZero, octAdd, octBasis, octZero,
               qAdd, qI, qZero] at hx
    grind
  have hB_ne : sedB ≠ sedZero := by
    intro h
    have hw := congrArg (fun s => s.lo.hi.w) h
    simp only [sedB, sedAdd, sedBasis, sedZero, octAdd, octBasis, octZero,
               qAdd, qOne, qZero] at hw
    grind
  have hAn : sedNorm2 sedA = 2 := by
    simp only [sedA, sedNorm2, sedAdd, sedBasis, octNorm2, octAdd, octBasis, octZero,
               qNorm2, qDot, qAdd, qI, qK, qZero]
    grind
  have hBn : sedNorm2 sedB = 2 := by
    simp only [sedB, sedNorm2, sedAdd, sedBasis, octNorm2, octAdd, octBasis, octZero,
               qNorm2, qDot, qAdd, qOne, qJ, qZero]
    grind
  have hmul : sedMul sedA sedB = sedZero := by
    ext <;>
      simp only [sedA, sedB, sedMul, sedAdd, sedBasis, sedZero,
                 octMul, octAdd, octSub, octConj, octBasis, octZero,
                 qMul, qAdd, qSub, qConj, qNeg, qOne, qI, qJ, qK, qZero] <;> grind
  exact ⟨hA_ne, hB_ne, hAn, hBn, hmul⟩

/-- **Theorem 3o (Sedenions Shatter Multiplicative Norm):** -/
theorem sed_norm_not_mul :
    ¬ ∀ a b : SedQ, sedNorm2 (sedMul a b) = sedNorm2 a * sedNorm2 b := by
  intro hall
  have h := hall sedA sedB
  rcases sed_zero_divisor with ⟨_, _, hAn, hBn, hmul⟩
  rw [hmul, hAn, hBn] at h
  simp only [sedNorm2, sedZero, octNorm2, octZero, qNorm2, qDot, qZero] at h
  grind

/-- **Theorem 3p (Sedenions Shatter Left Alternativity):**
    3-line kill-shot from the pure-imaginary zero divisor pair `(sedA, sedB)`:
    `sedA · (sedA · sedB) = 0`, whereas `(sedA · sedA) · sedB = (-2) · sedB ≠ 0`! -/
theorem sed_not_left_alt :
    ∃ a x : SedQ, sedMul a (sedMul a x) ≠ sedMul (sedMul a a) x := by
  refine ⟨sedA, sedB, ?_⟩
  intro h
  have hlo := congrArg (fun s => s.lo.hi.w) h
  simp only [sedA, sedB, sedMul, sedAdd, sedBasis,
             octMul, octAdd, octSub, octConj, octBasis, octZero,
             qMul, qAdd, qSub, qConj, qNeg, qOne, qI, qJ, qK, qZero] at hlo
  grind

/-- **Theorem 3q (Sedenions Shatter Right Alternativity Too):**
    The exact same pair `(sedA, sedB)` breaks right alternativity:
    `(sedA · sedB) · sedB = 0`, whereas `sedA · (sedB · sedB) = (-2) · sedA ≠ 0`! -/
theorem sed_not_right_alt :
    ∃ x a : SedQ, sedMul (sedMul x a) a ≠ sedMul x (sedMul a a) := by
  refine ⟨sedA, sedB, ?_⟩
  intro h
  have hlo := congrArg (fun s => s.lo.lo.x) h
  simp only [sedA, sedB, sedMul, sedAdd, sedBasis,
             octMul, octAdd, octSub, octConj, octBasis, octZero,
             qMul, qAdd, qSub, qConj, qNeg, qOne, qI, qJ, qK, qZero] at hlo
  grind

-- =====================================================================
-- 4. UNIFIED WITH `Kernel.Axioms` — SELF-CLOSURE (`Redundant`) VS. CHAINS (`Independent`)
-- =====================================================================

/-- Judgments for composable actions inside `Kernel.Axioms.RuleSystem`:
    - `qClosed f`: `f` is a self-closing quaternion action (`∃ q, f = qLeftAct q`).
    - `octNormAction f`: `f` is a norm-preserving octonion operator chain (`Cl(0, 6)`). -/
inductive ActionJudgment where
  | qClosed       : Action QuatQ → ActionJudgment
  | octNormAction : Action OctQ → ActionJudgment

inductive ActionRuleId where
  | qId          : ActionRuleId
  | qGen         : ActionRuleId
  | qComp        : ActionRuleId
  | octId        : ActionRuleId
  | octUnitGen   : ActionRuleId
  | octChainComp : ActionRuleId
  deriving DecidableEq, Repr

/-- Unified pure `Kernel.Axioms.RuleSystem` for composable actions across `ℍ` and `𝕆 → Cl(0, 6)`. -/
abbrev actionRuleSystem : Kernel.Axioms.RuleSystem.{0, 0} ActionJudgment where
  Id := ActionRuleId
  step
    | .qId => Kernel.Axioms.axiomRule (.qClosed actId)
    | .qGen => Kernel.Axioms.axiomSchemaRule fun j => ∃ q : QuatQ, j = .qClosed (qLeftAct q)
    | .qComp => fun P c =>
        ∃ f g : Action QuatQ,
          P = (fun p => p = .qClosed f ∨ p = .qClosed g) ∧
          c = .qClosed (actComp f g)
    | .octId => Kernel.Axioms.axiomRule (.octNormAction actId)
    | .octUnitGen => Kernel.Axioms.axiomSchemaRule fun j =>
        ∃ u : OctQ, octNorm2 u = 1 ∧ j = .octNormAction (octLeft u)
    | .octChainComp => fun P c =>
        ∃ f g : Action OctQ,
          P = (fun p => p = .octNormAction f ∨ p = .octNormAction g) ∧
          c = .octNormAction (actComp f g)

/-- **Theorem 4a (Soundness of `actionRuleSystem`):**
    - Every derivable `.qClosed f` IS a single closed quaternion action `qLeftAct q`.
    - Every derivable `.octNormAction f` preserves `octNorm2` identically. -/
theorem actionRuleSystem_sound {j : ActionJudgment}
    (hd : Kernel.Axioms.Derives actionRuleSystem j) :
    match j with
    | .qClosed f       => ∃ q : QuatQ, f = qLeftAct q
    | .octNormAction f => ∀ x : OctQ, octNorm2 (f x) = octNorm2 x := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | qId =>
          rcases h with ⟨_, rfl⟩
          exact ⟨qOne, funext fun x => (qMul_one_left x).symm⟩
      | qGen =>
          rcases h with ⟨_, q, rfl⟩
          exact ⟨q, rfl⟩
      | qComp =>
          rcases h with ⟨f, g, rfl, rfl⟩
          rcases ih (.qClosed f) (Or.inl rfl) with ⟨a, rfl⟩
          rcases ih (.qClosed g) (Or.inr rfl) with ⟨b, rfl⟩
          exact ⟨qMul a b, qLeftAct_comp a b⟩
      | octId =>
          rcases h with ⟨_, rfl⟩
          intro x; rfl
      | octUnitGen =>
          rcases h with ⟨_, u, hu, rfl⟩
          exact octLeft_unit_preserves_norm hu
      | octChainComp =>
          rcases h with ⟨f, g, rfl, rfl⟩
          intro x
          have hf := ih (.octNormAction f) (Or.inl rfl)
          have hg := ih (.octNormAction g) (Or.inr rfl)
          simp only [actComp, hf, hg]

theorem actionRuleSystem_qLeft_derives (q : QuatQ) :
    Kernel.Axioms.Derives actionRuleSystem (.qClosed (qLeftAct q)) :=
  Kernel.Axioms.Derives.step (S := actionRuleSystem) .qGen ⟨rfl, q, rfl⟩
    (fun _ hp => False.elim hp)

theorem actionRuleSystem_octBasis_derives (k : Fin 8) :
    Kernel.Axioms.Derives actionRuleSystem (.octNormAction (octLeft (octBasis k))) :=
  Kernel.Axioms.Derives.step (S := actionRuleSystem) .octUnitGen
    ⟨rfl, octBasis k, octBasis_norm2 k, rfl⟩ (fun _ hp => False.elim hp)

theorem actionRuleSystem_octChain_derives {f g : Action OctQ}
    (hf : Kernel.Axioms.Derives actionRuleSystem (.octNormAction f))
    (hg : Kernel.Axioms.Derives actionRuleSystem (.octNormAction g)) :
    Kernel.Axioms.Derives actionRuleSystem (.octNormAction (actComp f g)) := by
  refine Kernel.Axioms.Derives.step (S := actionRuleSystem) .octChainComp ⟨f, g, rfl, rfl⟩ ?_
  rintro p (rfl | rfl)
  · exact hf
  · exact hg

/-- **Theorem 4b (Quaternion Self-Closure = `Kernel.Axioms.Redundant` Composition Rule!):**
    Because `ℍ` is associative (`qLeftAct_comp`), composing quaternion actions never
    leaves `.qGen` — so `.qComp` is strictly REDUNDANT in `actionRuleSystem`! -/
theorem actionRuleSystem_qComp_redundant :
    Kernel.Axioms.Redundant actionRuleSystem .qComp := by
  intro c hc
  induction hc with
  | step i h sub ih =>
      cases i with
      | qComp =>
          rcases h with ⟨f, g, rfl, rfl⟩
          rcases actionRuleSystem_sound (sub (.qClosed f) (Or.inl rfl)) with ⟨a, rfl⟩
          rcases actionRuleSystem_sound (sub (.qClosed g) (Or.inr rfl)) with ⟨b, rfl⟩
          rw [qLeftAct_comp]
          exact Kernel.Axioms.Derives.step (S := actionRuleSystem.without .qComp)
            ⟨.qGen, by decide⟩ ⟨rfl, qMul a b, rfl⟩ (fun _ hp => False.elim hp)
      | qId =>
          exact Kernel.Axioms.Derives.step (S := actionRuleSystem.without .qComp)
            ⟨.qId, by decide⟩ h ih
      | qGen =>
          exact Kernel.Axioms.Derives.step (S := actionRuleSystem.without .qComp)
            ⟨.qGen, by decide⟩ h ih
      | octId =>
          exact Kernel.Axioms.Derives.step (S := actionRuleSystem.without .qComp)
            ⟨.octId, by decide⟩ h ih
      | octUnitGen =>
          exact Kernel.Axioms.Derives.step (S := actionRuleSystem.without .qComp)
            ⟨.octUnitGen, by decide⟩ h ih
      | octChainComp =>
          exact Kernel.Axioms.Derives.step (S := actionRuleSystem.without .qComp)
            ⟨.octChainComp, by decide⟩ h ih

/-- **Theorem 4c (Octonion `Cl(0, 6)` Chains = `Kernel.Axioms.Independent` Composition Rule!):**
    In sharp contrast to `ℍ`, composing unit octonion actions creates genuinely NEW
    norm-preserving operators not present in `.octUnitGen` (`octLeft_chain_no_single_collapse`) —
    so `.octChainComp` is strictly INDEPENDENT in `actionRuleSystem`! -/
theorem actionRuleSystem_octChainComp_independent :
    Kernel.Axioms.Independent actionRuleSystem .octChainComp := by
  let f : Action OctQ := actComp (octLeft (octBasis 1)) (octLeft (octBasis 2))
  refine ⟨.octNormAction f,
          actionRuleSystem_octChain_derives (actionRuleSystem_octBasis_derives 1)
            (actionRuleSystem_octBasis_derives 2), ?_⟩
  intro hd
  have hno : ¬ ∃ c : OctQ, f = octLeft c := by
    rintro ⟨c, hc⟩
    have hc_eq : octMul (octBasis 1) (octBasis 2) = c := by
      have h1 := congrFun hc octOne
      simp only [f, actComp, octLeft, octMul_one_right] at h1
      exact h1
    have h4 := congrFun hc (octBasis 4)
    simp only [f, actComp, octLeft] at h4
    rw [← hc_eq] at h4
    have hz := congrArg (fun o => o.hi.z) h4
    simp only [octBasis, octMul, qMul, qConj, qSub, qAdd, qI, qJ, qOne, qZero] at hz
    grind
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hj : j.val with
      | qId =>
          rw [hj] at hstep; rcases hstep with ⟨_, heq⟩; cases heq
      | qGen =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, heq⟩; cases heq
      | qComp =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | octId =>
          rw [hj] at hstep; rcases hstep with ⟨_, heq⟩
          injection heq with hf
          exact hno ⟨octOne, hf.trans (funext fun x => (octMul_one_left x).symm)⟩
      | octUnitGen =>
          rw [hj] at hstep; rcases hstep with ⟨_, u, _, heq⟩
          injection heq with hf
          exact hno ⟨u, hf⟩
      | octChainComp =>
          exact j.property hj

theorem actionRuleSystem_qGen_independent :
    Kernel.Axioms.Independent actionRuleSystem .qGen := by
  refine ⟨.qClosed (qLeftAct qI), actionRuleSystem_qLeft_derives qI, ?_⟩
  intro hd
  have honly : ∀ j, Kernel.Axioms.Derives (actionRuleSystem.without .qGen) j →
      ∀ f, j = .qClosed f → f = actId := by
    intro j hder
    induction hder with
    | step r hstep _ ih =>
        intro f hf
        simp only [Kernel.Axioms.RuleSystem.without] at hstep
        cases hr : r.val with
        | qId =>
            rw [hr] at hstep; rcases hstep with ⟨_, heq⟩
            rw [hf] at heq; cases heq; rfl
        | qGen =>
            exact False.elim (r.property hr)
        | qComp =>
            rw [hr] at hstep; rcases hstep with ⟨f₁, f₂, rfl, heq⟩
            rw [hf] at heq; cases heq
            have h1 := ih (.qClosed f₁) (Or.inl rfl) f₁ rfl
            have h2 := ih (.qClosed f₂) (Or.inr rfl) f₂ rfl
            rw [h1, h2]; rfl
        | octId =>
            rw [hr] at hstep; rcases hstep with ⟨_, heq⟩; rw [hf] at heq; cases heq
        | octUnitGen =>
            rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; rw [hf] at heq; cases heq
        | octChainComp =>
            rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; rw [hf] at heq; cases heq
  have h1 := congrFun (honly _ hd _ rfl) qOne
  simp only [qLeftAct, actId, qMul_one_right] at h1
  have hx := congrArg QuatQ.x h1
  simp only [qI, qOne] at hx
  grind

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms actComp_assoc
#print axioms iterAction_add
#print axioms iterAction_mul
#print axioms leftAct_injective
#print axioms cayley_leftAct_hom_iff_assoc
#print axioms no_faithful_action_embedding_of_not_assoc
#print axioms qLeftAct_comp
#print axioms qLeftAct_injective
#print axioms qFlowSnap_zero
#print axioms qFlowSnap_time_comp
#print axioms qFlowSnap_real_one_eq_e
#print axioms qFlowSnap_pureIm_unit_norm
#print axioms qCenter_iff
#print axioms qCenter_iff_scalar
#print axioms qCentralizer_iff
#print axioms qCentralizer_complex_mul
#print axioms no_3d_subalgebra_in_H
#print axioms frobenius_two_axes_force_third
#print axioms frobenius_no_fourth_im_axis
#print axioms unit_mul_preserves_norm
#print axioms polar_scale_turn_decouple
#print axioms superposition_creates_zero
#print axioms superposition_creates_nat
#print axioms no_rat_sq_eq_two
#print axioms superposition_creates_irrational_scale
#print axioms quat_universal_quadratic
#print axioms quat_sq_add_one_sphere
#print axioms octNorm2_mul
#print axioms oct_not_assoc
#print axioms oct_no_faithful_action_embedding
#print axioms oct_left_alt
#print axioms oct_right_alt
#print axioms octLeft_chain_assoc
#print axioms octLeft_unit_preserves_norm
#print axioms octLeft_chain_no_single_collapse
#print axioms octLeft_polarized_alt
#print axioms octLeft_clifford_general
#print axioms octLeft_clifford_sq
#print axioms octLeft_clifford_anticomm
#print axioms octLeft_volume_seven_eq_neg
#print axioms octLeft_e7_eq_six_chain
#print axioms sed_zero_divisor
#print axioms sed_norm_not_mul
#print axioms sed_not_left_alt
#print axioms sed_not_right_alt
#print axioms actionRuleSystem_sound
#print axioms actionRuleSystem_qComp_redundant
#print axioms actionRuleSystem_octChainComp_independent
#print axioms actionRuleSystem_qGen_independent

end Kernel.Numbers
