/-
  kernel/Halting.lean — Step 2 of the Foundation:
                          Why Discreteness Forces Diagonal Paradoxes,
                          and How Continuous Relational Truth Resolves Them

  Builds directly on Step 1 (`Kernel.Axioms`).
  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Intent & Scope (honest accounting):
    This module formalizes the exact mathematical mechanism connecting
    discreteness, self-reference, angles/orthogonality, and continuity:

    1. Lawvere's Universal Fixed-Point Theorem (`lawvere_fixed_point`):
       In ANY system with self-representation (`PointSurjective eval : A → A → B`),
       every endomorphism `f : B → B` MUST have a fixed point (`∃ b, f b = b`).

    2. Discrete Binary Paradoxes Are All One Theorem:
       Because `Bool.not` is fixed-point-free (`!b ≠ b`):
       - Cantor's theorem (`cantor_no_surjection`)
       - Abstract Halting Problem (`no_total_halting_decider`)
       - Abstract Tarski / Liar impossibility (`no_binary_truth_with_liar`)

    3. The Discrete-Lens Wall (`snappedNeg_fixedPointFree`, `no_self_eval_with_discrete_lens`):
       Even inside a continuous truth space `T`, composing with ANY discrete
       binary lens `lens : T → Bool` (`0 ↦ false`, `1 ↦ true`) creates a
       fixed-point-free discontinuous map — immediately restoring Lawvere's wall.
       Therefore, internal operations themselves must stay continuous.

    4. The Sphere vs. Interval Discovery (Crucial Geometric Edge Case for N!):
       - On the hollow unit quaternion sphere `S³` (`‖q‖² = 1`), the antipodal
         map `q ↦ -q` has NO fixed point (`unit_sphere_antipodal_fixedPointFree`).
         So a bare unit spin in isolation is NOT a paradox-free truth value!
       - Truth in N is RELATIONAL — the inner-product alignment `⟨a, b⟩ ∈ [-1, 1]`
         (geometrically `cos θ` for angle `θ ∈ [0, π]`, or agreement
         `P = (1 + ⟨a, b⟩) / 2 ∈ [0, 1]`).
       - Flipping `b ↦ -b` negates alignment (`⟨a, -b⟩ = -⟨a, b⟩`), whose UNIQUE
         fixed point is `⟨a, b⟩ = 0` (`P = 1/2`, `θ = π/2 = 90°`) — exact
         geometric ORTHOGONALITY / complete independence (`relational_dot_fixedPoint_iff_orthogonal`),
         explicitly realized on `S³` (`exists_orthogonal_unitSpins`).

    5. Continuous Truth `[0, 1]` & Constructive 1D Brouwer Fixed-Point Theorem:
       - Continuous negation `t ↦ 1 - t` has `1/2` as its unique fixed point.
       - Via exact dyadic bisection (`bisect`), EVERY uniformly continuous
         `f : [0, 1]_ℚ → [0, 1]_ℚ` admits a Cauchy sequence `xₙ` whose
         fixed-point residual `|f(xₙ) - xₙ|` converges to `0`
         (`brouwer_1d_approx_fixed_point`, `brouwer_1d_cauchy_residual_vanishes`).
       - By contrast, the sharp threshold lens at `1/2` is PROVABLY discontinuous
         (`threshold_not_uniformlyContinuous`).

    6. Concrete Self-Referential Model & Step 1 Compatibility (`Kernel.Axioms`):
       - Constructs an explicit self-referential language `LiarLang` containing a
         Liar sentence `liar` (`L ↔ ¬L`), proves `evalC liar = evalC (neg liar)`
         with ZERO contradiction, and proves `1/2` is the UNIQUE admissible value
         (`evalC_liar_unique`) while classical non-paradoxical formulas stay at `0`/`1`.
       - Embeds continuous graded truth `(φ, t)` directly into Step 1's
         `Kernel.Axioms.RuleSystem` (including `Kernel.Axioms.archimedeanRule`) and proves
         Soundness (`gradedSystem_sound`) — confirming Step 1 needs ZERO redo!

    7. Dissolving the Halting Paradox in Continuous Truth (`StepMachine`):
       - Defines step-indexed execution (`StepMachine`), the 100%-computable
         anytime evaluator `evalAt` (`running ↦ 1/2`, `halted true ↦ 1`,
         `halted false ↦ 0`), and the total limit evaluator `evalLimit`.
       - Proves universal convergence (`evalAt_converges_to_evalLimit`),
         uniqueness of `1/2` (`90°`) for any self-negating diagonal program
         (`continuous_diagonal_forced_orthogonal`), and concrete non-vacuity via
         an executable machine `miniMachine` (`miniMachine_diag_universal`).
       - Proves HONEST EDGE CASE #1 (`evil_diagonal_impossible`): a discontinuous
         "evil" diagonal peeking at `evalLimit = 1/2` and halting is impossible.

    8. Information Intervals (`[lo, hi] ⊆ [0, 1]`) & Scott Monotonicity:
       - Explains the exact root cause of Edge Case #1: `iNeg` is information-monotone
         (`iNeg_monotone`) and fixes both `iBot = [0, 1]` and `exact (1/2)`,
         and any monotone operator yields a narrowing Kleene chain (`kleeneIter_monotone`),
         whereas the evil halting oracle is PROVABLY NOT information-monotone
         (`evil_oracle_not_infoMonotone`).

    9. Unified Step 1 + Step 2 Framework (`continuousHaltingSystem`):
       - Expresses the entire continuous Halting semantics as ONE `Kernel.Axioms.RuleSystem`
         combining 3 finitary 0-premise observation rules + Step 1's infinitary ω-rule.
       - Proves Soundness & Consistency (`continuousHalting_sound`),
         Exact Completeness & Uniqueness (`continuousHalting_iff_evalLimit`,
         `continuousHalting_exists_unique`), and consistent self-referential
         diagonalization inside Step 1's rule system (`continuousHalting_miniMachine_diag`).
       - Proves HONEST EDGE CASE #2 (`continuousHalting_omega_independent`):
         deriving `truthIs .diag .diag (1/2)` inside the system strictly requires
         Step 1's infinitary ω-rule — showing Steps 1 & 2 are two interlocking
         halves of ONE unified foundation!

  What this module does NOT claim (honest guardrails):
    - Continuous truth does NOT give a finite-time computable binary `0`/`1` Halting
      oracle for Turing machines (Theorems 3, 5e, 7d, 8c, and 9d pin down the exact
      discontinuity, non-monotonicity, and infinitary-limit boundaries). What it
      proves is that inside one unified `Kernel.Axioms` + continuous-truth foundation,
      every computation has a unique derivable continuous truth value in `[0, 1]`
      and diagonal self-reference resolves cleanly at `1/2` (`90°` orthogonality).
-/

import Kernel.Axioms

set_option autoImplicit false

namespace Kernel.Halting

universe u v

-- =====================================================================
-- 1. LAWVERE'S UNIVERSAL FIXED-POINT THEOREM
-- =====================================================================

/-- `eval : A → A → B` is point-surjective if every function `g : A → B`
    is realized by some code `a : A` (programs-as-data / self-representation). -/
def PointSurjective {A : Type u} {B : Type v} (eval : A → A → B) : Prop :=
  ∀ g : A → B, ∃ a : A, ∀ x : A, eval a x = g x

/-- `f : B → B` has a fixed point `b`. -/
def HasFixedPoint {B : Type v} (f : B → B) : Prop :=
  ∃ b : B, f b = b

/-- `f : B → B` has no fixed points. -/
def FixedPointFree {B : Type v} (f : B → B) : Prop :=
  ∀ b : B, f b ≠ b

/-- **Theorem 1a (Lawvere's Fixed-Point Theorem, 1969):**
    If `eval : A → A → B` is point-surjective, then EVERY endomorphism `f : B → B`
    has a fixed point. -/
theorem lawvere_fixed_point {A : Type u} {B : Type v}
    (eval : A → A → B) (hsurj : PointSurjective eval) (f : B → B) :
    HasFixedPoint f := by
  rcases hsurj (fun a => f (eval a a)) with ⟨a₀, ha₀⟩
  exact ⟨eval a₀ a₀, (ha₀ a₀).symm⟩

/-- **Theorem 1b (Contrapositive — Diagonal Obstruction):**
    If `B` admits ANY fixed-point-free endomorphism `f`, no `eval : A → A → B`
    can be point-surjective. -/
theorem no_pointSurjective_of_fixedPointFree {A : Type u} {B : Type v}
    (f : B → B) (hfree : FixedPointFree f) :
    ¬ ∃ eval : A → A → B, PointSurjective eval := by
  rintro ⟨eval, hsurj⟩
  rcases lawvere_fixed_point eval hsurj f with ⟨b, hb⟩
  exact hfree b hb

-- =====================================================================
-- 2. WHY DISCRETE `Bool` FORCES CANTOR, HALTING, AND TARSKI
-- =====================================================================

/-- Boolean negation has no fixed point. -/
theorem bool_not_fixedPointFree : FixedPointFree Bool.not := by
  intro b
  cases b <;> decide

/-- **Theorem 2a (Cantor's Theorem):**
    No type `A` surjects onto its Boolean predicates `A → Bool`. -/
theorem cantor_no_surjection (A : Type u) :
    ¬ ∃ eval : A → A → Bool, PointSurjective eval :=
  no_pointSurjective_of_fixedPointFree Bool.not bool_not_fixedPointFree

/-- Minimal abstract model of self-referential computation:
    a type `Prog`, a halting predicate `Halts p x`, and diagonal closure
    (for any candidate binary decider `H`, a program `diag H` that halts on `p`
    iff `H p p = false`). -/
structure ProgramModel where
  Prog : Type u
  Halts : Prog → Prog → Prop
  diag : (Prog → Prog → Bool) → Prog
  diag_spec : ∀ (H : Prog → Prog → Bool) (p : Prog),
    Halts (diag H) p ↔ H p p = false

/-- **Theorem 2b (Abstract Halting Problem):**
    No total binary decider `H : Prog → Prog → Bool` can decide `M.Halts`
    for all programs and inputs. -/
theorem no_total_halting_decider (M : ProgramModel.{u}) :
    ¬ ∃ H : M.Prog → M.Prog → Bool, ∀ p x, H p x = true ↔ M.Halts p x := by
  rintro ⟨H, hH⟩
  let d := M.diag H
  cases hd : H d d with
  | true =>
      have hhalt : M.Halts d d := (hH d d).mp hd
      have hfalse : H d d = false := (M.diag_spec H d).mp hhalt
      rw [hd] at hfalse
      exact Bool.noConfusion hfalse
  | false =>
      have hhalt : M.Halts d d := (M.diag_spec H d).mpr hd
      have htrue : H d d = true := (hH d d).mpr hhalt
      rw [hd] at htrue
      exact Bool.noConfusion htrue

/-- **Theorem 2c (Abstract Tarski / Liar Impossibility on `Bool`):**
    No binary truth valuation `T : Φ → Bool` respecting negation (`T (neg φ) = !T φ`)
    can consistently evaluate a Liar sentence `L` (`T L = T (neg L)`). -/
theorem no_binary_truth_with_liar {Φ : Type u} (neg : Φ → Φ)
    (T : Φ → Bool) (hneg : ∀ φ, T (neg φ) = !T φ)
    (L : Φ) (hliar : T L = T (neg L)) : False := by
  have hfix : (!T L) = T L := by
    rw [← hneg L]
    exact hliar.symm
  exact bool_not_fixedPointFree (T L) hfix

-- =====================================================================
-- 3. THE DISCRETE-LENS WALL (DISCONTINUOUS THRESHOLDS BREAK EVERYTHING)
-- =====================================================================

/-- A discrete binary lens collapses a truth space `T` (with poles `zero`, `one`)
    into `Bool`, sending `zero ↦ false` and `one ↦ true`. -/
structure DiscreteLens {T : Type u} (zero one : T) where
  lens : T → Bool
  lens_zero : lens zero = false
  lens_one : lens one = true

/-- Snapped negation induced by a discrete lens: classify into `Bool`, flip, and
    map back to `{zero, one}`. -/
def snappedNeg {T : Type u} (zero one : T) (L : DiscreteLens zero one) (t : T) : T :=
  if L.lens t then zero else one

/-- **Theorem 3a (Any Discrete Lens Destroys Fixed Points):**
    Regardless of whether `T` is continuous, the snapped negation induced by
    ANY discrete binary lens is fixed-point-free! -/
theorem snappedNeg_fixedPointFree {T : Type u} {zero one : T}
    (L : DiscreteLens zero one) :
    FixedPointFree (snappedNeg zero one L) := by
  intro t hfix
  unfold snappedNeg at hfix
  cases hlt : L.lens t with
  | true =>
      simp only [hlt, ite_true] at hfix
      rw [← hfix, L.lens_zero] at hlt
      exact Bool.noConfusion hlt
  | false =>
      simp only [hlt, Bool.false_eq_true, ite_false] at hfix
      rw [← hfix, L.lens_one] at hlt
      exact Bool.noConfusion hlt

/-- **Theorem 3b (Discrete-Lens Wall):**
    Even in a continuous truth space `T`, if a system permits ANY discrete binary
    lens as an internal operation, it still cannot be `PointSurjective`. -/
theorem no_self_eval_with_discrete_lens {A : Type u} {T : Type v}
    {zero one : T} (L : DiscreteLens zero one) :
    ¬ ∃ eval : A → A → T, PointSurjective eval :=
  no_pointSurjective_of_fixedPointFree (snappedNeg zero one L) (snappedNeg_fixedPointFree L)

-- =====================================================================
-- 4. GEOMETRY OF ANGLES & QUATERNIONS: QUATERNION PRODUCT PROJECTION
-- =====================================================================

/-- A quaternion over `Rat` (exact rational coordinates). -/
@[ext]
structure QuatQ where
  w : Rat
  x : Rat
  y : Rat
  z : Rat

def qZero : QuatQ := ⟨0, 0, 0, 0⟩
def qOne  : QuatQ := ⟨1, 0, 0, 0⟩
def qNegOne : QuatQ := ⟨-1, 0, 0, 0⟩
def qI    : QuatQ := ⟨0, 1, 0, 0⟩

def qAdd (a b : QuatQ) : QuatQ :=
  ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩

def qNeg (a : QuatQ) : QuatQ :=
  ⟨-a.w, -a.x, -a.y, -a.z⟩

def qConj (a : QuatQ) : QuatQ :=
  ⟨a.w, -a.x, -a.y, -a.z⟩

/-- Pure imaginary (3D turning / torque / cross) part of a quaternion. -/
def qIm (a : QuatQ) : QuatQ :=
  ⟨0, a.x, a.y, a.z⟩

/-- Full Hamilton quaternion product: carries BOTH projection (real part)
    and turning/cross torque (imaginary part) in a single operation. -/
def qMul (a b : QuatQ) : QuatQ :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

/-- Relational quaternion product `a · b̄`:
    its real part `(qRel a b).w` is the projection `⟨a, b⟩ = cos θ`,
    and its imaginary part `qIm (qRel a b)` is the 3D rotation/torque axis (`sin θ`). -/
def qRel (a b : QuatQ) : QuatQ := qMul a (qConj b)

def qDot (a b : QuatQ) : Rat :=
  a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z

def qNorm2 (a : QuatQ) : Rat := qDot a a

/-- Unit spin on the 3-sphere `S³` (`‖q‖² = 1`). -/
abbrev UnitSpinQ := { q : QuatQ // qNorm2 q = 1 }

/-- Antipodal negation `q ↦ -q` on the unit 3-sphere `S³`. -/
def unitSpinNeg (u : UnitSpinQ) : UnitSpinQ :=
  ⟨qNeg u.val, by
    have hu := u.property
    simp only [qNorm2, qDot, qNeg] at hu ⊢
    grind⟩

/-- Unit quaternion multiplication preserves the unit 3-sphere `S³`. -/
theorem qNorm2_mul (a b : QuatQ) : qNorm2 (qMul a b) = qNorm2 a * qNorm2 b := by
  simp only [qNorm2, qDot, qMul]
  grind

/-- The real part of the relational quaternion product `a · b̄` IS the dot projection `⟨a, b⟩`. -/
theorem qRel_w_eq_dot (a b : QuatQ) : (qRel a b).w = qDot a b := by
  simp only [qRel, qMul, qConj, qDot]
  grind

/-- **Pythagorean Projection-Torque Split (`cos²θ + sin²θ = 1`):**
    For any two unit spins `a, b ∈ S³`, `(projection)² + ‖torque‖² = 1`. -/
theorem qRel_unit_pythagoras (a b : UnitSpinQ) :
    (qRel a.val b.val).w * (qRel a.val b.val).w + qNorm2 (qIm (qRel a.val b.val)) = 1 := by
  have ha := a.property
  have hb := b.property
  have hnorm : qNorm2 (qRel a.val b.val) = 1 := by
    simp only [qRel, qNorm2_mul]
    have hcb : qNorm2 (qConj b.val) = 1 := by
      simp only [qNorm2, qDot, qConj] at hb ⊢
      grind
    rw [ha, hcb]
    grind
  simp only [qNorm2, qDot, qIm] at hnorm ⊢
  grind

/-- **Exact 4D Right-Relativity of the Full Relational Quaternion Product:**
    Rotating both spins by any unit `u ∈ S³` (`a ↦ a·u`, `b ↦ b·u`) leaves
    `qRel a b = a · b̄` (BOTH real projection AND imaginary torque) 100% invariant! -/
theorem qRel_right_relativity (a b : QuatQ) (u : UnitSpinQ) :
    qRel (qMul a u.val) (qMul b u.val) = qRel a b := by
  have hu := u.property
  simp only [qNorm2, qDot] at hu
  ext <;> simp only [qRel, qMul, qConj] <;> grind

/-- Poles of the quaternion product:
    `a = b` gives pure real `+1` (`0°`), `a = -b` gives pure real `-1` (`180°`). -/
theorem qRel_self (u : UnitSpinQ) : qRel u.val u.val = qOne := by
  have hu := u.property
  simp only [qNorm2, qDot] at hu
  ext <;> simp only [qRel, qMul, qConj, qOne] <;> grind

theorem qRel_neg_self (u : UnitSpinQ) : qRel u.val (qNeg u.val) = qNegOne := by
  have hu := u.property
  simp only [qNorm2, qDot] at hu
  ext <;> simp only [qRel, qMul, qConj, qNeg, qNegOne] <;> grind

/-- **Theorem 4a (Geometric Edge Case — The Hollow Sphere Trap):**
    On the hollow unit 3-sphere `S³` (`‖q‖² = 1`), the antipodal map `q ↦ -q`
    has NO fixed point! A lone spin state in isolation cannot escape Lawvere's wall. -/
theorem unit_sphere_antipodal_fixedPointFree :
    FixedPointFree unitSpinNeg := by
  intro u hfix
  have hval : qNeg u.val = u.val := congrArg Subtype.val hfix
  have hw : -u.val.w = u.val.w := congrArg QuatQ.w hval
  have hx : -u.val.x = u.val.x := congrArg QuatQ.x hval
  have hy : -u.val.y = u.val.y := congrArg QuatQ.y hval
  have hz : -u.val.z = u.val.z := congrArg QuatQ.z hval
  have hu := u.property
  simp only [qNorm2, qDot] at hu
  grind

/-- Continuous agreement derived from the quaternion product `a · b̄`:
    `P(a ≅ b) = (1 + (a · b̄).w) / 2` (geometrically `cos²(θ/2)`). -/
def qAgree (a b : QuatQ) : Rat := (1 + (qRel a b).w) / 2

theorem qRel_neg_right (a b : QuatQ) : qRel a (qNeg b) = qNeg (qRel a b) := by
  ext <;> simp only [qRel, qMul, qConj, qNeg] <;> grind

theorem qDot_neg_right (a b : QuatQ) : qDot a (qNeg b) = -qDot a b := by
  simp only [qDot, qNeg]
  grind

theorem qAgree_neg_right (a b : QuatQ) : qAgree a (qNeg b) = 1 - qAgree a b := by
  simp only [qAgree]
  rw [qRel_neg_right]
  simp only [qNeg]
  grind

/-- **Theorem 4b (Relational Quaternion-Product Fixed Point = Exact 90° Orthogonality):**
    Negating `b ↦ -b` fixes the quaternion projection `(a · b̄).w` IF AND ONLY IF
    `(a · b̄).w = 0` (`θ = π/2 = 90°`), which for unit spins is equivalent to
    100% pure imaginary torque (`‖Im(a · b̄)‖² = 1`)! -/
theorem relational_dot_fixedPoint_iff_orthogonal (a b : QuatQ) :
    qDot a (qNeg b) = qDot a b ↔ qDot a b = 0 := by
  rw [qDot_neg_right]
  grind

theorem relational_quat_fixedPoint_iff_pure_im (a b : UnitSpinQ) :
    (qRel a.val (qNeg b.val)).w = (qRel a.val b.val).w ↔
      (qRel a.val b.val).w = 0 ∧ qNorm2 (qIm (qRel a.val b.val)) = 1 := by
  have hpy := qRel_unit_pythagoras a b
  rw [qRel_neg_right]
  simp only [qNeg]
  constructor
  · intro h
    have hw0 : (qRel a.val b.val).w = 0 := by grind
    exact ⟨hw0, by rw [hw0] at hpy; grind⟩
  · intro ⟨hw0, _⟩
    grind

/-- **Theorem 4c (Agreement Fixed Point = `1/2` = Orthogonality):**
    `P(a ≅ -b) = P(a ≅ b) ↔ P(a ≅ b) = 1/2 ↔ ⟨a, b⟩ = 0`. -/
theorem relational_agree_fixedPoint_iff_orthogonal (a b : QuatQ) :
    qAgree a (qNeg b) = qAgree a b ↔ qDot a b = 0 := by
  rw [qAgree_neg_right]
  simp only [qAgree, qRel_w_eq_dot]
  grind

theorem relational_agree_half_iff_orthogonal (a b : QuatQ) :
    qAgree a b = 1 / 2 ↔ qDot a b = 0 := by
  simp only [qAgree, qRel_w_eq_dot]
  grind

/-- **Theorem 4d (Orthogonality Is Realized on `S³` as Pure Imaginary Unit Quaternion):**
    `qOne` and `qI` are unit spins (`‖q‖² = 1`) whose quaternion product `qOne · conj(qI)`
    has zero real projection, unit imaginary torque (`‖Im‖² = 1`), and `P = 1/2`. -/
theorem exists_orthogonal_unitSpins :
    ∃ u v : UnitSpinQ, qDot u.val v.val = 0 ∧ qAgree u.val v.val = 1 / 2 := by
  refine ⟨⟨qOne, ?_⟩, ⟨qI, ?_⟩, ?_, ?_⟩
  · simp only [qNorm2, qDot, qOne]; grind
  · simp only [qNorm2, qDot, qI]; grind
  · simp only [qDot, qOne, qI]; grind
  · simp only [qAgree, qRel_w_eq_dot, qDot, qOne, qI]; grind

-- =====================================================================
-- 5. CONTINUOUS TRUTH `[0, 1]` & CONSTRUCTIVE 1D BROUWER BISECTION
-- =====================================================================

/-- Exact rational continuous truth values in `[0, 1]` (representing `cos²(θ/2)`). -/
abbrev Truth01 := { x : Rat // 0 ≤ x ∧ x ≤ 1 }

def tZero : Truth01 := ⟨0, by grind, by grind⟩
def tOne  : Truth01 := ⟨1, by grind, by grind⟩
def tHalf : Truth01 := ⟨1 / 2, by grind, by grind⟩

/-- Continuous negation `x ↦ 1 - x` on `[0, 1]` (corresponding to `θ ↦ π - θ`). -/
def tNeg (x : Truth01) : Truth01 :=
  ⟨1 - x.val, by have := x.property; grind, by have := x.property; grind⟩

/-- Continuous conjunction `min x y` (Gödel / Kleene / Zadeh `∧`). -/
def tMin (x y : Truth01) : Truth01 :=
  if x.val ≤ y.val then x else y

/-- Continuous disjunction `max x y` (Gödel / Kleene / Zadeh `∨`). -/
def tMax (x y : Truth01) : Truth01 :=
  if x.val ≤ y.val then y else x

/-- **Theorem 5a (Unique Fixed Point of Continuous Negation):**
    On `[0, 1]`, `tNeg x = x ↔ x = 1/2`. -/
theorem tNeg_fixedPoint_iff_half (x : Truth01) :
    tNeg x = x ↔ x = tHalf := by
  constructor
  · intro h
    have hv : 1 - x.val = x.val := congrArg Subtype.val h
    apply Subtype.ext
    show x.val = 1 / 2
    grind
  · intro h
    subst h
    apply Subtype.ext
    show (1 : Rat) - 1 / 2 = 1 / 2
    grind

/-- Rational absolute value. -/
def ratAbs (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

theorem ratAbs_le_iff (x r : Rat) :
    ratAbs x ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold ratAbs
  split <;> grind

theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs
  split <;> grind

/-- Exact powers `1 / 2^n` over `Rat`. -/
def pow2Inv (n : Nat) : Rat :=
  Rat.mk' 1 (2 ^ n) (Nat.ne_of_gt Nat.one_le_two_pow) (Nat.coprime_one_left _)

theorem pow2Inv_zero : pow2Inv 0 = 1 := rfl

theorem pow2Inv_succ (n : Nat) : pow2Inv (n + 1) = pow2Inv n / 2 := by
  have h2mul : (2 : Rat) * Rat.mk' 1 2 (by decide) (by decide) = 1 := by
    apply Rat.ext <;> simp [Rat.mul_def, Rat.normalize]
  have hhalf : (2 : Rat)⁻¹ = Rat.mk' 1 2 (by decide) (by decide) := by
    grind
  rw [Rat.div_def, hhalf]
  apply Rat.ext
  · simp [pow2Inv, Rat.mul_def, Rat.normalize]
  · simp [pow2Inv, Rat.mul_def, Rat.normalize, Nat.pow_succ]

theorem pow2Inv_pos (n : Nat) : (0 : Rat) < pow2Inv n := by
  induction n with
  | zero => rw [pow2Inv_zero]; grind
  | succ n ih => rw [pow2Inv_succ]; grind

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      omega

/-- Archimedean shrinking of dyadic intervals: for every `ε > 0`, `1 / 2^n ≤ ε`
    for some `n` (specifically `n = ε.den`). -/
theorem exists_pow2Inv_le (ε : Rat) (hε : 0 < ε) :
    ∃ n : Nat, pow2Inv n ≤ ε := by
  refine ⟨ε.den, ?_⟩
  have h0 := (Rat.lt_iff 0 ε).mp hε
  change (0 : Int) * (ε.den : Int) < ε.num * (1 : Int) at h0
  have hden_lt : ε.den < 2 ^ ε.den := nat_lt_two_pow ε.den
  rw [Rat.le_iff]
  change (1 : Int) * (ε.den : Int) ≤ ε.num * ((2 ^ ε.den : Nat) : Int)
  have hnum1 : (1 : Int) ≤ ε.num := by omega
  have hpow_nonneg : (0 : Int) ≤ ((2 ^ ε.den : Nat) : Int) := by omega
  have hmul : (1 : Int) * ((2 ^ ε.den : Nat) : Int) ≤ ε.num * ((2 ^ ε.den : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right hnum1 hpow_nonneg
  omega

/-- Uniform continuity on `[0, 1]` via `∀ ε > 0, ∃ δ > 0` (no raw infinity!). -/
def UniformlyContinuous (f : Truth01 → Truth01) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      ∀ x y : Truth01, ratAbs (x.val - y.val) ≤ δ → ratAbs ((f x).val - (f y).val) ≤ ε

/-- A dyadic bracket `[lo, hi] ⊆ [0, 1]` trapping a fixed point of `f`:
    `lo ≤ hi`, `f(lo) ≥ lo`, and `f(hi) ≤ hi`. -/
structure Bracket (f : Truth01 → Truth01) where
  lo : Truth01
  hi : Truth01
  le : lo.val ≤ hi.val
  lo_below : lo.val ≤ (f lo).val
  hi_above : (f hi).val ≤ hi.val

/-- Exact midpoint `(lo + hi) / 2` in `[0, 1]`. -/
def midpoint (a b : Truth01) : Truth01 :=
  ⟨(a.val + b.val) / 2,
    by have := a.property; have := b.property; grind,
    by have := a.property; have := b.property; grind⟩

/-- One step of exact bisection: cut the bracket in half while preserving
    `f(lo) ≥ lo` and `f(hi) ≤ hi`. -/
def bisectStep (f : Truth01 → Truth01) (B : Bracket f) : Bracket f :=
  let m := midpoint B.lo B.hi
  if hm : m.val ≤ (f m).val then
    { lo := m
      hi := B.hi
      le := by simp only [m, midpoint]; have := B.le; grind
      lo_below := hm
      hi_above := B.hi_above }
  else
    { lo := B.lo
      hi := m
      le := by simp only [m, midpoint]; have := B.le; grind
      lo_below := B.lo_below
      hi_above := by grind }

/-- Canonical bisection sequence starting from `[0, 1]`. -/
def bisect (f : Truth01 → Truth01) : Nat → Bracket f
  | 0 =>
      { lo := tZero
        hi := tOne
        le := by simp only [tZero, tOne]; grind
        lo_below := by have := (f tZero).property; simp only [tZero]; grind
        hi_above := by have := (f tOne).property; simp only [tOne]; grind }
  | n + 1 => bisectStep f (bisect f n)

theorem bisect_width (f : Truth01 → Truth01) (n : Nat) :
    (bisect f n).hi.val - (bisect f n).lo.val = pow2Inv n := by
  induction n with
  | zero => rw [pow2Inv_zero]; simp only [bisect, tZero, tOne]; grind
  | succ n ih =>
      rw [pow2Inv_succ]
      simp only [bisect, bisectStep]
      split <;> simp only [midpoint] <;> grind

theorem bisect_step_nested (f : Truth01 → Truth01) (B : Bracket f) :
    B.lo.val ≤ (bisectStep f B).lo.val ∧ (bisectStep f B).hi.val ≤ B.hi.val := by
  simp only [bisectStep]
  split <;> simp only [midpoint] <;> have := B.le <;> grind

theorem bisect_nested (f : Truth01 → Truth01) {m n : Nat} (hmn : m ≤ n) :
    (bisect f m).lo.val ≤ (bisect f n).lo.val ∧
    (bisect f n).hi.val ≤ (bisect f m).hi.val := by
  induction hmn with
  | refl => exact ⟨by grind, by grind⟩
  | @step k _ ih =>
      have hs := bisect_step_nested f (bisect f k)
      simp only [bisect]
      exact ⟨by grind, by grind⟩

/-- **Theorem 5b (Bisection Sequence Is Cauchy):**
    For all `m ≤ n`, `|(bisect f n).lo - (bisect f m).lo| ≤ 1 / 2^m`. -/
theorem bisect_cauchy (f : Truth01 → Truth01) {m n : Nat} (hmn : m ≤ n) :
    ratAbs ((bisect f n).lo.val - (bisect f m).lo.val) ≤ pow2Inv m := by
  have hnest := bisect_nested f hmn
  have hle := (bisect f n).le
  have hw := bisect_width f m
  rw [ratAbs_le_iff]
  grind

/-- **Theorem 5c (Constructive 1D Brouwer Fixed-Point Theorem — Convergence to 0 Residual):**
    For EVERY uniformly continuous `f : [0, 1] → [0, 1]` and EVERY precision `ε > 0`,
    from some `N` onward EVERY bisection point `xₙ = (bisect f n).lo` satisfies
    `|f(xₙ) - xₙ| ≤ ε`! -/
theorem brouwer_1d_cauchy_residual_vanishes (f : Truth01 → Truth01)
    (hcont : UniformlyContinuous f) :
    ∀ ε : Rat, 0 < ε →
      ∃ N : Nat, ∀ n : Nat, N ≤ n →
        ratAbs ((f (bisect f n).lo).val - (bisect f n).lo.val) ≤ ε := by
  intro ε hε
  have hε2 : (0 : Rat) < ε / 2 := by grind
  rcases hcont (ε / 2) hε2 with ⟨δ, hδ, hmod⟩
  let η : Rat := if δ ≤ ε / 2 then δ else ε / 2
  have hη_pos : (0 : Rat) < η := by simp only [η]; split <;> grind
  have hη_le_δ : η ≤ δ := by simp only [η]; split <;> grind
  have hη_le_ε2 : η ≤ ε / 2 := by simp only [η]; split <;> grind
  rcases exists_pow2Inv_le η hη_pos with ⟨N, hN⟩
  refine ⟨N, fun n hNn => ?_⟩
  have hnest := bisect_nested f hNn
  have hwn := bisect_width f n
  have hwN := bisect_width f N
  have hle_n := (bisect f n).le
  have hwidth_le : (bisect f n).hi.val - (bisect f n).lo.val ≤ η := by grind
  have hdist : ratAbs ((bisect f n).lo.val - (bisect f n).hi.val) ≤ δ := by
    rw [ratAbs_le_iff]
    grind
  have hfdiff : ratAbs ((f (bisect f n).lo).val - (f (bisect f n).hi).val) ≤ ε / 2 :=
    hmod (bisect f n).lo (bisect f n).hi hdist
  have hfdiff' := (ratAbs_le_iff _ _).mp hfdiff
  have hlo := (bisect f n).lo_below
  have hhi := (bisect f n).hi_above
  rw [ratAbs_le_iff]
  grind

/-- **Theorem 5d (Constructive 1D Brouwer Approximate Fixed-Point Theorem):**
    For EVERY uniformly continuous `f : [0, 1] → [0, 1]` and EVERY `ε > 0`,
    there exists `x ∈ [0, 1]` with `|f(x) - x| ≤ ε`. -/
theorem brouwer_1d_approx_fixed_point (f : Truth01 → Truth01)
    (hcont : UniformlyContinuous f) (ε : Rat) (hε : 0 < ε) :
    ∃ x : Truth01, ratAbs ((f x).val - x.val) ≤ ε := by
  rcases brouwer_1d_cauchy_residual_vanishes f hcont ε hε with ⟨N, hN⟩
  exact ⟨(bisect f N).lo, hN N (Nat.le_refl N)⟩

/-- Concrete discrete threshold lens on `[0, 1]`: `x ≥ 1/2 ↦ true`, `x < 1/2 ↦ false`. -/
def halfLens : DiscreteLens tZero tOne where
  lens x := decide (1 / 2 ≤ x.val)
  lens_zero := by
    show decide ((1 / 2 : Rat) ≤ 0) = false
    have h : ¬ ((1 / 2 : Rat) ≤ 0) := by grind
    simp [h]
  lens_one := by
    show decide ((1 / 2 : Rat) ≤ 1) = true
    have h : (1 / 2 : Rat) ≤ 1 := by grind
    simp [h]

/-- **Theorem 5e (Discontinuity of the Discrete Lens):**
    The snapped negation at `1/2` is PROVABLY NOT uniformly continuous —
    precisely why it escapes Brouwer's theorem and breaks self-reference! -/
theorem threshold_not_uniformlyContinuous :
    ¬ UniformlyContinuous (snappedNeg tZero tOne halfLens) := by
  intro hcont
  rcases hcont (1 / 4) (by grind) with ⟨δ, hδ, hmod⟩
  let step : Rat := if δ ≤ 1 / 4 then δ else 1 / 4
  have hstep_pos : (0 : Rat) < step := by simp only [step]; split <;> grind
  have hstep_le_δ : step ≤ δ := by simp only [step]; split <;> grind
  have hstep_le_q : step ≤ 1 / 4 := by simp only [step]; split <;> grind
  let x : Truth01 := ⟨1 / 2 - step, by grind, by grind⟩
  have hdist : ratAbs (x.val - tHalf.val) ≤ δ := by
    rw [ratAbs_le_iff]
    simp only [x, tHalf]
    grind
  have hjump := hmod x tHalf hdist
  have hfx : (snappedNeg tZero tOne halfLens x).val = 1 := by
    unfold snappedNeg halfLens
    have hlt : ¬ ((1 / 2 : Rat) ≤ x.val) := by simp only [x]; grind
    simp [hlt, tOne]
  have hfhalf : (snappedNeg tZero tOne halfLens tHalf).val = 0 := by
    unfold snappedNeg halfLens
    have hge : (1 / 2 : Rat) ≤ tHalf.val := by simp only [tHalf]; grind
    simp [hge, tZero]
  rw [hfx, hfhalf, ratAbs_le_iff] at hjump
  grind

/-- **Theorem 5f (Continuous Negation IS Uniformly Continuous):**
    Directly contrasting with the discontinuous threshold lens (`Theorem 5e`),
    continuous negation `x ↦ 1 - x` is 1-Lipschitz uniformly continuous (`δ = ε`). -/
theorem tNeg_uniformlyContinuous : UniformlyContinuous tNeg := by
  intro ε hε
  refine ⟨ε, hε, fun x y hxy => ?_⟩
  rw [ratAbs_le_iff] at hxy ⊢
  simp only [tNeg]
  grind

-- =====================================================================
-- 6. CONCRETE SELF-REFERENTIAL CONTINUOUS MODEL & STEP 1 COMPATIBILITY
-- =====================================================================

/-- A minimal self-referential language containing `true`, `false`, a Liar
    sentence `liar` (`L ↔ ¬L`), negation, conjunction, and disjunction. -/
inductive LiarLang where
  | tTrue : LiarLang
  | tFalse : LiarLang
  | liar : LiarLang
  | neg : LiarLang → LiarLang
  | and : LiarLang → LiarLang → LiarLang
  | or : LiarLang → LiarLang → LiarLang

/-- Continuous truth evaluation into `[0, 1]`, placing `liar` at `1/2` (`90°` independence). -/
def evalC : LiarLang → Truth01
  | .tTrue => tOne
  | .tFalse => tZero
  | .liar => tHalf
  | .neg φ => tNeg (evalC φ)
  | .and φ ψ => tMin (evalC φ) (evalC ψ)
  | .or φ ψ => tMax (evalC φ) (evalC ψ)

/-- **Theorem 6a (Consistent Self-Referential Evaluation):**
    `evalC` respects negation EVERYWHERE AND satisfies the Liar equation
    `evalC liar = evalC (neg liar)` with ZERO contradiction! -/
theorem evalC_neg (φ : LiarLang) : evalC (.neg φ) = tNeg (evalC φ) := rfl

theorem evalC_liar_consistent : evalC .liar = evalC (.neg .liar) := by
  exact ((tNeg_fixedPoint_iff_half tHalf).mpr rfl).symm

/-- **Theorem 6b (Uniqueness of the Independence Value `1/2`):**
    ANY continuous evaluation `v : LiarLang → Truth01` respecting `v (neg φ) = 1 - v φ`
    and satisfying the Liar equation `v liar = v (neg liar)` MUST assign `v liar = 1/2`. -/
theorem evalC_liar_unique (v : LiarLang → Truth01)
    (hneg : ∀ φ, v (.neg φ) = tNeg (v φ))
    (hliar : v .liar = v (.neg .liar)) :
    v .liar = tHalf := by
  have hfix : tNeg (v .liar) = v .liar := by
    rw [← hneg .liar]
    exact hliar.symm
  exact (tNeg_fixedPoint_iff_half (v .liar)).mp hfix

/-- Classical truth values agree identically on non-paradoxical Boolean formulas. -/
theorem evalC_classical_sanity :
    evalC (.neg .tTrue) = tZero ∧
    evalC (.neg .tFalse) = tOne ∧
    evalC (.and .tTrue .tFalse) = tZero ∧
    evalC (.or .tTrue .tFalse) = tOne := by
  have h10 : ¬ ((1 : Rat) ≤ 0) := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext; show (1 : Rat) - 1 = 0; grind
  · apply Subtype.ext; show (1 : Rat) - 0 = 1; grind
  · apply Subtype.ext; simp only [evalC, tMin, tOne, tZero, h10, ite_false]
  · apply Subtype.ext; simp only [evalC, tMax, tOne, tZero, h10, ite_false]

-- Compatibility with Step 1 (`Kernel.Axioms`):
-- Graded judgments `(φ, t)` mean "the continuous truth of `φ` is at least `t`."
-- Step 1's `RuleSystem` + `archimedeanRule` hosts this with ZERO changes to Step 1!

/-- Strict order on `Truth01`. -/
def truthLt (r t : Truth01) : Prop := r.val < t.val

/-- Graded continuous-truth inference rules as a Step 1 `Kernel.Axioms.RuleSystem`:
    0-premise base rules for `tTrue`, `tFalse`, `liar`, finitary `min`/`max` rules,
    and Step 1's `Kernel.Axioms.archimedeanRule` limit rule directly! -/
inductive GradedRuleId where
  | axTrue : GradedRuleId
  | axLiar : GradedRuleId
  | axBottom : GradedRuleId
  | andIntro : GradedRuleId
  | orIntroL : GradedRuleId
  | orIntroR : GradedRuleId
  | archimedean : GradedRuleId

def gradedSystem : Kernel.Axioms.RuleSystem.{0, 0} (LiarLang × Truth01) where
  Id := GradedRuleId
  step
    | .axTrue => Kernel.Axioms.axiomRule (.tTrue, tOne)
    | .axLiar => Kernel.Axioms.axiomRule (.liar, tHalf)
    | .axBottom => Kernel.Axioms.axiomSchemaRule (fun p => p.2 = tZero)
    | .andIntro => fun P c =>
        ∃ φ ψ t, P = (fun p => p = (φ, t) ∨ p = (ψ, t)) ∧ c = (.and φ ψ, t)
    | .orIntroL => fun P c =>
        ∃ φ ψ t, P = (fun p => p = (φ, t)) ∧ c = (.or φ ψ, t)
    | .orIntroR => fun P c =>
        ∃ φ ψ t, P = (fun p => p = (ψ, t)) ∧ c = (.or φ ψ, t)
    | .archimedean => Kernel.Axioms.archimedeanRule truthLt (fun p r => (p.1, r))

/-- **Theorem 6c (Soundness Inside Step 1's `RuleSystem` — Including `Kernel.Axioms.archimedeanRule`!):**
    Every graded judgment `(φ, t)` derivable in `gradedSystem` (even using infinitely
    many premises via Step 1's Archimedean limit rule!) satisfies `t ≤ evalC φ`.
    Step 1 (`Kernel.Axioms`) already supports continuous truth with ZERO redo. -/
theorem gradedSystem_sound (φ : LiarLang) (t : Truth01)
    (hd : Kernel.Axioms.Derives gradedSystem (φ, t)) :
    t.val ≤ (evalC φ).val := by
  generalize hc : (φ, t) = p at hd
  induction hd generalizing φ t with
  | step i h _ ih =>
      subst hc
      cases i with
      | axTrue =>
          rcases h with ⟨_, heq⟩
          cases heq
          simp only [evalC, tOne]
          grind
      | axLiar =>
          rcases h with ⟨_, heq⟩
          cases heq
          simp only [evalC, tHalf]
          grind
      | axBottom =>
          rcases h with ⟨_, ht0⟩
          subst ht0
          have := (evalC φ).property
          simp only [tZero]
          grind
      | andIntro =>
          rcases h with ⟨φ₁, ψ₁, t₁, rfl, heq⟩
          cases heq
          have h1 : t.val ≤ (evalC φ₁).val := ih (φ₁, t) (Or.inl rfl) φ₁ t rfl
          have h2 : t.val ≤ (evalC ψ₁).val := ih (ψ₁, t) (Or.inr rfl) ψ₁ t rfl
          simp only [evalC, tMin]
          split <;> grind
      | orIntroL =>
          rcases h with ⟨φ₁, ψ₁, t₁, rfl, heq⟩
          cases heq
          have h1 : t.val ≤ (evalC φ₁).val := ih (φ₁, t) rfl φ₁ t rfl
          simp only [evalC, tMax]
          split <;> grind
      | orIntroR =>
          rcases h with ⟨φ₁, ψ₁, t₁, rfl, heq⟩
          cases heq
          have h2 : t.val ≤ (evalC ψ₁).val := ih (ψ₁, t) rfl ψ₁ t rfl
          simp only [evalC, tMax]
          split <;> grind
      | archimedean =>
          rcases h with ⟨p₁, t₁, rfl, heq⟩
          cases heq
          -- If `(evalC p₁.1).val < t.val`, pick midpoint `r = (evalC p₁.1 + t) / 2 < t`
          -- and contradict `r ≤ evalC p₁.1`!
          refine Decidable.byContradiction fun hnot => ?_
          let r : Truth01 := midpoint (evalC p₁.1) t
          have hrt : truthLt r t := by
            simp only [truthLt, r, midpoint]
            grind
          have hrle : r.val ≤ (evalC p₁.1).val := ih (p₁.1, r) ⟨r, hrt, rfl⟩ p₁.1 r rfl
          simp only [r, midpoint] at hrle
          grind

-- =====================================================================
-- 7. DISSOLVING THE HALTING PARADOX IN CONTINUOUS TRUTH (STEP MACHINES)
-- =====================================================================

/-- Finite-time observation of a running computation at step `t`. -/
inductive StepOutcome where
  | running : StepOutcome
  | halted  : Bool → StepOutcome
  deriving DecidableEq, Repr

/-- Flip a halted Boolean output while leaving an unresolved run unresolved. -/
def flipOutcome : StepOutcome → StepOutcome
  | .running  => .running
  | .halted b => .halted (!b)

/-- A step-indexed computational model (captures Turing machines, lambda calculus,
    or any deterministic finite-step execution whose halted answers persist). -/
structure StepMachine where
  Prog : Type u
  run : Prog → Prog → Nat → StepOutcome
  run_stable : ∀ (p x : Prog) (t t' : Nat) (b : Bool),
    t ≤ t' → run p x t = .halted b → run p x t' = .halted b

/-- Consistency of a `StepMachine`: no run can halt with both `true` and `false`. -/
theorem StepMachine.halted_unique (M : StepMachine.{u}) {p x : M.Prog} {t₁ t₂ : Nat}
    {b₁ b₂ : Bool} (h1 : M.run p x t₁ = .halted b₁) (h2 : M.run p x t₂ = .halted b₂) :
    b₁ = b₂ := by
  by_cases hle : t₁ ≤ t₂
  · have h1' := M.run_stable p x t₁ t₂ b₁ hle h1
    rw [h1'] at h2
    injection h2
  · have hge : t₂ ≤ t₁ := by omega
    have h2' := M.run_stable p x t₂ t₁ b₂ hge h2
    rw [h2'] at h1
    injection h1 with hb
    exact hb.symm

/-- **Anytime Continuous Evaluator (100% Computable at Every Finite Step `t`):**
    - `running`      ↦ `1/2` (`90°` — orthogonal / unresolved)
    - `halted true`  ↦ `1`   (`0°`  — proved / agrees)
    - `halted false` ↦ `0`   (`180°` — refuted / opposes) -/
def evalAt (M : StepMachine.{u}) (p x : M.Prog) (t : Nat) : Truth01 :=
  match M.run p x t with
  | .running      => tHalf
  | .halted true  => tOne
  | .halted false => tZero

/-- **Total Continuous Limit Evaluator (`lim_{t→∞} evalAt M p x t`):**
    Assigns EVERY pair `(p, x)` a total value in `[0, 1]`:
    `1` if it halts true, `0` if it halts false, and `1/2` (`90°`) if it runs forever.
    (Note: `evalAt` is computable at every finite `t`; `evalLimit` is `noncomputable`
    precisely because deciding `∃ t, halts` across all `t : Nat` is the infinitary limit.) -/
noncomputable def evalLimit (M : StepMachine.{u}) (p x : M.Prog) : Truth01 :=
  open Classical in
  if _ : ∃ t, M.run p x t = .halted true then tOne
  else if _ : ∃ t, M.run p x t = .halted false then tZero
  else tHalf

theorem evalLimit_eq_one_iff (M : StepMachine.{u}) (p x : M.Prog) :
    evalLimit M p x = tOne ↔ ∃ t, M.run p x t = .halted true := by
  unfold evalLimit
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i hnot
    split
    · constructor
      · intro h01
        have hv : (0 : Rat) = 1 := congrArg Subtype.val h01
        grind
      · intro h; exact absurd h hnot
    · constructor
      · intro hh1
        have hv : (1 / 2 : Rat) = 1 := congrArg Subtype.val hh1
        grind
      · intro h; exact absurd h hnot

theorem evalLimit_eq_zero_iff (M : StepMachine.{u}) (p x : M.Prog) :
    evalLimit M p x = tZero ↔ ∃ t, M.run p x t = .halted false := by
  unfold evalLimit
  split
  · rename_i ht
    constructor
    · intro h10
      have hv : (1 : Rat) = 0 := congrArg Subtype.val h10
      grind
    · intro hf
      rcases ht with ⟨t₁, h1⟩
      rcases hf with ⟨t₂, h2⟩
      have htf := M.halted_unique h1 h2
      exact Bool.noConfusion htf
  · rename_i hnt
    split
    · rename_i hf
      exact ⟨fun _ => hf, fun _ => rfl⟩
    · rename_i hnf
      constructor
      · intro hh0
        have hv : (1 / 2 : Rat) = 0 := congrArg Subtype.val hh0
        grind
      · intro h; exact absurd h hnf

theorem evalLimit_eq_half_iff (M : StepMachine.{u}) (p x : M.Prog) :
    evalLimit M p x = tHalf ↔ ∀ t, M.run p x t = .running := by
  unfold evalLimit
  split
  · rename_i ht
    constructor
    · intro h1h
      have hv : (1 : Rat) = 1 / 2 := congrArg Subtype.val h1h
      grind
    · intro hrun
      rcases ht with ⟨t, h1⟩
      rw [hrun t] at h1
      cases h1
  · rename_i hnt
    split
    · rename_i hf
      constructor
      · intro h0h
        have hv : (0 : Rat) = 1 / 2 := congrArg Subtype.val h0h
        grind
      · intro hrun
        rcases hf with ⟨t, h2⟩
        rw [hrun t] at h2
        cases h2
    · rename_i hnf
      constructor
      · intro _ t
        cases hr : M.run p x t with
        | running => rfl
        | halted b =>
            cases b with
            | true => exact absurd ⟨t, hr⟩ hnt
            | false => exact absurd ⟨t, hr⟩ hnf
      · intro _; rfl

/-- **Theorem 7a (Universal Convergence of Anytime Continuous Evaluation):**
    For EVERY program `p` and input `x`, the computable finite-time evaluation
    `evalAt M p x t` converges eventually to the total value `evalLimit M p x`! -/
theorem evalAt_converges_to_evalLimit (M : StepMachine.{u}) (p x : M.Prog) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → evalAt M p x t = evalLimit M p x := by
  by_cases ht : ∃ t₀, M.run p x t₀ = .halted true
  · rcases ht with ⟨t₀, h0⟩
    refine ⟨t₀, fun t hle => ?_⟩
    have hst := M.run_stable p x t₀ t true hle h0
    have hlim : evalLimit M p x = tOne := (evalLimit_eq_one_iff M p x).mpr ⟨t₀, h0⟩
    simp only [evalAt, hst, hlim]
  · by_cases hf : ∃ t₀, M.run p x t₀ = .halted false
    · rcases hf with ⟨t₀, h0⟩
      refine ⟨t₀, fun t hle => ?_⟩
      have hst := M.run_stable p x t₀ t false hle h0
      have hlim : evalLimit M p x = tZero := (evalLimit_eq_zero_iff M p x).mpr ⟨t₀, h0⟩
      simp only [evalAt, hst, hlim]
    · refine ⟨0, fun t _ => ?_⟩
      have hrun : ∀ s, M.run p x s = .running := by
        intro s
        cases hr : M.run p x s with
        | running => rfl
        | halted b =>
            cases b with
            | true => exact absurd ⟨s, hr⟩ ht
            | false => exact absurd ⟨s, hr⟩ hf
      have hlim : evalLimit M p x = tHalf := (evalLimit_eq_half_iff M p x).mpr hrun
      simp only [evalAt, hrun t, hlim]

/-- **Theorem 7b (Diagonal Self-Negation Forces Exact `1/2` / `90°` Orthogonality — No Contradiction!):**
    In ANY `StepMachine`, if `D` is a self-negating diagonal program
    (`∀ p, evalLimit M D p = tNeg (evalLimit M p p)`), then `D(D)` does NOT crash
    logic — it is uniquely forced to `1/2` (`90°` orthogonality) and stays `.running`
    at `1/2` for all finite time `t`! -/
theorem continuous_diagonal_forced_orthogonal (M : StepMachine.{u}) (D : M.Prog)
    (hdiag : ∀ p : M.Prog, evalLimit M D p = tNeg (evalLimit M p p)) :
    evalLimit M D D = tHalf ∧ (∀ t : Nat, M.run D D t = .running) ∧
    (∀ t : Nat, evalAt M D D t = tHalf) := by
  have hhalf : evalLimit M D D = tHalf :=
    (tNeg_fixedPoint_iff_half (evalLimit M D D)).mp (hdiag D).symm
  have hrun : ∀ t, M.run D D t = .running := (evalLimit_eq_half_iff M D D).mp hhalf
  refine ⟨hhalf, hrun, fun t => ?_⟩
  simp only [evalAt, hrun t]

/-- Concrete executable `StepMachine` demonstrating NON-VACUITY:
    contains halting-true, halting-false, AND a real step-by-step self-negating
    diagonal program `diag` that simulates `p(p)` and flips its halted output! -/
inductive MiniProg where
  | haltTrue  : MiniProg
  | haltFalse : MiniProg
  | diag      : MiniProg
  deriving DecidableEq, Repr

def miniRun : MiniProg → MiniProg → Nat → StepOutcome
  | .haltTrue,  _, _     => .halted true
  | .haltFalse, _, _     => .halted false
  | .diag,      _, 0     => .running
  | .diag,      p, t + 1 => flipOutcome (miniRun p p t)

theorem miniRun_stable :
    ∀ (t t' : Nat) (p x : MiniProg) (b : Bool),
      t ≤ t' → miniRun p x t = .halted b → miniRun p x t' = .halted b := by
  intro t
  induction t with
  | zero =>
      intro t' p x b _ h0
      cases p with
      | haltTrue => simp only [miniRun] at h0 ⊢; exact h0
      | haltFalse => simp only [miniRun] at h0 ⊢; exact h0
      | diag => cases h0
  | succ t ih =>
      intro t' p x b hle h
      cases p with
      | haltTrue => simp only [miniRun] at h ⊢; exact h
      | haltFalse => simp only [miniRun] at h ⊢; exact h
      | diag =>
          cases t' with
          | zero => omega
          | succ s =>
              simp only [miniRun] at h ⊢
              cases hinner : miniRun x x t with
              | running =>
                  rw [hinner] at h
                  cases h
              | halted b₀ =>
                  rw [hinner] at h
                  have hst := ih s x x b₀ (by omega) hinner
                  rw [hst]
                  exact h

abbrev miniMachine : StepMachine.{0} where
  Prog := MiniProg
  run := miniRun
  run_stable p x t t' b hle h := miniRun_stable t t' p x b hle h

theorem miniMachine_diag_diag_running (t : Nat) :
    miniMachine.run .diag .diag t = .running := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change flipOutcome (miniMachine.run .diag .diag t) = .running
      rw [ih]
      rfl

/-- **Theorem 7c (Non-Vacuity — Concrete Consistent Continuous Diagonalization):**
    In `miniMachine`, the diagonal program `diag` satisfies
    `evalLimit miniMachine .diag p = tNeg (evalLimit miniMachine p p)`
    for EVERY program `p` (including `p = diag` itself!) with ZERO contradiction! -/
theorem miniMachine_diag_universal (p : MiniProg) :
    evalLimit miniMachine .diag p = tNeg (evalLimit miniMachine p p) := by
  cases p with
  | haltTrue =>
      have h1 : evalLimit miniMachine .haltTrue .haltTrue = tOne :=
        (evalLimit_eq_one_iff miniMachine .haltTrue .haltTrue).mpr ⟨0, rfl⟩
      have h2 : evalLimit miniMachine .diag .haltTrue = tZero :=
        (evalLimit_eq_zero_iff miniMachine .diag .haltTrue).mpr ⟨1, rfl⟩
      rw [h1, h2]
      apply Subtype.ext
      show (0 : Rat) = 1 - 1
      grind
  | haltFalse =>
      have h1 : evalLimit miniMachine .haltFalse .haltFalse = tZero :=
        (evalLimit_eq_zero_iff miniMachine .haltFalse .haltFalse).mpr ⟨0, rfl⟩
      have h2 : evalLimit miniMachine .diag .haltFalse = tOne :=
        (evalLimit_eq_one_iff miniMachine .diag .haltFalse).mpr ⟨1, rfl⟩
      rw [h1, h2]
      apply Subtype.ext
      show (1 : Rat) = 1 - 0
      grind
  | diag =>
      have hh : evalLimit miniMachine .diag .diag = tHalf :=
        (evalLimit_eq_half_iff miniMachine .diag .diag).mpr miniMachine_diag_diag_running
      rw [hh]
      exact ((tNeg_fixedPoint_iff_half tHalf).mpr rfl).symm

/-- **Theorem 7d (HONEST EDGE CASE #1 — The "Evil" Discontinuous Diagonal Is Still Impossible!):**
    Continuous truth dissolves the continuous diagonal `eval(D, p) = 1 - eval(p, p)`
    cleanly at `1/2` (`90°`). HOWEVER, NO `StepMachine` can contain a discontinuous
    "evil" diagonal `D_evil` that peeks at whether `evalLimit M p p = 1/2` ("will run
    forever") and halts with `1` while looping when `evalLimit M p p = 1`! -/
theorem evil_diagonal_impossible (M : StepMachine.{u}) (D_evil : M.Prog)
    (h_loop_on_one : ∀ p, evalLimit M p p = tOne → evalLimit M D_evil p = tHalf)
    (h_halt_on_nonone : ∀ p, evalLimit M p p ≠ tOne → evalLimit M D_evil p = tOne) :
    False := by
  by_cases h1 : evalLimit M D_evil D_evil = tOne
  · have hh := h_loop_on_one D_evil h1
    rw [h1] at hh
    have hv : (1 : Rat) = 1 / 2 := congrArg Subtype.val hh
    grind
  · have h1' := h_halt_on_nonone D_evil h1
    exact h1 h1'

-- =====================================================================
-- 8. INFORMATION INTERVALS (`[lo, hi] ⊆ [0, 1]`), SCOTT MONOTONICITY &
--    THE EXACT ROOT CAUSE OF EDGE CASE #1
-- =====================================================================

/-- A closed subinterval `[lo, hi] ⊆ [0, 1]` representing partial information
    about a continuous truth value:
    - `bot = [0, 1]`      : zero information (midpoint `1/2` = `90°`)
    - `exact x = [x, x]`  : sharp continuous truth `x ∈ [0, 1]` -/
@[ext]
structure TruthInterval where
  lo : Truth01
  hi : Truth01
  le : lo.val ≤ hi.val

def iBot : TruthInterval := ⟨tZero, tOne, by simp only [tZero, tOne]; grind⟩
def iExact (x : Truth01) : TruthInterval := ⟨x, x, by grind⟩

/-- Information order `I₁ ⊑ I₂`: `I₂` carries at least as much information as `I₁`
    (it narrows the interval: `I₁.lo ≤ I₂.lo` and `I₂.hi ≤ I₁.hi`). -/
def InfoLe (I₁ I₂ : TruthInterval) : Prop :=
  I₁.lo.val ≤ I₂.lo.val ∧ I₂.hi.val ≤ I₁.hi.val

theorem infoLe_refl (I : TruthInterval) : InfoLe I I :=
  ⟨by grind, by grind⟩

theorem infoLe_trans {I₁ I₂ I₃ : TruthInterval}
    (h12 : InfoLe I₁ I₂) (h23 : InfoLe I₂ I₃) : InfoLe I₁ I₃ :=
  ⟨by have := h12.1; have := h23.1; grind,
   by have := h12.2; have := h23.2; grind⟩

/-- `iBot = [0, 1]` is the least-information element (`iBot ⊑ I` for ALL `I`). -/
theorem iBot_le (I : TruthInterval) : InfoLe iBot I :=
  ⟨by have := I.lo.property; simp only [iBot, tZero]; grind,
   by have := I.hi.property; simp only [iBot, tOne]; grind⟩

/-- Information-monotone operator: gaining more input information can only
    narrow (never contradict or un-learn) the output interval. -/
def InfoMonotone (F : TruthInterval → TruthInterval) : Prop :=
  ∀ I₁ I₂, InfoLe I₁ I₂ → InfoLe (F I₁) (F I₂)

/-- Continuous interval negation `[a, b] ↦ [1 - b, 1 - a]`. -/
def iNeg (I : TruthInterval) : TruthInterval :=
  ⟨tNeg I.hi, tNeg I.lo, by have := I.le; simp only [tNeg]; grind⟩

/-- **Theorem 8a (`iNeg` Is Information-Monotone AND Fixes Both `iBot` and `exact (1/2)`):** -/
theorem iNeg_monotone : InfoMonotone iNeg := by
  intro I₁ I₂ h
  exact ⟨by have := h.2; simp only [iNeg, tNeg]; grind,
         by have := h.1; simp only [iNeg, tNeg]; grind⟩

theorem iNeg_iBot : iNeg iBot = iBot := by
  apply TruthInterval.ext
  · apply Subtype.ext; show (1 : Rat) - 1 = 0; grind
  · apply Subtype.ext; show (1 : Rat) - 0 = 1; grind

theorem iNeg_exact_half : iNeg (iExact tHalf) = iExact tHalf := by
  apply TruthInterval.ext
  · exact (tNeg_fixedPoint_iff_half tHalf).mpr rfl
  · exact (tNeg_fixedPoint_iff_half tHalf).mpr rfl

/-- Kleene iteration starting from zero information `iBot = [0, 1]`. -/
def kleeneIter (F : TruthInterval → TruthInterval) : Nat → TruthInterval
  | 0     => iBot
  | n + 1 => F (kleeneIter F n)

/-- **Theorem 8b (Kleene Monotonicity):**
    Starting from `iBot = [0, 1]`, EVERY information-monotone operator `F`
    produces a monotonically narrowing sequence `F⁰(⊥) ⊑ F¹(⊥) ⊑ F²(⊥) ⊑ …`! -/
theorem kleeneIter_monotone (F : TruthInterval → TruthInterval)
    (hmono : InfoMonotone F) :
    ∀ n : Nat, InfoLe (kleeneIter F n) (kleeneIter F (n + 1)) := by
  intro n
  induction n with
  | zero => exact iBot_le (F iBot)
  | succ n ih => exact hmono _ _ ih

/-- **Theorem 8c (EXACT ROOT CAUSE OF EDGE CASE #1 — Why `D_evil` Fails!):**
    ANY operator `F` behaving like the "evil" halting diagonal
    (`F iBot = iExact tOne`, `F (iExact tOne) = iBot`) is PROVABLY NOT
    information-monotone! Gaining information (`iBot ⊑ iExact tOne`) would have
    to *destroy* information (`iExact tOne ⊑ iBot`, impossible!). -/
theorem evil_oracle_not_infoMonotone (F : TruthInterval → TruthInterval)
    (h_on_bot : F iBot = iExact tOne)
    (h_on_one : F (iExact tOne) = iBot) :
    ¬ InfoMonotone F := by
  intro hmono
  have hle : InfoLe (F iBot) (F (iExact tOne)) := hmono iBot (iExact tOne) (iBot_le (iExact tOne))
  rw [h_on_bot, h_on_one] at hle
  have hlo := hle.1
  simp only [iExact, iBot, tOne, tZero] at hlo
  grind

-- =====================================================================
-- 9. UNIFYING STEP 1 (`Kernel.Axioms`) + STEP 2 (`Continuity`) IN ONE SYSTEM
-- =====================================================================

/-- Judgments about a `StepMachine` inside Step 1's pure `RuleSystem` framework:
    - `stillRunningAt p x t`: at finite step `t`, `p(x)` is unresolved (`1/2` / `90°`)
    - `truthIs p x v`:        the converged continuous truth of `p(x)` is `v ∈ [0, 1]` -/
inductive HaltingJudgment (Prog : Type u) where
  | stillRunningAt : Prog → Prog → Nat → HaltingJudgment Prog
  | truthIs        : Prog → Prog → Truth01 → HaltingJudgment Prog

/-- The 4 pure inference rules unifying Step 1 and Step 2:
    3 finitary 0-premise observation rules + Step 1's infinitary ω-rule (`orthogonalOmega`). -/
inductive ContinuousHaltingRuleId where
  | observeRunning  : ContinuousHaltingRuleId
  | convergeTrue    : ContinuousHaltingRuleId
  | convergeFalse   : ContinuousHaltingRuleId
  | orthogonalOmega : ContinuousHaltingRuleId
  deriving DecidableEq, Repr

/-- **The Unified Step 1 + Step 2 Rule System (`continuousHaltingSystem M`):**
    Built directly as an `Kernel.Axioms.RuleSystem`, combining:
      • Step 1: axioms as 0-premise rules + the infinitary ω-rule (`Kernel.Axioms.omegaRule`)
      • Step 2: continuous relational truth `{0° = 1, 90° = 1/2, 180° = 0}` -/
abbrev continuousHaltingSystem (M : StepMachine.{u}) :
    Kernel.Axioms.RuleSystem.{u, 0} (HaltingJudgment M.Prog) where
  Id := ContinuousHaltingRuleId
  step
    | .observeRunning =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ p x t, j = .stillRunningAt p x t ∧ M.run p x t = .running
    | .convergeTrue =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ p x t, j = .truthIs p x tOne ∧ M.run p x t = .halted true
    | .convergeFalse =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ p x t, j = .truthIs p x tZero ∧ M.run p x t = .halted false
    | .orthogonalOmega => fun P c =>
        ∃ p x, Kernel.Axioms.omegaRule
          (fun t => HaltingJudgment.stillRunningAt p x t)
          (HaltingJudgment.truthIs p x tHalf) P c

/-- **Theorem 9a (Unified Soundness & Consistency):**
    Every derivable judgment in `continuousHaltingSystem M` matches the exact
    execution semantics of `M`, and `truthIs p x v` implies `v = evalLimit M p x`. -/
theorem continuousHalting_sound (M : StepMachine.{u}) {j : HaltingJudgment M.Prog}
    (hd : Kernel.Axioms.Derives (continuousHaltingSystem M) j) :
    match j with
    | .stillRunningAt p x t => M.run p x t = .running
    | .truthIs p x v        => v = evalLimit M p x := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | observeRunning =>
          rcases h with ⟨_, p, x, t, rfl, hrun⟩
          exact hrun
      | convergeTrue =>
          rcases h with ⟨_, p, x, t, rfl, ht⟩
          exact ((evalLimit_eq_one_iff M p x).mpr ⟨t, ht⟩).symm
      | convergeFalse =>
          rcases h with ⟨_, p, x, t, rfl, hf⟩
          exact ((evalLimit_eq_zero_iff M p x).mpr ⟨t, hf⟩).symm
      | orthogonalOmega =>
          rcases h with ⟨p, x, rfl, rfl⟩
          have hall : ∀ t : Nat, M.run p x t = .running := fun t => ih (.stillRunningAt p x t) ⟨t, rfl⟩
          exact ((evalLimit_eq_half_iff M p x).mpr hall).symm

/-- **Theorem 9b (Unified Exact Completeness & Uniqueness — Zero Undecidable Gaps!):**
    For EVERY program `p`, input `x`, and `v : Truth01`:
      `Derives (continuousHaltingSystem M) (.truthIs p x v) ↔ v = evalLimit M p x`.
    Hence EVERY computation `(p, x)` has a UNIQUE derivable continuous truth value! -/
theorem continuousHalting_iff_evalLimit (M : StepMachine.{u}) (p x : M.Prog) (v : Truth01) :
    Kernel.Axioms.Derives (continuousHaltingSystem M) (.truthIs p x v) ↔
      v = evalLimit M p x := by
  constructor
  · intro hd
    exact continuousHalting_sound M hd
  · intro hv
    subst hv
    by_cases ht : ∃ t, M.run p x t = .halted true
    · rcases ht with ⟨t, h1⟩
      have heq : evalLimit M p x = tOne := (evalLimit_eq_one_iff M p x).mpr ⟨t, h1⟩
      rw [heq]
      exact Kernel.Axioms.Derives.step (S := continuousHaltingSystem M) .convergeTrue
        ⟨rfl, p, x, t, rfl, h1⟩ (fun _ hp => False.elim hp)
    · by_cases hf : ∃ t, M.run p x t = .halted false
      · rcases hf with ⟨t, h2⟩
        have heq : evalLimit M p x = tZero := (evalLimit_eq_zero_iff M p x).mpr ⟨t, h2⟩
        rw [heq]
        exact Kernel.Axioms.Derives.step (S := continuousHaltingSystem M) .convergeFalse
          ⟨rfl, p, x, t, rfl, h2⟩ (fun _ hp => False.elim hp)
      · have hrun : ∀ t, M.run p x t = .running := by
          intro t
          cases hr : M.run p x t with
          | running => rfl
          | halted b =>
              cases b with
              | true => exact absurd ⟨t, hr⟩ ht
              | false => exact absurd ⟨t, hr⟩ hf
        have heq : evalLimit M p x = tHalf := (evalLimit_eq_half_iff M p x).mpr hrun
        rw [heq]
        refine Kernel.Axioms.Derives.step (S := continuousHaltingSystem M) .orthogonalOmega
          ⟨p, x, rfl, rfl⟩ ?_
        rintro j ⟨t, rfl⟩
        exact Kernel.Axioms.Derives.step (S := continuousHaltingSystem M) .observeRunning
          ⟨rfl, p, x, t, rfl, hrun t⟩ (fun _ hp => False.elim hp)

theorem continuousHalting_exists_unique (M : StepMachine.{u}) (p x : M.Prog) :
    ∃ v : Truth01,
      Kernel.Axioms.Derives (continuousHaltingSystem M) (.truthIs p x v) ∧
      ∀ v', Kernel.Axioms.Derives (continuousHaltingSystem M) (.truthIs p x v') → v' = v := by
  refine ⟨evalLimit M p x, (continuousHalting_iff_evalLimit M p x _).mpr rfl, ?_⟩
  intro v' hv'
  exact (continuousHalting_iff_evalLimit M p x v').mp hv'

/-- **Theorem 9c (Consistent Self-Referential Diagonalization INSIDE Step 1's RuleSystem):**
    In `continuousHaltingSystem miniMachine`, diagonal self-negation holds for EVERY
    program `p` AND derives `truthIs .diag .diag tHalf` (`1/2` = `90°`) with zero contradiction! -/
theorem continuousHalting_miniMachine_diag :
    Kernel.Axioms.Derives (continuousHaltingSystem miniMachine) (.truthIs .diag .diag tHalf) ∧
    (∀ (p : MiniProg) (v : Truth01),
      Kernel.Axioms.Derives (continuousHaltingSystem miniMachine) (.truthIs p p v) →
      Kernel.Axioms.Derives (continuousHaltingSystem miniMachine) (.truthIs .diag p (tNeg v))) := by
  constructor
  · rw [continuousHalting_iff_evalLimit]
    exact ((evalLimit_eq_half_iff miniMachine .diag .diag).mpr miniMachine_diag_diag_running).symm
  · intro p v hv
    rw [continuousHalting_iff_evalLimit] at hv ⊢
    rw [hv, miniMachine_diag_universal]

/-- **Theorem 9d (HONEST EDGE CASE #2 — Step 1's Infinitary ω-Rule Is Strictly Necessary to
    Derive `1/2` (`90°`) for `diag(diag)`!):**
    Using Step 1's `Kernel.Axioms.Independent`, removing ONLY `.orthogonalOmega` leaves
    `truthIs .diag .diag tHalf` underivable — proving that Step 1's infinitary ω-rule
    and Step 2's continuous `90°` orthogonality are two interlocking halves of ONE foundation! -/
theorem continuousHalting_omega_independent :
    Kernel.Axioms.Independent (continuousHaltingSystem miniMachine) .orthogonalOmega := by
  refine ⟨.truthIs .diag .diag tHalf, continuousHalting_miniMachine_diag.1, ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hj : j.val with
      | observeRunning =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, _, heq, _⟩
          cases heq
      | convergeTrue =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, _, heq, _⟩
          injection heq with _ _ hv
          have hv' : (1 / 2 : Rat) = 1 := congrArg Subtype.val hv
          grind
      | convergeFalse =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, _, heq, _⟩
          injection heq with _ _ hv
          have hv' : (1 / 2 : Rat) = 0 := congrArg Subtype.val hv
          grind
      | orthogonalOmega =>
          exact j.property hj

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms lawvere_fixed_point
#print axioms no_pointSurjective_of_fixedPointFree
#print axioms bool_not_fixedPointFree
#print axioms cantor_no_surjection
#print axioms no_total_halting_decider
#print axioms no_binary_truth_with_liar
#print axioms snappedNeg_fixedPointFree
#print axioms no_self_eval_with_discrete_lens
#print axioms unit_sphere_antipodal_fixedPointFree
#print axioms qRel_w_eq_dot
#print axioms qRel_unit_pythagoras
#print axioms qRel_right_relativity
#print axioms qRel_self
#print axioms qRel_neg_self
#print axioms relational_dot_fixedPoint_iff_orthogonal
#print axioms relational_quat_fixedPoint_iff_pure_im
#print axioms relational_agree_fixedPoint_iff_orthogonal
#print axioms exists_orthogonal_unitSpins
#print axioms tNeg_fixedPoint_iff_half
#print axioms bisect_width
#print axioms bisect_cauchy
#print axioms brouwer_1d_cauchy_residual_vanishes
#print axioms brouwer_1d_approx_fixed_point
#print axioms threshold_not_uniformlyContinuous
#print axioms tNeg_uniformlyContinuous
#print axioms evalC_liar_consistent
#print axioms evalC_liar_unique
#print axioms gradedSystem_sound
#print axioms evalAt_converges_to_evalLimit
#print axioms continuous_diagonal_forced_orthogonal
#print axioms miniMachine_diag_universal
#print axioms evil_diagonal_impossible
#print axioms iNeg_monotone
#print axioms iNeg_iBot
#print axioms iNeg_exact_half
#print axioms kleeneIter_monotone
#print axioms evil_oracle_not_infoMonotone
#print axioms continuousHalting_sound
#print axioms continuousHalting_iff_evalLimit
#print axioms continuousHalting_exists_unique
#print axioms continuousHalting_miniMachine_diag
#print axioms continuousHalting_omega_independent

end Kernel.Halting
