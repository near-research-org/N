# Halting (`ToN/math/Halting.lean`)

> **Core claim:** Undecidability and the Halting Paradox are artifacts of forcing a **discrete binary lens** (`Bool`) onto self-referential truth. When relational truth is continuous — derived from the full **quaternion product** $a \cdot \bar{b}$ — self-referential diagonalization dissolves into exact **$90^\circ$ orthogonality** ($1/2$, pure imaginary unit torque).

---

## The Problem It Dissolves
Cantor's diagonalization, Turing's Halting Problem, and Tarski's Undefinability of Truth are all instances of **Lawvere's Fixed-Point Theorem**: any truth space with a fixed-point-free negation (`Bool.not`) explodes under self-reference, producing "undecidable" paradoxes.

---

## What `ToN/math/Halting.lean` Proves

Built directly on `import Kernel.Rules` (`namespace ToN.Math.Halting`, zero proof placeholders, zero external libraries):

1. **The Discrete Wall (All 0 Axioms, Certified Non-Vacuous):**
   * `lawvere_fixed_point` & `no_pointSurjective_of_fixedPointFree`: Lawvere's theorem in 10 lines.
   * `cantor_no_surjection`, `no_computable_halting_decider` (with code-indexed computable evaluator `Eval : Prog → Prog → Prog → Bool` and explicit non-vacuity witness `boolProgramModel` / `programModel_nonempty`), and `no_binary_truth_with_liar`: Cantor, Halting, and Tarski fall out immediately on `Bool`.
   * **Discrete-Lens Wall (`no_self_eval_with_discrete_lens`):** Even inside a continuous truth space, permitting *any* binary threshold/snap operation as an internal connective restores the exact same contradiction.
2. **Relational Truth from the Full Quaternion Product (`a · b̄`):**
   * `QuatQ`, `UnitSpinQ` ($S^3$), `qMul`, `qRel a b := qMul a (qConj b)`, and continuous agreement `qAgree a b := (1 + (qRel a b).w) / 2` ($\cos^2(\theta/2)$).
   * `qRel_w_eq_dot`: projection $\langle a, b \rangle$ drops out as the real scalar part `(a · b̄).w`.
   * `qRel_unit_pythagoras`: exact projection–torque split $w^2 + \|\operatorname{Im}(a \cdot \bar{b})\|^2 = 1$ ($\cos^2\theta + \sin^2\theta = 1$).
   * `qRel_right_relativity`: rotating both spins by any $u \in S^3$ leaves the entire relational quaternion invariant.
   * `relational_quat_fixedPoint_iff_pure_im`: negation-invariance holds iff real projection $= 0$ **and** imaginary torque is a unit pure quaternion ($\|\operatorname{Im}\|^2 = 1$). **$90^\circ$ independence is not "nothing" — it is 100% pure rotation/torque.**
3. **Constructive Continuous Fixed Point & Continuous Halting:**
   * `[0, 1]` rational continuum (`Truth01`), unique negation fixed point `tNeg_fixedPoint_iff_half` ($1 - x = x \iff x = 1/2$), and constructive 1D Brouwer bisection (`bisect_cauchy`, `brouwer_1d_approx_fixed_point`).
   * `LiarLang` (`evalC_liar_consistent`, `evalC_liar_unique`) + `StepMachine` continuous halting (`evalAt_converges_to_evalLimit`, `continuous_diagonal_forced_orthogonal`, executable non-vacuous `miniMachine_diag_universal`).
4. **Unified with `Kernel.Rules`:**
   * `continuousHaltingSystem` embeds continuous halting into `Kernel.Rules.RuleSystem` using the $\omega$-rule, proving soundness (`continuousHalting_sound`), exactness (`continuousHalting_iff_evalLimit`), and strict independence of the $\omega$-rule (`continuousHalting_omega_independent`) — **Halting genuinely needs Step 1's infinitary rule!**
5. **Two Honest Edge Cases (Time-Trajectory Boundary):**
   * **Edge Case 1 — Hollow Sphere Trap (`unit_sphere_antipodal_fixedPointFree`):** On $S^3$ alone, antipodal negation $q \mapsto -q$ still has no static fixed point.
   * **Edge Case 2 — Non-Monotone "Evil" Oracle (`evil_diagonal_impossible`, `evil_oracle_not_infoMonotone`):** A discontinuous diagonal oracle (`1 ↦ 1/2`, `≠ 1 ↦ 1`) still has no static fixed point. Both require truth to live as a continuous **function of time**.
