# Numbers (`ToN/math/Numbers.lean`)

> **Core claim:** Static "number systems" are not an arbitrary museum ladder ($\mathbb{N} \subset \mathbb{Z} \subset \mathbb{Q} \subset \mathbb{R} \subset \mathbb{C} \subset \mathbb{H} \subset \mathbb{O} \subset \mathbb{S} \dots$). Fundamentally, numbers dissolve into **composable actions** (`Action α := α → α`) and **time-snapshots of continuous flows** (`qFlowSnap Ω t = qExp (t · Ω)`). Function composition is always associative — and that single fact cleanly separates self-closing actions ($\mathbb{R} \subset \mathbb{C} \subset \mathbb{H}$), non-collapsing norm-preserving Clifford chains ($\mathbb{O} \to \operatorname{Cl}(0,6)$), and total algebraic collapse ($\mathbb{S}$).

---

## Why the Static Number Ladder Dissolves

Classical algebra presents number systems as progressively weirder static sets: first you add negatives, then fractions, then limits, then $i$, then lose commutativity at $\mathbb{H}$, then lose associativity at $\mathbb{O}$, then lose division at $\mathbb{S}$.

View numbers dynamically instead — as **actions on state** (`L_a(x) = a · x`) or **snapshots of continuous flows** (`t ↦ exp(t · Ω)`):
* **Counting $\mathbb{N}$** is just iterating an action $n$ times (`iterAction`): addition is composition (`f^(m+n) = f^m ∘ f^n`) and multiplication is nested iteration (`f^(m·n) = (f^n)^m`).
* **Cayley's Wall:** action composition `actComp` is *definitionally* associative. Therefore an algebraic structure embeds faithfully into composable single-step actions **if and only if** it is associative.
* **The Frobenius Ceiling ($\mathbb{R} \subset \mathbb{C} \subset \mathbb{H}$):** inside $\mathbb{H}$, every classical subsystem is an *intrinsic commutativity slice* (center $= \mathbb{R}$, centralizer of any unit axis $\hat{\omega} \in S^2 = \mathbb{C}$, any two non-commuting turning axes span all 4D of $\mathbb{H}$ — no 3D subalgebra exists). Beyond 3 imaginary axes, associativity itself forces a 4-line contradiction.
* **Pure Turns vs. Superposition:** unit turns (`‖u‖² = 1`) never create scale; scale and turning decouple cleanly. Additive superposition (`+`) is what manufactures `0`, counting `ℕ`, and irrational scales like $\sqrt{2} = \|1 + i\|$ that escape $\mathbb{Q}$.
* **Octonion Chains ($\mathbb{O} \to \operatorname{Cl}(0, 6)$) vs. Sedenion Collapse ($\mathbb{S}$):** at 8D ($\mathbb{O}$), elements can no longer collapse 2-step action chains into single octonions, yet norm preservation and alternativity survive — so chained left actions $L_a \circ L_b \circ \cdots$ form the associative Clifford algebra $\operatorname{Cl}(0, 6)$ (with the 7th generator collapsing onto the 6-fold chain $L_{e_7} = L_{e_1} \circ \cdots \circ L_{e_6}$). One more doubling ($\mathbb{S}$) hits a total cliff: explicit nonzero zero divisors shatter multiplicative norm **and** both left and right alternativity simultaneously.

---

## What `ToN/math/Numbers.lean` Proves

Built directly on `import Kernel.Rules`, `import ToN.Math.Halting`, and `import ToN.Math.E` (`namespace ToN.Math.Numbers`, zero proof placeholders, zero external libraries):

1. **Actions, Iteration, Cayley's Wall & Continuous Flow Snapshots:**
   * `Action`, `actId`, `actComp`, `actComp_assoc`, `actComp_id_left`, `actComp_id_right` (0 axioms).
   * `iterAction_add` & `iterAction_mul`: counting addition and multiplication emerge directly from action composition and nesting (0 axioms).
   * `UnitalMagma`, `leftAct`, `leftAct_injective`, `cayley_leftAct_hom_iff_assoc`, and `no_faithful_action_embedding_of_not_assoc`: exact equivalence between associativity and faithful action embeddings.
   * `qLeftAct_comp`, `qLeftAct_injective`, `qFlowSnap`, `qFlowSnap_zero`, `qFlowSnap_time_comp`, `qFlowSnap_real_one_eq_e`, and `qFlowSnap_pureIm_unit_norm`: bridges static quaternion actions directly to `ToN.Math.E`'s continuous unit-motion flows.
2. **Self-Closing No-Collapse Actions Force $\mathbb{R} \subset \mathbb{C} \subset \mathbb{H}$:**
   * **Intrinsic commutativity slices (no coordinate-zeroing):** `qCenter_iff` / `qCenter_iff_scalar` (center $= \mathbb{R}$), `qCentralizer_iff` & `qCentralizer_complex_mul` (centralizer of *any* pure unit axis $\hat{\omega} \in S^2$ is canonically isomorphic to $\mathbb{C}$), and `no_3d_subalgebra_in_H` (two non-commuting pure imaginary axes immediately make $\{1, u, v, [u, v]\}$ linearly independent over $\mathbb{Q}$).
   * **Abstract Frobenius Wall (0 axioms, zero external libraries):** `NoCollapseAssocAlg` (instantiated by `quatNoCollapseAssocAlg`), `frobenius_two_axes_force_third` ($i, j$ force $k = ij$), and `frobenius_no_fourth_im_axis` (4-line associativity kill-shot: any nonzero $e$ anticommuting with nonzero $i, j$, and $ij$ derives `False` — without even needing $ij = -ji$!).
   * **Scale vs. Turn & Superposition:** `unit_mul_preserves_norm`, `polar_scale_turn_decouple`, `superposition_creates_zero`, `superposition_creates_nat`, `no_rat_sq_eq_two` & `superposition_creates_irrational_scale` ($\|1 + i\|^2 = 2$ has no rational square root), `quat_universal_quadratic` ($q^2 - 2wq + \|q\|^2 = 0$), and `quat_sq_add_one_sphere` / `quat_sq_add_one_distinct_roots` (the entire 2-sphere $S^2$ solves $q^2 + 1 = 0$).
3. **Octonion Action Chains ($\mathbb{O} \to \operatorname{Cl}(0, 6)$) vs. Sedenion Collapse ($\mathbb{S}$):**
   * `OctQ` via Cayley–Dickson doubling of `QuatQ`, with `octNorm2_mul` (Degen's 8-square identity proved algebraically), `oct_not_assoc` (`(e₁ · e₂) · e₄ ≠ e₁ · (e₂ · e₄)`), `oct_no_faithful_action_embedding` (corollary of Cayley's Wall), `oct_left_alt`, and `oct_right_alt` (via `octConj_mul`).
   * **Clifford Operator Chains:** `octLeft_chain_assoc`, `octLeft_unit_preserves_norm`, `octLeft_chain_no_single_collapse`, `octLeft_polarized_alt`, coordinate-free `octLeft_clifford_general` ($L_u L_v + L_v L_u = -2\langle u, v\rangle \operatorname{Id}$), `octLeft_clifford_sq` ($L_{e_k}^2 = -\operatorname{Id}$), `octLeft_clifford_anticomm` ($L_{e_j} L_{e_k} + L_{e_k} L_{e_j} = 0$), and exact `Cl(0, 6)` reduction `octLeft_volume_seven_eq_neg` / `octLeft_e7_eq_six_chain` ($L_{e_7} = L_{e_1} \circ L_{e_2} \circ L_{e_3} \circ L_{e_4} \circ L_{e_5} \circ L_{e_6}$).
   * **Sedenion Cliff (`SedQ`):** explicit pure-imaginary zero divisors `sedA = e₁ + e₁₁`, `sedB = e₄ + e₁₄` (`sed_zero_divisor`, norm² `2` each, product `0`), immediately proving `sed_norm_not_mul`, `sed_not_left_alt`, and `sed_not_right_alt`.
4. **Unified with `Kernel.Rules` (`actionRuleSystem`):**
   * Embeds quaternion self-closing actions and octonion norm-preserving chains into one `Kernel.Rules.RuleSystem` with soundness (`actionRuleSystem_sound`).
   * **Sharp Rule-Theoretic Dichotomy:** quaternion composition `.qComp` is **`Kernel.Rules.Redundant`** (`actionRuleSystem_qComp_redundant` — self-closure collapses composites back into `.qGen`), whereas octonion chain composition `.octChainComp` is strictly **`Kernel.Rules.Independent`** (`actionRuleSystem_octChainComp_independent` — non-collapsing $\operatorname{Cl}(0,6)$ chains cannot be reduced to single octonions!).

---

## Honest Boundaries

* **Cauchy Completion Boundary (`superposition_creates_irrational_scale`):** working over exact rationals `QuatQ` keeps every algebraic theorem constructive and exact, while explicitly proving `qNorm2 (qAdd qOne qI) = 2` and `no_rat_sq_eq_two` — exact polar normalization $q = \|q\| \cdot (q/\|q\|)$ of arbitrary additive superpositions requires Cauchy completion $\mathbb{R}$.
* **Abstract Frobenius Wall vs. Full Dimension-Classification Theorem:** `frobenius_two_axes_force_third`, `frobenius_no_fourth_im_axis`, and `no_3d_subalgebra_in_H` isolate the exact algebraic engine of Frobenius's ceiling (why 3D fails and why a 4th anticommuting imaginary axis is impossible under associativity + no zero divisors + $\operatorname{char} \neq 2$). Proving that *every* finite-dimensional associative division algebra over $\mathbb{R}$ splits into real + pure imaginary parts via minimal polynomials of degree $\le 2$ (the Fundamental Theorem of Algebra / real-closed completeness step) lives in the real-analysis layer beyond pure rational algebra.
