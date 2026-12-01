# Infinity (`ToN/math/Infinity.lean`)

> **Core claim:** "Infinity" is not a mystical giant static number or an endless zoo of Cantor monsters. Fundamentally, infinity splits cleanly into **two concrete aspects of continuous motion** — **unbounded outward steps** ($\aleph_0$) and **endless inward zoom** ($2^{\aleph_0}$). Staying continuous **collapses Cantor's higher monster tower** (`|C(ℝ, ℝ)| = 2^ℵ₀`, never `2^(2^ℵ₀)`): higher infinities appear *only* when you admit discontinuous `Bool`-snapping predicates.

---

## Why "Infinity" Splits Into Two Faces of Motion

Classical set theory treats infinity as a surreal static ladder of ever-bigger finished containers ($\aleph_0 < 2^{\aleph_0} < 2^{2^{\aleph_0}} < \cdots$).

View infinity through continuous motion instead — and everything sharpens into two geometric operations linked by a single mirror:
* **Infinity #1 — Unbounded Outward Steps ($\aleph_0$ / Discrete Skeleton):** you can always take one more finite step (`no_largest_nat`, `archimedean_nat`), and shifting, interleaving, or diagonal-pairing still fits inside ONE numbered list (Hilbert's Hotel: $\aleph_0 + 1 = \aleph_0 + \aleph_0 = \aleph_0 \times \aleph_0 = \aleph_0$). The *entire* discrete skeleton — $\mathbb{Z}$, $\mathbb{Q}$, 4D rational quaternions `QuatQ`, and every finite integer polynomial (`List Int`) — lives on one countable list.
* **Infinity #2 — Endless Inward Zoom ($2^{\aleph_0}$ / The Continuum):** pinpointing one exact continuous location inside $[0, 1]$ is an endless binary stream of left/right zoom choices (`ZoomPath := Nat → Bool`). Dyadic zooming halves the bracket $(1/2)^n$ to a Cauchy point (with one honest boundary-gluing edge case: `0.1000...` and `0.0111...` both land at `1/2`); ternary zooming leaves an open middle moat so distinct paths stay permanently separated, and **no numbered list of Cauchy sequences ever covers $[0, 1]$**.
* **The Continuous Collapse Theorem ($|C(\mathbb{R}, \mathbb{R})| = 2^{\aleph_0}$, NEVER $2^{2^{\aleph_0}}$):** arbitrary discontinuous `Bool`-snapping functions `ZoomPath → Bool` jump strictly above $2^{\aleph_0}$ (Lawvere / Cantor). By contrast, every **continuous** real function $\mathbb{R} \to \mathbb{R}$ (and every continuous 4D quaternion function $\mathbb{H} \to \mathbb{H}$) is 100% uniquely pinned by its values on the countable rational skeleton ($\mathbb{Q}$ / `QuatQ`). Since $(2^{\aleph_0})^{\aleph_0} = 2^{\aleph_0}$, the *entire* space of continuous functions collapses straight back down to a single `ZoomPath` ($2^{\aleph_0}$)!
* **Outward $\leftrightarrow$ Inward Duality & Geometric Circle Horizon:** the reciprocal involution $x \mapsto 1/x$ flips spinning outward $[1, \infty)$ strictly into zooming inward $(0, 1]$. Rational stereographic projection `stereo(t)` wraps the entire unbounded line injectively onto the finite unit circle $\|q\|^2 = 1$ inside `QuatQ`, turning $t \mapsto 1/t$ into exact reflection $w \mapsto -w$ across the imaginary axis — with `-1` as the single geometric horizon point approached as $|t| \to \infty$.

---

## What `ToN/math/Infinity.lean` Proves

Built directly on `import Kernel.Rules`, `import ToN.Math.Halting`, `import ToN.Math.E`, and `import ToN.Math.Numbers` (`namespace ToN.Math.Infinity`, zero proof placeholders, zero external libraries):

1. **Infinity #1 — Unbounded Outward Steps & Countable Skeleton ($\aleph_0$):**
   * `no_largest_nat`, `no_largest_rat`, `archimedean_nat`, `archimedean_inv`, and `iterAction_succ_zero` (linking outward counting directly to `ToN.Math.Numbers.iterAction`).
   * **Hilbert's Hotel (explicit constructive bijections):** `bijection_option_nat` ($\aleph_0 + 1 = \aleph_0$), `bijection_sum_nat` ($\aleph_0 + \aleph_0 = \aleph_0$), and `bijection_pair_nat` ($\aleph_0 \times \aleph_0 = \aleph_0$ via exact Cantor pairing $(a+b)(a+b+1)/2 + b$ and its diagonal inverse).
   * **Entire Discrete Skeleton in $\aleph_0$:** `bijection_int_nat` ($\mathbb{Z}$), `rat_countable` & `rat_enumerable` ($\mathbb{Q}$), `quatQ_countable` & `quatQ_enumerable` (`QuatQ`), `bijection_list_nat_nat` & `list_nat_countable` (`List Nat`), and `bijection_list_int_nat` / `list_int_countable` / `list_int_enumerable` (every finite integer polynomial `List Int`).
2. **Infinity #2 — Endless Inward Zoom ($2^{\aleph_0}$) & True Continuum Uncountability:**
   * `ZoomPath := Nat → Bool`, dyadic zoom `zoomBounds` / `zoomLo` / `zoomHi` with `zoom_in_unit`, `zoom_width` ($(1/2)^n$), `zoom_nested`, `zoomLo_cauchy`, and `zoomLo_eq_zoomHi`.
   * **Honest Edge Case — Dyadic Endpoint Glue:** `pathHalfRight` (`0.1000...`), `pathHalfLeft` (`0.0111...`), `pathHalf_distinct`, and `zoom_dyadic_glue` proving two distinct binary zoom paths converge to the exact same Cauchy point `1/2`.
   * **Ternary Zoom Strict Separation:** `terZoomBounds` / `terZoomLo` / `terZoomHi`, `terZoom_width` ($(1/3)^n$), `terZoomLo_cauchy`, and `terZoom_injective_mod_cauchy` (distinct zoom paths stay separated by $\ge (1/3)^{k+1} > 0$ forever).
   * **Uncountability Directly on Cauchy Reals Mod `CauchyEq`:** `zoomPath_uncountable` (3-line corollary of `ToN.Math.Halting.cantor_no_surjection`) and `cauchy_unit_interval_uncountable` (Cantor 1874 nested-thirds diagonal construction guaranteeing a permanent gap $\ge \frac{1}{18}(1/3)^k > 0$ against every Cauchy sequence in any countable list — zero `0.999...` bug).
3. **The Continuous Collapse Theorem ($|C(\mathbb{R}, \mathbb{R})| = 2^{\aleph_0}$, NEVER $2^{2^{\aleph_0}}$):**
   * `cantor_higher_tower`: discontinuous `Bool`-snapping predicates `ZoomPath → Bool` strictly jump above $2^{\aleph_0}$ (`ToN.Math.Halting.cantor_no_surjection`).
   * **Rational Rigidity:** `IsContinuousCauchy` & `IsQContinuousCauchy` respect `CauchyEq`/`QCauchyEq` (`isContinuousCauchy_respects_eq`, `isQContinuousCauchy_respects_eq`) and are 100% determined by countable rational values (`continuous_determined_by_rat` on $\mathbb{R}$, `qContinuous_determined_by_quatQ` on $\mathbb{H}$).
   * **Exact Cardinality Collapse:** `zoomPath_seq_bijection` ($(2^{\aleph_0})^{\aleph_0} = 2^{\aleph_0}$), `encodeNatSeq_injective` (6-line pair-coding injection `(Nat → Nat) → ZoomPath`), `cauchy_seq_injects_into_zoomPath`, `rat_to_cauchy_injects_into_zoomPath`, `encodeContFn_eq_iff` (exact iff with extensional `ContFnEq`), **`continuous_collapse_to_continuum`** (`ContRealFn → ZoomPath` injective), **`continuum_embeds_into_continuous`** (`ZoomPath → ContRealFn` injective), and **`qContinuous_collapse_to_continuum`** (`QContFn → ZoomPath` injective on 4D quaternions!).
4. **Outward $\leftrightarrow$ Inward Duality & Geometric Circle Horizon (`QuatQ`):**
   * Reciprocal duality: `recip_outward_to_inward`, `recip_inward_to_outward`, `recip_strict_anti`, and `recip_involution`.
   * Stereographic projection `stereo (t : Rat) : QuatQ`: `stereo_denom_pos`, `stereo_unit_circle` ($\|q\|^2 = 1$), `stereo_left_inv` ($t = x/(w+1)$), `stereo_injective`, `stereo_never_neg_one`, `stereo_recip_reflect` ($t \mapsto 1/t$ reflects $w \mapsto -w$), `stereo_dist_to_horizon` ($\|\text{stereo}(t) - (-1)\|^2 = 4/(1+t^2)$), and `stereo_approaches_horizon`.
5. **Unified with `Kernel.Rules` (`infinityRuleSystem`):**
   * Combines finitary outward stepping (`.stepZero`, `.stepSucc`), finite dyadic zoom refinement (`.zoomInit`, `.zoomRefine`), and Step 1's infinitary `Kernel.Rules.omegaRule` (`.zoomOmega`) inside ONE `RuleSystem`.
   * Proves soundness (`infinityRuleSystem_sound`), universal zoom-limit derivability (`infinityRuleSystem_zoomConverges`), strict independence of the infinitary zoom rule (`infinityRuleSystem_zoom_independent`), and strict independence of outward stepping (`infinityRuleSystem_stepSucc_independent`).

---

## Honest Boundaries

* **Dyadic Boundary Gluing (`zoom_dyadic_glue`):** naive binary zoom paths do *not* inject into $[0, 1]$ modulo `CauchyEq` because dyadic rationals have two representations (`0.1000...` and `0.0111...`). Switching to ternary thirds (`terZoom_injective_mod_cauchy`) resolves the gluing cleanly at the cost of leaving middle-third gaps (a Cantor set inside $[0, 1]$).
* **Classical Choice for Canonical Quotients & Diagonal Extraction:** every discrete skeleton bijection (`Nat`, `Int`, `Rat`, `QuatQ`, `List Nat`, `List Int`), `zoomPath_seq_bijection`, `encodeNatSeq_injective`, `continuous_determined_by_rat`, `qContinuous_determined_by_quatQ`, `zoomPath_uncountable`, and `cantor_higher_tower` use zero choice axioms beyond standard `Rat` lemmas (many use zero axioms at all!). Extracting stabilization indices in `cauchy_unit_interval_uncountable` and canonical `CauchyEq` representatives in `continuous_collapse_to_continuum` / `qContinuous_collapse_to_continuum` uses Lean's standard `Classical.choice` + `Quot.sound` (zero custom axioms, zero proof placeholders).
