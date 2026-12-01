# Limits (`ToN/math/Limits.lean`)

> **Core claim:** A limit is not a clunky 19th-century inequality ritual — it is **sliding the scale knob** to either pole of the continuum. **Zooming IN (Microscope, $h \to 0$)** kills curvature ($h^2 \to 0$) to reveal local straight-line velocity — which equals **exact limit-free algebra** via Dual Quaternions ($\varepsilon^2 = 0$). **Zooming OUT (Telescope, $x \to \infty$)** kills local noise ($1/x \to 0$) to reveal global laws. The reciprocal map $x \mapsto 1/x$ is an **exact mirror** swapping Microscope $\leftrightarrow$ Telescope identically.

---

## Why Limits Dissolve Into One Scale Knob

Classical calculus introduces limits twice — first as messy $\varepsilon$–$\delta$ inequalities as $h \to 0$, and again as asymptotic $M$–$\varepsilon$ inequalities as $x \to \infty$, while banishing infinitesimals as "unrigorous."

Slide the scale knob instead — and all three snap into one clean picture:
* **Microscope ($h \to 0$, `LimAt` / `LimAtRight`):** zooming arbitrarily close around a point (without snapping onto the singular point itself!) resolves removable $0/0$ holes (`(x² - 1)/(x - 1) → 2`) and extracts local straight-line velocity (`HasDerivAt`).
* **Telescope ($x \to \infty$, `LimAtInf`):** zooming arbitrarily far outward kills local reciprocal noise (`1/x → 0`) and exposes long-run global behavior.
* **Exact Mirror Symmetry ($x \mapsto 1/x$):** zooming out to $\infty$ is *literally* zooming in to $0^+$ through the reciprocal lens (`LimAtInf f L ↔ LimAtRight (fun h => f (1 / h)) 0 L`). On `ToN.Math.Infinity`'s stereographic unit circle, `t ↦ 1/t` is exact left-right reflection `w ↦ -w` — swapping the Microscope pole (`0 ↦ +1`) with the Telescope horizon (`∞ ↦ -1`) while pivoting at unit scale (`1 ↦ i`). Even failure modes mirror cleanly: blow-up at $\infty$ (`id`) mirrors pole blow-up at $0^+$ (`1/h`), and oscillation at $\infty$ (`oscOut`) mirrors wild oscillation at $0^+$ (`oscOut (1/h)`).
* **Local Microscope = Exact Algebra ($\varepsilon^2 = 0$, Dual Quaternions `DualQ`):** inside $\mathbb{H}[\varepsilon]/(\varepsilon^2)$, squaring an infinitesimal kills curvature algebraically (`dEps_sq_zero`). Multiplication automatically satisfies the Leibniz product rule (`dMul_leibniz`), unit dual norm forces exact tangent orthogonality on $S^3$ (`dNorm2 ⟨a, b⟩ = dOne ↔ ‖a‖² = 1 ∧ ⟨a, b⟩ = 0`, reducing at `a = 1` to pure 3D angular velocity `b.w = 0`), and `qExp` on pure infinitesimal `ε·Ω` terminates at term `1` as `1 + ε·Ω` (`dExp_eps_step`).
* **Why Classical $\mathbb{R}$ Needed $\varepsilon$–$\delta$ Limits (Lawvere's 4-Line SDG Wall):** in any Kock–Lawvere infinitesimal ring, microlinearity (`f(d) = f(0) + b·d`) **strictly forbids any `Bool`-snapping classifier at `0`** (`sdg_forbids_bool_snap`, zero axioms!): snapping `0 ↦ 1` and nonzero `ε ↦ 0` forces `0 = 1 + b·ε`, and multiplying by `ε` collapses `b·ε² = 0` to yield `0 = ε`, contradicting `ε ≠ 0`! Because classical logic assumes global `Bool`-valued excluded middle (`sdg_classical_impossibility`), classical $\mathbb{R}$ cannot host nilpotent infinitesimals globally and simulates local zoom via $\varepsilon$–$\delta$ limits — yet for **every polynomial**, algebraic zoom (`ε² = 0`) and microscope limit zoom (`h → 0`) agree identically (`dual_eq_limit_deriv_poly`)!

---

## What `ToN/math/Limits.lean` Proves

Built directly on `import Kernel.Rules`, `import ToN.Math.Halting`, `import ToN.Math.E`, `import ToN.Math.Numbers`, and `import ToN.Math.Infinity` (`namespace ToN.Math.Limits`, zero proof placeholders, zero external libraries):

1. **Sequence Limits, Microscope (`LimAt` / `LimAtRight`) & Telescope (`LimAtInf`):**
   * `SeqTendsTo` & `QSeqTendsTo`: `seqTendsTo_iff_cauchyEq`, `seqTendsTo_unique`, `qSeqTendsTo_unique`, `seqTendsTo_isCauchy`, `qSeqTendsTo_isQCauchy`, algebraic laws (`const`, `add`, `neg`, `sub`, `mul`), `seqTendsTo_squeeze`, and `inv_nat_tendsTo_zero` ($1/(n+1) \to 0$).
   * `LimAt`, `LimAtRight`, `LimAtInf`: uniqueness (`limAt_unique`, `limAtRight_unique`, `limAtInf_unique`), algebraic laws (`const`, `id`, `add`, `mul`, `congr`), `limAtInf_inv_zero` ($1/x \to 0$), and removable $0/0$ resolution `limAt_removable_hole` (`(x² - 1)/(x - 1) → 2` at `1`).
2. **Exact Microscope $\leftrightarrow$ Telescope Mirror Symmetry & Failure Modes:**
   * `microscope_telescope_duality` (`LimAtInf f L ↔ LimAtRight (fun h => f (1 / h)) 0 L`) and `telescope_microscope_duality`, proved cleanly via `ToN.Math.Infinity.recip_strict_anti` and `recip_involution`.
   * Geometric unit-circle mirror: `stereo_zero_eq_one` (`0 ↦ +1`), `stereo_one_eq_i` (`1 ↦ i`), and `stereo_inv_reflect` (`t ↦ 1/t` reflects `w ↦ -w`).
   * Exact mirror failure modes: `altSign_no_limit` (`(-1)^n`), `id_no_limAtInf` $\leftrightarrow$ `inv_no_limAtRight_zero` (2-line mirror proof!), and `osc_no_limAtInf` (`oscOut`) $\leftrightarrow$ `osc_no_limAtRight_zero` (`oscOut (1/h)`, 2-line mirror proof!).
3. **Local Microscope = Exact Algebra ($\varepsilon^2 = 0$, Dual Quaternions) $\leftrightarrow$ Limit Derivatives:**
   * `DualRat` & `DualQ`: `drEps_sq_zero`, `dEps_sq_zero`, `dMul_assoc`, `dMul_leibniz`, **`dualQ_unit_norm_iff_tangent`** ($d\text{Norm}^2\langle a, b\rangle = 1 \iff \|a\|^2 = 1 \wedge \langle a, b\rangle = 0$), and `dualQ_unit_at_one_pure_im` ($b.w = 0$ at $a = 1$).
   * **Lawvere's 4-Line SDG Wall:** `KockLawvereRing`, **`sdg_forbids_bool_snap`** (0 axioms!), and **`sdg_classical_impossibility`** (showing why classical `Bool`-excluded-middle forces $\varepsilon$–$\delta$ limits).
   * **Exact Dual = Limit Equivalence on ALL Polynomials:** `HasDerivAt` (`unique`, `const`, `id`, `add`, `limAt_zero_of_hasDerivAt`, limit Leibniz rule `hasDerivAt_mul`, `hasDerivAt_pow`), Horner polynomial evaluators `evalPoly` / `evalPolyDual` / `derivPoly`, proving **`dual_poly_eq_derivPoly`**, **`limit_poly_eq_derivPoly`**, and **`dual_eq_limit_deriv_poly`**.
   * **Bridge to `ToN.Math.E`'s `qExp`:** `dExp_eps_step` (`dExp ⟨0, Ω⟩ N = ⟨1, Ω⟩` for every $N \ge 1$) and `dExp_flow_velocity` (multiplying `qExp(t·Ω, N)` by `1 + ε·Ω` recovers exact tangent velocity `qExp(t·Ω, N) · Ω`).
4. **Unified with `Kernel.Rules` (`limitsRuleSystem`):**
   * Combines finitary algebraic polynomial zoom (`.polyAlgZoom`), infinitary sequence-limit convergence (`.observeSeqBound`, `.seqLimitOmega`), and Microscope $\leftrightarrow$ Telescope mirror flip (`.observeLimInf`, `.mirrorFlip`) inside ONE `Kernel.Rules.RuleSystem`.
   * Proves soundness (`limitsRuleSystem_sound`), universal polynomial/sequence/mirror derivability, and strict independence of both the infinitary limit rule (`limitsRuleSystem_infinitary_independent`) and the mirror flip rule (`limitsRuleSystem_mirror_independent`).

---

## Honest Boundaries

* **Classical Dual Numbers vs. Full Synthetic Differential Geometry (`sdg_forbids_bool_snap`):** `DualRat` and `DualQ` live cleanly inside classical Lean as explicit quotient rings $\mathbb{Q}[\varepsilon]/(\varepsilon^2)$ and $\mathbb{H}[\varepsilon]/(\varepsilon^2)$ for algebraic/analytic expressions (polynomials, `dExp`), whereas a global `KockLawvereRing` asserting microlinearity for *every* set-theoretic function `D → R` is constructively incompatible with any `Bool` zero-classifier (`sdg_forbids_bool_snap`) and classically impossible (`sdg_classical_impossibility`).
* **Total Rational Division vs. Punctured Limits (`limAt_removable_hole`):** in Lean's total `Rat` division, `(1 * 1 - 1) / (1 - 1) = 0 / 0 = 0`, whereas the punctured microscope limit `LimAt` ignores `x = 1` and recovers `2`. Puncturing the domain (`0 < ratAbs (x - a)`) is precisely what prevents total-division artifacts from distorting local continuity.
