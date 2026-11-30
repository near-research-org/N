# `kernel/` — The Unified Core Foundation of N

`kernel/` is the **ONE** unified foundation for both mathematics and physics in **N**: pure Lean 4.34.1 core, `set_option autoImplicit false`, zero Mathlib, zero `sorry`, zero custom axioms, zero unused leaves, and a strict bottom-to-top DAG (`kernel/` **never** imports `tests/`, `NCore`, or external packages).

Rather than treating classical foundational warts — arbitrary axioms, undecidability / the halting problem, the mystery of $e$, the arbitrary static ladder of number systems, Cantor's zoo of infinities, opaque $\varepsilon$–$\delta$ limit rituals, disconnected calculus/vector-algebra rules, and ad-hoc spin-torque / PDE laws — as opaque limitations, each pillar in `kernel/` builds cleanly on its predecessors to dissolve them from first principles.

> **Architectural discipline (Zero Unused Leaves):** Every module in `kernel/` is part of one strict chain imported by downstream layers. `Godel` (first-order arithmetic with the $\omega$-rule) was moved to [`tests/faq/Godel.{lean,md}`](../tests/faq/Godel.md) as the first pure-mathematics FAQ stress-test, leaving `kernel/` with 8 strictly-chained core pillars (**454 audited `#print axioms` theorems**).

---

## The 8 Chained Core Pillars (+ Reserved Slot)

| # | Lean Module | Companion Doc | Audited Theorems | Core Idea |
|---|---|---|---:|---|
| **1** | [`Axioms.lean`](./Axioms.lean) (`Kernel.Axioms`) | [`Axioms.md`](./Axioms.md) | 17 | **Axioms dissolve into inference rules.** Every axiom (and schema) is a 0-premise rule inside one `RuleSystem` — with a strict Lewis Carroll asymmetry proving proper rules cannot dissolve back into axioms. |
| **2** | [`Halting.lean`](./Halting.lean) (`Kernel.Halting`) | [`Halting.md`](./Halting.md) | 42 | **Antidote to Halting / Undecidability.** Discrete `Bool` snapping causes Lawvere's contradiction; continuous relational truth derived from the full quaternion product $a \cdot \bar{b}$ turns undecidable self-reference into exact $90^\circ$ orthogonality ($1/2$, pure imaginary unit torque). |
| **3** | [`E.lean`](./E.lean) (`Kernel.E`) | [`E.md`](./E.md) | 21 | **What $e$ fundamentally is.** Not "compound growth" — **$e$ is `1` in logarithmic coordinates**, i.e., the unique unit-rate continuous motion map `qExp Ω = ∑ Ω^k / k!` on $\mathbb{H}$ (scaling along $\mathbb{R}$, pure norm-`1` circle with zero explosion along any imaginary axis $\hat{\omega} \in S^2$). |
| **4** | [`Numbers.lean`](./Numbers.lean) (`Kernel.Numbers`) | [`Numbers.md`](./Numbers.md) | 49 | **Numbers dissolve into composable actions & flow snapshots.** Associative action composition (`Action α := α → α`) separates self-closing actions ($\mathbb{R} \subset \mathbb{C} \subset \mathbb{H}$, Frobenius ceiling, redundant composition rule) from non-collapsing norm-preserving Clifford chains ($\mathbb{O} \to \operatorname{Cl}(0,6)$, independent chain rule) and total collapse at $\mathbb{S}$ (zero divisors shatter norm and alternativity). |
| **5** | [`Infinity.lean`](./Infinity.lean) (`Kernel.Infinity`) | [`Infinity.md`](./Infinity.md) | 53 | **Infinity splits into outward stepping ($\aleph_0$) vs. inward zoom ($2^{\aleph_0}$), and continuity collapses Cantor's higher tower.** The entire discrete skeleton ($\mathbb{Z}, \mathbb{Q}, \text{QuatQ}, \text{List }\mathbb{Z}$) fits in $\aleph_0$; endless zoom creates the uncountable continuum $2^{\aleph_0}$; staying continuous collapses $|C(\mathbb{R},\mathbb{R})|$ and $|C(\mathbb{H},\mathbb{H})|$ back down to $2^{\aleph_0}$; and stereographic projection wraps $\mathbb{Q}$ onto the unit circle with `-1` as the single horizon at $\infty$. |
| **6** | [`Limits.lean`](./Limits.lean) (`Kernel.Limits`) | [`Limits.md`](./Limits.md) | 56 | **Limits are sliding one scale knob — Microscope ($h \to 0$) $\leftrightarrow$ Telescope ($x \to \infty$).** Reciprocal inversion $x \mapsto 1/x$ mirrors Microscope $\leftrightarrow$ Telescope identically (reflecting the stereographic circle across $w = 0$); local zoom equals exact limit-free Dual Quaternion algebra ($\varepsilon^2 = 0$, unit norm $\iff$ tangent orthogonality); Lawvere's 4-line SDG wall proves `Bool` snapping is why classical $\mathbb{R}$ needed $\varepsilon$–$\delta$ limits; and algebraic zoom equals limit derivatives identically on every polynomial. |
| **7** | [`Calculus.lean`](./Calculus.lean) (`Kernel.Calculus`) | [`Calculus.md`](./Calculus.md) | 133 | **Static operations dissolve into continuous function operators — with a strict asymmetry proving Calculus (`S_h`, `D`, `∫`) and 3D Spin Torque (`[ω, ·]`) live one level up.** Static ops lift faithfully iff continuous (`threshold` snapping and `1/x` at `0` break continuity); `S_h`, `D`, and `∫` provably cannot collapse back to pointwise/snapshot-local ops; `S_h = exp(hD)` on every polynomial; `[D, X] = Id`; telescoping drives constructive FTC and the 4-line zero-velocity conservation law; and 3D spin torque `[ω, v] = 2(ω × v)` is the zero-limit `DualQ` rotation generator obeying the exact same Leibniz rule as `D` under the 2:1 `S³ → SO(3)` double cover. |
| **8** | [`Spin.lean`](./Spin.lean) (`Kernel.Spin`) | [`Spin.md`](./Spin.md) | 83 | **Conservation laws force 3D spin torque (`3 - 2 = 1`) and open the first door into PDEs (`∇² = -Δ`).** Two conservation laws freeze 2D motion (`2 - 2 = 0`) yet force unique 3D spin torque `[H, s] = 2(H × s)` in $\operatorname{Im}\mathbb{H}$; symmetrically coupled $N$-spin dynamics satisfies all three exact Noether conservation laws (individual sphere, total spin, total energy) with an exact LLG dissipation split (`dE/dt = -α ∑ ‖H_i × s_i‖²`); resolves `N/FTN.lean`'s 4D mystery (`r = 1` grows `‖Q‖²` as phase-locking while `r = i` conserves at `N = 2` and breaks at `N = 3`); proves the discrete 1D spin-chain microscope limit converges to the nonlinear **Landau–Lifshitz PDE** (`S'' × S`); and proves Hamilton's 3D Nabla **`∇² = -Δ`** on all 3D polynomial quaternion fields (yielding `div(curl F) = 0`, `curl(grad φ) = 0`, and `div(grad φ) = Δ φ`). |
| *9 (Reserved)* | *`Force.lean` (`Kernel.Force`)* | *(Next milestone)* | — | **Reserved next kernel slot.** Will enter `kernel/` **only** when one clean first-principles dynamical law pays down multiple entries in the [Technical Debt Ledger](../README.md#technical-debt-ledger) simultaneously (finite-speed-$c$ wave/radiation `(∂_t + I∇)` + Heaviside contraction + static `Δ(1/r)=0`, detector lockup, and Spin-2/Darwin/`Λ` coupling). |

---

## Strict Dependency DAG

```
Kernel.Axioms
 └── Kernel.Halting
      └── Kernel.E
           └── Kernel.Numbers
                └── Kernel.Infinity
                     └── Kernel.Limits
                          └── Kernel.Calculus
                               └── Kernel.Spin
                                    ├── [reserved: Kernel.Force]
                                    ├── tests/faq/{Godel,Space,Spooky,Redshift,Slit,Gravity}.lean
                                    └── src/NCore.lean  (Bend 2 ↔ Lean 4 compiler runtime)
```

* **Zero upward imports:** Enforced automatically by [`scripts/verify.sh`](../scripts/verify.sh) — no file in `kernel/` may import `FAQ`, `NCore`, or `Mathlib`, and zero `sorry` or custom `axiom` declarations are permitted.
* **Legacy compatibility:** [`N/FTN.lean`](../N/FTN.lean) and [`flake.nix`](../flake.nix) remain untouched.
