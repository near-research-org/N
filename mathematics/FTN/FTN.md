# FTN — Foundations of N

`mathematics/FTN/` is the core foundational library of **N**. All non-foundational work (`physics/ToE/`, `N/`, `mathematics/`, `physics/`, or downstream learning/AI modules) imports from `FTN`.

Rather than treating classical foundational warts — arbitrary axioms, Gödel incompleteness, undecidability / the halting problem, the mystery of $e$, the arbitrary static ladder of number systems, Cantor's zoo of infinities, opaque $\varepsilon$–$\delta$ limit rituals, disconnected calculus/vector-algebra rules, and ad-hoc spin-torque / PDE laws — as opaque limitations, each module in `mathematics/FTN/` builds one unified, zero-`sorry`, zero-Mathlib Lean 4 framework that explains *why* they happen and dissolves them from first principles.

---

## The Core Modules

| Pillar | Lean Module | Companion Doc | Core Idea |
|---|---|---|---|
| **1. Axioms** | `mathematics/FTN/Axioms.lean` | [`Axioms.md`](./Axioms.md) | **Axioms dissolve into inference rules.** Every axiom (and schema) is a 0-premise rule inside one `RuleSystem` — with a strict Lewis Carroll asymmetry proving proper rules cannot dissolve back into axioms. |
| **2. Gödel** | `mathematics/FTN/Godel.lean` | [`Godel.md`](./Godel.md) | **Antidote to Gödel.** First-order arithmetic inside `FTN.Axioms.RuleSystem` is sound, consistent, and *exact-complete* once the infinitary $\omega$-rule is admitted — and strictly incomplete without it. |
| **3. Halting** | `mathematics/FTN/Halting.lean` | [`Halting.md`](./Halting.md) | **Antidote to Halting / Undecidability.** Discrete `Bool` snapping causes Lawvere's contradiction; continuous relational truth derived from the full quaternion product $a \cdot \bar{b}$ turns undecidable self-reference into exact $90^\circ$ orthogonality ($1/2$, pure imaginary unit torque). |
| **4. E** | `mathematics/FTN/E.lean` | [`E.md`](./E.md) | **What $e$ fundamentally is.** Not "compound growth" — **$e$ is `1` in logarithmic coordinates**, i.e., the unique unit-rate continuous motion map `qExp Ω = ∑ Ω^k / k!` on $\mathbb{H}$ (scaling along $\mathbb{R}$, pure norm-`1` circle with zero explosion along any imaginary axis $\hat{\omega} \in S^2$). |
| **5. Numbers** | `mathematics/FTN/Numbers.lean` | [`Numbers.md`](./Numbers.md) | **Numbers dissolve into composable actions & flow snapshots.** Associative action composition (`Action α := α → α`) separates self-closing actions ($\mathbb{R} \subset \mathbb{C} \subset \mathbb{H}$, Frobenius ceiling, redundant composition rule) from non-collapsing norm-preserving Clifford chains ($\mathbb{O} \to \operatorname{Cl}(0,6)$, independent chain rule) and total collapse at $\mathbb{S}$ (zero divisors shatter norm and alternativity). |
| **6. Infinity** | `mathematics/FTN/Infinity.lean` | [`Infinity.md`](./Infinity.md) | **Infinity splits into outward stepping ($\aleph_0$) vs. inward zoom ($2^{\aleph_0}$), and continuity collapses Cantor's higher tower.** The entire discrete skeleton ($\mathbb{Z}, \mathbb{Q}, \text{QuatQ}, \text{List }\mathbb{Z}$) fits in $\aleph_0$; endless zoom creates the uncountable continuum $2^{\aleph_0}$; staying continuous collapses $|C(\mathbb{R},\mathbb{R})|$ and $|C(\mathbb{H},\mathbb{H})|$ back down to $2^{\aleph_0}$; and stereographic projection wraps $\mathbb{Q}$ onto the unit circle with `-1` as the single horizon at $\infty$. |
| **7. Limits** | `mathematics/FTN/Limits.lean` | [`Limits.md`](./Limits.md) | **Limits are sliding one scale knob — Microscope ($h \to 0$) $\leftrightarrow$ Telescope ($x \to \infty$).** Reciprocal inversion $x \mapsto 1/x$ mirrors Microscope $\leftrightarrow$ Telescope identically (reflecting the stereographic circle across $w = 0$); local zoom equals exact limit-free Dual Quaternion algebra ($\varepsilon^2 = 0$, unit norm $\iff$ tangent orthogonality); Lawvere's 4-line SDG wall proves `Bool` snapping is why classical $\mathbb{R}$ needed $\varepsilon$–$\delta$ limits; and algebraic zoom equals limit derivatives identically on every polynomial. |
| **8. Calculus** | `mathematics/FTN/Calculus.lean` | [`Calculus.md`](./Calculus.md) | **Static operations dissolve into continuous function operators — with a strict asymmetry proving Calculus (`S_h`, `D`, `∫`) and 3D Spin Torque (`[ω, ·]`) live one level up.** Static ops lift faithfully iff continuous (`threshold` snapping and `1/x` at `0` break continuity); `S_h`, `D`, and `∫` provably cannot collapse back to pointwise/snapshot-local ops; `S_h = exp(hD)` on every polynomial; `[D, X] = Id`; telescoping drives constructive FTC and the 4-line zero-velocity conservation law; and 3D spin torque `[ω, v] = 2(ω × v)` is the zero-limit `DualQ` rotation generator obeying the exact same Leibniz rule as `D` under the 2:1 `S³ → SO(3)` double cover. |
| **9. Spin** | `mathematics/FTN/Spin.lean` | [`Spin.md`](./Spin.md) | **Conservation laws force 3D spin torque (`3 - 2 = 1`) and open the first door into PDEs (`∇² = -Δ`).** Two conservation laws freeze 2D motion (`2 - 2 = 0`) yet force unique 3D spin torque `[H, s] = 2(H × s)` in $\operatorname{Im}\mathbb{H}$; symmetrically coupled $N$-spin dynamics satisfies all three exact Noether conservation laws (individual sphere, total spin, total energy) with an exact LLG dissipation split (`dE/dt = -α ∑ ‖H_i × s_i‖²`); resolves `N/FTN.lean`'s 4D mystery (`r = 1` grows `‖Q‖²` as phase-locking while `r = i` conserves at `N = 2` and breaks at `N = 3`); proves the discrete 1D spin-chain microscope limit converges to the nonlinear **Landau–Lifshitz PDE** (`S'' × S`); and proves Hamilton's 3D Nabla **`∇² = -Δ`** on all 3D polynomial quaternion fields (yielding `div(curl F) = 0`, `curl(grad φ) = 0`, and `div(grad φ) = Δ φ` as immediate corollaries). |

---

## Dependency Graph & Architectural Boundary

```
FTN.Axioms
 ├── FTN.Godel
 └── FTN.Halting
      └── FTN.E
           └── FTN.Numbers
                └── FTN.Infinity
                     └── FTN.Limits
                          └── FTN.Calculus
                               └── FTN.Spin
                                    └── physics/ToE/Space.lean  (downstream proof-first physics)
```

* **Core (`mathematics/FTN/`):** Pure mathematical foundations only — Lean 4.34.1 core, `set_option autoImplicit false`, zero `sorry`, zero custom axioms, zero external dependencies. Every module builds directly on `FTN.Axioms.RuleSystem` and imports earlier pillars without duplication.
* **Downstream (`physics/ToE/`, `N/`, `mathematics/`, etc.):** Applied theories and language tooling import `FTN.*`. For example, [`physics/ToE/Space.lean`](../../physics/ToE/Space.lean) (ToE Pillar 1, with empirical suite [`Space.py`](../../physics/ToE/Space.py) and companion doc [`Space.md`](../../physics/ToE/Space.md)) imports `FTN.Axioms`, `FTN.Halting`, `FTN.E`, `FTN.Calculus`, and `FTN.Spin` to formalize flat 3D $SE(3)$ space, Michelson–Morley / Kennedy–Thorndike disproofs and resolutions, and the exact Lorentz–Bell equivalence to 3+1D Minkowski `BiQuatQ` spacetime without bloating the core math foundation.
* **Legacy compatibility:** `N/FTN.lean` remains untouched while the new `mathematics/FTN/` stack is finalized.
