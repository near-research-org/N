# `kernel/` — The Distilled Unified Core of N

`kernel/` is the **ONE** small, unified, interlocking core foundation for both mathematics and physics in **N**: pure Lean 4.34.1 core, `set_option autoImplicit false`, zero Mathlib, zero `sorry`, zero custom axioms, zero paradox essays, zero physics hacks, and a strict bottom-to-top DAG (`kernel/` **never** imports `FAQ.*`, `NCore`, or external packages).

> **Kernel Distillation Discipline:** Earlier, `kernel/` was a **14,397-line** archive mixing shared definitions with 8 full paradox essays. Distilling `kernel/` down to ONLY the genuinely shared, interlocking core shrank it by **69.3% (3.25× smaller)** to **4,426 lines** across 4 core modules + 1 umbrella (`132` audited `#print axioms` theorems), while EVERY "weird question" essay — including `Spin` moved into `tests/faq/physics/` — lives honestly in [`tests/faq/`](../tests/README.md) with **100% of all 737 original theorems preserved**.

---

## The 4 Interlocking Core Modules (+ Umbrella & Reserved Slot)

| # | Lean Module | Namespace | Lines | Audited Theorems | Core Contents |
|---|---|---|---:|---:|---|
| **1** | [`Rules.lean`](./Rules.lean) ([`Rules.md`](./Rules.md)) | `Kernel.Rules` | 568 | 17 | Universal inference-rule foundation (`Rule`, `IsFinitary`, `RuleSystem`, `Proof`, `Derives`, `omegaRule`, `archimedeanRule`, `Redundant`, `Independent`, `DerivableRule`), Hilbert-system dissolution, and the Lewis Carroll strict asymmetry. |
| **2** | [`Algebra.lean`](./Algebra.lean) | `Kernel.Algebra` | 1,472 | 49 | Exact `Rat` order/abs/Archimedean/dyadic/power algebra (`ratAbs`, `pow2Inv`, `ratPow`); composable `Action` & `iterAction`; Quaternions `QuatQ` ($\mathbb{H}$, `qCross`, **`qNorm2_qCross`** Lagrange identity, `qAgree`, `qSpinConj`, `qPow`); Dual Quaternions `DualQ`, `AffQ`, and $SE(3)$ `rigidFrame`; Split-Quaternions `SplitQuatQ`; and Biquaternions `BiQuatQ` ($\mathbb{C} \otimes \mathbb{H}$, exact 3+1D Minkowski interval `biQuat_minkowski_interval`). |
| **3** | [`Analysis.lean`](./Analysis.lean) | `Kernel.Analysis` | 1,995 | 53 | Finite sums (`sumFirst`, `qSumFirst`), factorials (`fact`), exponential series (`expSeries`, `qExpSeries`, `qExp`, `dExp`); Cauchy continuum (`IsCauchy`, `CauchyEq`, `QCauchy`, `QCauchyEq`); continuity, sequence/microscope limits (`SeqTendsTo`, `LimAt`, `Continuous`), derivatives (`HasDerivAt`, `HasUniformDeriv`), constructive Riemann integration & FTC (`ftc_of_uniform_deriv`, **`const_of_uniform_deriv_zero`**); 1D polynomials (`evalPoly`, `derivPoly`, `iterDerivPoly`, `limit_poly_eq_derivPoly`); and 3D multivariable polynomial quaternion fields & Hamilton's Nabla (`Mono3`, `Poly3`, `QField3`, `nabla`, **`nabla_sq_eq_neg_laplacian`** `∇² = -Δ`, `div_curl_zero`, `curl_grad_zero`, `laplacian_scalar_eq_div_grad`). |
| **4** | [`Conservation.lean`](./Conservation.lean) | `Kernel.Conservation` | 374 | 13 | Symmetrically coupled $N$-spin dynamics (`SymCoupling`, `localField`, `spinVel`, `totalEnergy`, `dTotalEnergy`), all three exact Noether conservation laws (`spinVel_conserves_selfEnergy`, `totalSpin_conserved`, `dTotalEnergy_spinVel_zero`), and continuous trajectory conservation (`QHasUniformDeriv`, `spin_traj_conserves_norm2` via `const_of_uniform_deriv_zero`). |
| — | [`Kernel.lean`](./Kernel.lean) | *(umbrella)* | 17 | 0 | Re-exports `Kernel.Rules`, `Kernel.Algebra`, `Kernel.Analysis`, and `Kernel.Conservation` via a single `import Kernel`. |
| *5 (Reserved)* | *`Force.lean`* | *`Kernel.Force`* | — | — | **Reserved next core slot.** Enters `kernel/` **only** when one clean first-principles dynamical law pays down multiple entries in the [Technical Debt Ledger](../README.md#technical-debt-ledger) at once (`(∂_t + I∇)` finite-speed-$c$ wave/radiation + Heaviside contraction + static `Δ(1/r)=0`, click lockup, and Spin-2/Darwin/`Λ`). |

**Distilled `kernel/` total:** **4,426 lines** · **132 audited `#print axioms` theorems** · **0 `sorry`** · **0 custom axioms** · **0 Mathlib**.

---

## Strict Bottom-to-Top DAG

```
Kernel.Rules (568 L)          Kernel.Algebra (1,472 L)
   │                             │
   │                             └──▶ Kernel.Analysis (1,995 L)
   │                                     │
   │                             ┌───────┘
   │                             ▼
   │                      Kernel.Conservation (374 L)
   │                             │
   └──────────────┬──────────────┘
                  ▼
            Kernel (17 L umbrella)
              ├── [reserved: Kernel.Force]
              ├── tests/faq/math/{Godel,Halting,E,Numbers,Infinity,Limits,Calculus}.lean
              ├── tests/faq/physics/{Spin,Space,Spooky,Redshift,Slit,Gravity}.lean
              ├── tests/faq/Congruence.lean  (compile-time 13-FAQ joint congruence check)
              └── src/NCore.lean             (Bend 2 ↔ Lean 4 compiler runtime)
```

* **Enforced automatically by [`scripts/verify.sh`](../scripts/verify.sh):** no file in `kernel/` may import `FAQ.*`, `NCore`, or `Mathlib`, and zero `sorry`, `admit`, or custom `axiom` declarations are permitted.
* **Legacy compatibility:** [`N/FTN.lean`](../N/FTN.lean), [`flake.nix`](../flake.nix), and [`flake.lock`](../flake.lock) remain untouched.
