# N: Proof of the Mathematical Quasi-Theory of Everything

[![Verify FTN (Nix + Zero-Axiom Lean 4)](https://github.com/near-research-org/N/actions/workflows/verify-ftn.yml/badge.svg)](https://github.com/near-research-org/N/actions/workflows/verify-ftn.yml)

Technical paper (Version 2, Four-Pillar FTN): [PAPER_v2.pdf](./PAPER_v2.pdf) | [PAPER_v2.md](./PAPER_v2.md) (Version 1: [PAPER.pdf](./PAPER.pdf) | [PAPER.md](./PAPER.md))

This repository contains a machine-checked proof of the Mathematical Quasi-Theory of Everything, internally called the Fundamental Theorem of N (`FTN`). The proof is verified natively by `nc` and exported to standalone `prelude` Lean 4.34.1 with zero axioms.

1. The N compiler (`nc`) is a self-hosted compiler and prover written in N (`nc/src/`). Bootstrapping reaches a bit-for-bit C17 fixed point within any checkout (`stage1.c == stage2.c == stage3.c`; SHA-256 `dd8d8ed92bf17a34ff8d603bea6b0668dbfb2765cf6f3b92f10d656fb2aa92bf` in the local verification checkout, since the generated C embeds the checkout's runtime-header path). `nc` checks all 302 proved declarations (260 theorems and polynomial claims, namely 178 `CertMLTT`, 49 `CertRefl`, 27 `CertSOS` and 6 `CertIdeal`, plus 42 explicit cross-stage reflection bindings) and 30 expected diagnostic probes (12 paradox, 7 Lob, 4 tear, 7 saddle) across Stages 0..7 in [nc/ftn/FTN.n](./nc/ftn/FTN.n) (1,585 lines across 5 FTN modules: `FTN.n` 235, `01` 394, `02` 481, `03` 200, `04` 275; plus 115 lines in [nc/lib/categories.n](./nc/lib/categories.n)) with zero unexpected failures (`KERNEL SUMMARY: 302 proved, 30 CAD tear/saddle/Lob probes verified, 0 unexpected failures.`).
2. Standalone Lean 4.34.1 independently checks the exported [nc/lean_out/FTN.lean](./nc/lean_out/FTN.lean) (9,553 lines), which opens with `prelude` on line 1. The file defines its own standard inductive types (`PUnit`, `PProd`, `Empty`, `Eq`, `Bool`, `PNat`, `PSigma`, `PSum`, `QRat`) and NMLTT bootstrap types (`NEmpty`, `NUnit`, `NBool`, `NNat`, `NSum`, `NSig`, `NEq`, `NStaged`) with zero `import` statements, zero `Init`, zero Mathlib, zero `axiom` declarations, zero `sorry`, and zero stubs. Lean checks it in under a minute, and `#print axioms` reports `does not depend on any axioms` (no `propext`, `Quot.sound`, or `Classical.choice`) for all 302 exported declarations, including the universe-polymorphic declarations of the constructive ceiling. The closed development stays within `Type 0` through `Type 5`; certificate tags `NPropWitness.{_, 0}` live in `Type 0`.

## What FTN proves

The proof is split across [nc/ftn/FTN.n](./nc/ftn/FTN.n), four imported FTN modules ([01_logic_topos_forcing.n](./nc/ftn/01_logic_topos_forcing.n), [02_omega_woodin_continuum.n](./nc/ftn/02_omega_woodin_continuum.n), [03_continuum_spine_and_universes.n](./nc/ftn/03_continuum_spine_and_universes.n), [04_n_theory_ceiling.n](./nc/ftn/04_n_theory_ceiling.n)), and the algebra library [nc/lib/categories.n](./nc/lib/categories.n).

`FTN` formalizes polarized Chu spaces over `Empty` with definitional carrier involution (`cperp(cperp(X))`), double-negated excluded middle (`~~(P + ~P)`), and `~(~P x ~~P)`. It formalizes Lawvere's fixed-point theorem, Cantor's theorem, Russell's naive-comprehension refutation, canonical isomorphism uniqueness for terminal objects in a small category, initial types, and the natural numbers object (`NNO`, with Lambek's pointwise isomorphism `1 + Nat ~= Nat`), pullbacks, a Boolean classifier and propext-free type-family comprehension (`Omega = U(0)`), the full and faithful contravariant Yoneda embedding (`C^op -> [C, U(0)]`), equivalence of sound semantically complete internal truth predicates on `U(0)`, double-negation forcing on the 3-element splitting poset, forcing and constant-predicate laws over the infinite binary-prefix preorder `2^{<omega}`, fresh-coordinate support escape in the synchronized-prefix multi-index preorder `Nat x (I -> Nat -> Bool)`, the proof that a perfect-set dichotomy for all predicates implies excluded middle and fails to be uniformly forced at every finite prefix, and splitting-oracle uncountability of the branches of a decidable prefix predicate.

The bidirectional Martin-Lof type theory kernel checks a cumulative universe tower `U(0) : U(1) : U(2) : U(3) : U(4)` across stages 0 to 4, extended by the constructive ceiling to stages 5 to 7 and universe-polymorphic levels `U(u)`, with strict `s < t` checks on explicit cross-stage `reflect` declarations (certificate references `cad_prop`/`cad_wit` are checked at `s <= t`). At stage 4 it proves the internal base-stage refutations `Not(Unit -> Empty)` and `Not(Unit -> Eq(Bool, btrue, bfalse))` (internal inhabitation refutations, not a Godelian metatheoretic consistency proof), while native `nc` probes confirm that Girard self-typing (`U(k) : U(k)`) and same-stage `reflect` commands are rejected.

On the rational algebraic side (certified over `Q`, extending to `R` by polynomial identity and SOS nonnegativity), the two-sided 4D Hamilton-quaternion pinch (`16D -> 8D -> 4D <- 2D`) shows that 2D complex multiplication kills 3-step order dependence, 8D octonions break associativity on the exhibited triple (`norm_sq(ocL) + norm_sq(ocR) == 4 * norm_sq(r8)`), and 16D sedenions break squared-norm multiplicativity (`sed_norm_diff == -4`). For nondegenerate nonnegative diagonal quadratic forms in the Hamilton basis (`g0` invertible), preserving squared-norm multiplicativity on the five basis products leaves zero continuous deformation freedom (`g0 = g1 = g2 = g3 = 1`, with `FTN.lean` certifying `g0 = 1`, `(g_m - 1)(g_m + 1) = 0`, and `g_m + 1 >= 1`).

For the 4D quaternion field `F(q) = -gamma*q + omega*q` with `omega` pure, `FTN` certifies the exact polynomial Lyapunov identity `2<q, F(q)> = -2*gamma*||q||^2`. Contraction at the chosen rational rate `gamma = 4/3` is certified by exact rational sum-of-squares, left multiplication by pure `omega` is tangent to every sphere `||q||^2 = const` (`dot_rot == 0`), and the separate anti-damped field `+(4/3)*q + omega*q` has nonnegative drift (`-dV_rev >= 0` fails at `q = 1`). Auxiliary polynomial blocks verify the radial Hopf normal-form dissipation (`4*r^2*(r^2 - mu)^2 >= 0`), the linear hyperbolic saddle (`dV_sad = 2*(y^2 - x^2)`), exact discrete Dirichlet-energy spectral gaps on `K4` (gap 4) and `Q3` (gap 2), algebraic fusion thresholds for the designated `T7/T5` rational input pair, and RVW-inspired scalar inequalities at `q = 163`.

## The constructive ceiling (Stages 5..7)

[nc/ftn/04_n_theory_ceiling.n](./nc/ftn/04_n_theory_ceiling.n) proves three further stages above `FTN_Synthesis.ftn_theorem` (46 of the 302 declarations: 38 theorems and claims, 15 at Stage 5, 20 at Stage 6 and 3 at Stage 7, plus 8 reflections).

- **Stage 5, quaternionic algebraic ceiling (`FTN_HQ_Ceiling_Spine`, strictly 4D `HQ`).** Reflects `a4_shell_commutes` across 0 < 5 as `ftn_a4_shell_commutes`. The Hurwitz unit `omega_hq = (1/2) * quat(1, 1, 1, 1)` has `norm_sq(omega_hq) == 1` (`hq_24cell_unit`) and `omega_hq * omega_hq == omega_hq - 1` (`hq_24cell_integral`); the 1+3 Euclidean split `norm_sq(q) == hq_time(q) + hq_space(q)` and the signed form `hq_ds2(q) == norm_sq(q) - (1/2) * hq_compass_disc(q)` are bridged by the compass discriminant `hq_compass_disc(q) = 4 * norm_sq(q) - (2 * re(q))^2 == 4 * hq_space(q) >= 0`, which also equals `3 * (norm_sq(q) - compass_eig(q))` (`hq_compass_eig_bridge`); for pure `u, w` the squared commutator is `norm_sq(u * w - w * u) == hq_compass_disc(u * w)` (`hq_curv_eq_disc`); the degree-4 standard polynomial vanishes identically (`hq_s4_alt(a, b, c, d) == 0`, `hq_s4_amitsur_levitzki`), while non-commutativity and arity 3 have exact Lean-checked witnesses `norm_sq([i, j]) == 4` (`hq_comm_ij_nonzero`) and `re(hq_s3_alt(i, j, k)) == -6` (`hq_s3_ijk_exact`), alongside the `nc` tear probes; spin conjugation `hq_spin_act(a, b) = a * b * conj(a)` satisfies `hq_spin_act(hq_spin_act(a, b), hq_spin_act(a, c)) == norm_sq(a)^2 * hq_spin_act(a, hq_spin_act(b, c))` (left self-distributivity, exact on unit quaternions); the Hopf map `q i conj(q)` is invariant under the complex phase `q -> q z` up to `norm_sq(z)` (`hq_hopf_s1_fiber`); and the commutator-perturbed flow `dq = -(4/3) q + (u q - q u)` has the exact dissipation identity `dV == -(8/3) * norm_sq(q)` (`hq_lyap_exact`) and is an SOS-certified Lyapunov sink (`hq_lyap_contraction_sos`).
- **Stage 6, all-universe polarized N-algebra (`FTN_NTheory_Ceiling`).** `NAlg.{u} : U(u + 1)` is the full type of polarized Chu spaces at level `u`, equipped with the core operations `NTop`, `NBot`, `NDual`, `NTensor`, `NPlus`, `NId`, `NComp` and `NLift` (no claim is made that every object is generated from them). Universe-polymorphic in `u`: definitional carrier involution `NDual_involution.{u}`; exact `Sum`/`Pair` carriers of `NPlus` (`NPlus_carriers.{u}`); identities and composition `NId.{u}`, `NComp.{u}` with pointwise unit and associativity laws on forward and backward maps, all by `refl` (`NComp_unit_left.{u}`, `NComp_unit_right.{u}`, `NComp_assoc.{u}`); contravariant `NDualHom.{u}` and covariant `NLiftHom.{u}` on morphisms; strict elevator commutation `NLift(NDual(X)) = NDual(NLift(X))` by `refl` (`NLift_commutes_dual.{u}`; `NLift` multiplies both carriers by `U(u)`, so it does not preserve cardinality and needs no primitive `ULift`); and forward witness / backward refutation transport `NBuild.{u}` / `NKill.{u}`. Base level `u = 0`: `NDual_NTop_eq_NBot` (`Eq(NAlg.{0}, NDual(NTop), NBot)` by `refl`), the universal maps `NTop_terminal : NHom(X, NTop)` and `NBot_initial : NHom(NBot, X)`, the Markov-free Pi^0_1 boundary `unrefutable_u0_proves_pi01` (for decidable `f : Nat -> Bool`, no counterexample implies `f(n) = true` for all `n`), and the separations `N_generators_irreducible` (`NTop` is nonempty, `NBot` is not positive-only, and `N2 = NPlus(NTop, NTop)` is not a subsingleton on its positive carrier `Sum(Unit, Unit)`). It defines the constructive spectrum `N2`, `NOmega`, `NCont`, `NUniv.{u}` with positive carriers `1 + 1`, `Nat`, `Nat -> Bool`, `U(u)`. The Stage-6 core `ftn_ceiling_stage6_core` packages the certificate of `FTN_Synthesis.ftn_theorem` (reflected across 4 < 6), five Stage-5 certificates (reflected across 5 < 6), and the pinned third component `Sig(Uobj : NAlg.{1}) => Eq(U(1), NPos.{1}(Uobj), U(0))`, inhabited by `(NUniv.{0}, refl)`. `NPropLift` lifts `Prop` algebraic claims into `Type 0`, and `NPropWitness.{_, 0}` is a witness-indexed certificate tag in `Type 0`, so `Cert(D) : U(0)` holds literally in both `nc` and `FTN.lean`, and `ftn_theorem` is a type-checked dependency of the signature rather than projected data.
- **Stage 7, Constructive Ceiling Theorem (`FTN_Ceiling_Synthesis`).** Using local level-0 aliases (`Not0`, `NAlg0`, `NPos0`, `NNeg0`, `NClash0`, `NHom0`, `NTop0`, `NBot0`), `ftn_ceiling_theorem` packages the reflected Stage-6 core with `ftn_ceiling_consistent : Not(NHom(NTop, NBot))` and `ftn_ceiling_explosion : NHom(NBot, NTop)`. The refutation is internal to the type theory, not a Godelian metatheoretic consistency proof. Universe-polymorphic Girard probes (`N_girard_all_u.{u}`, `ftn_ceiling_girard_blocked.{u}`), the level probe `N_cannot_drop.{u}` (`NAlg.{u} : U(u)` is rejected), and the Stage-6/Stage-7 Lob probes (`N_lob_stage6`, `ftn_ceiling_lob_blocked`) are all blocked.

## Scope

Paper 1 (`FTN`, [nc/ftn/FTN.n](./nc/ftn/FTN.n)) is strictly pure constructive mathematics and makes zero physics claims. The separate work-in-progress empirical physics program (Near's Hypothesis, developed in [nc/toe/rungs/](./nc/toe/rungs/) and [nc/toe/ToE.n](./nc/toe/ToE.n), and tracked in [NEARS_HYPOTHESIS.md](./NEARS_HYPOTHESIS.md)) builds explicit Standard Model representation and algebraic modules on top of `FTN.n` using standard Lorentz, Dirac, and matrix algebra, while marking all un-derived continuous Standard Model parameters, continuum Yang-Mills existence and mass gap, proton mass, and gravity as open.

## Reproduce the proof

### Unified N1 MCP plugin (`plugins/n1/`)

N1 (backed by the single canonical N compiler `nc`) is exposed exclusively through the unified MCP plugin in [plugins/n1/](./plugins/n1/plugin.json) (discovered automatically via [.agents/plugins.json](./.agents/plugins.json)). There is no standalone N CLI and `.n` files are edited exclusively through the compile-gated `n1` MCP tool, which provides a HyperTUI-style chalkboard workspace, universe-stratified proof verification (`@ U₀..Uₖ`), observation quarantine (`obs` / `matches`), and Universal IO (`[Ram, Disk, Sys, In, Out, Clock]` with Disk `fsync`-before-`commit` typestate).

Run the MCP server via Nix:

```bash
nix run .#n1-mcp
```

To enter the pinned development shell with `n1-mcp`, Lean 4.34.1, and build tools:

```bash
nix develop
```

### AWS NixOS EC2 (controller checkout)

From a controller checkout with a running AWS NixOS builder, sync and run both Lean 4.34.1 audits and the N1 MCP integration test on the builder's RAM disk:

```bash
nix run .#lean-aws -- verify-all
```

For a single audit, run `nix run .#lean-aws -- sync` followed by `nix run .#lean-aws -- verify-ftn` or `nix run .#lean-aws -- verify-ftn-v2`.

### GitHub Actions CI

`.github/workflows/verify-ftn.yml` checks the three-stage `nc` bootstrap, kernel results, and byte-for-byte Lean exports for both FTN versions on pushes to `main` and pull requests. Manual dispatch also runs the Lean 4.34.1 zero-axiom audits.

## Repository map

| Path | Role |
| :--- | :--- |
| [PAPER.pdf](./PAPER.pdf), [PAPER.md](./PAPER.md) | Technical paper presenting the Mathematical Quasi-Theory of Everything (`FTN`). |
| [nc/ftn/FTN.n](./nc/ftn/FTN.n) | Main `FTN` entry point (imports `01..04` and `nc/lib/categories.n`; 1,585 + 115 lines, 302 proved declarations = 260 theorems/claims + 42 reflections, 30 probes, Stages 0..7). |
| [nc/lean_out/FTN.lean](./nc/lean_out/FTN.lean) | Standalone `prelude` Lean 4.34.1 proof of all 302 exported `FTN` declarations with zero axioms (9,553 lines). |
| [plugins/n1/](./plugins/n1/plugin.json), [.agents/plugins.json](./.agents/plugins.json) | Unified N1 MCP plugin (`n1` chalkboard & Universal IO tool, `PreToolUse` MCP-only guard hook, rules, and skill). |
| [nc/src/](./nc/src/) | Self-hosted 8-module `nc` compiler, exact SOS/ideal verifier, numerical witness search, MLTT kernel, and Lean 4 exporter (`01..08`). |
| [nc/verify_ftn.sh](./nc/verify_ftn.sh) | One-command verification script for `nc` bootstrap, `FTN.n`, and zero-axiom `FTN.lean`. |
| [nc/README.md](./nc/README.md) | Developer guide for `nc`, `nc/ftn/`, `nc/lean_out/`, and `nc/toe/`. |
| [nc/toe/rungs/](./nc/toe/rungs/), [nc/toe/ToE.n](./nc/toe/ToE.n), [NEARS_HYPOTHESIS.md](./NEARS_HYPOTHESIS.md) | Separate work-in-progress empirical physics program (isolated rungs importing `FTN.n`, aggregate audit suite `ToE.n`, and open boundaries for Near's Hypothesis). |
| [flake.nix](./flake.nix), `.github/workflows/verify-ftn.yml` | Reproducible Nix flake, AWS NixOS runner (`lean-aws`), and CI workflow. |
| [LICENSE](./LICENSE) | MIT License. |

## License

MIT. See [LICENSE](./LICENSE).
