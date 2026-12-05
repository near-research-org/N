# N: Proof of the Mathematical Quasi-Theory of Everything

[![Verify FTN (Nix + Zero-Axiom Lean 4)](https://github.com/near-research-org/N/actions/workflows/verify-ftn.yml/badge.svg)](https://github.com/near-research-org/N/actions/workflows/verify-ftn.yml)

Technical paper: [PAPER.pdf](./PAPER.pdf) | [PAPER.md](./PAPER.md)

This repository contains a machine-checked proof of the Mathematical Quasi-Theory of Everything, internally called the Fundamental Theorem of N (`FTN`). The proof is verified natively by `nc` and exported to standalone `prelude` Lean 4.34.1 with zero axioms.

1. The N compiler (`nc`) is a self-hosted compiler and prover written in N (`nc/src/`). Bootstrapping reaches a bit-for-bit C17 fixed point within a checkout (`stage1.c == stage2.c == stage3.c`; SHA-256 `c1fa9b9f4646fce48c4211245f7f347a3d1e1afe33082730af3bacff18b66df5` in the canonical checkout path, since the generated C embeds the checkout's runtime-header path). `nc` checks all 256 proved declarations (222 theorems and polynomial claims plus 34 explicit cross-stage reflection bindings) and 24 expected diagnostic probes in [nc/ftn/FTN.n](./nc/ftn/FTN.n) (1,306 lines across 4 FTN modules plus 115 lines in [nc/lib/categories.n](./nc/lib/categories.n)) with zero unexpected failures.
2. Standalone Lean 4.34.1 independently checks the exported [nc/lean_out/FTN.lean](./nc/lean_out/FTN.lean) (8,834 lines), which opens with `prelude` on line 1. The file defines its own standard inductive types (`PUnit`, `Empty`, `Eq`, `Bool`, `PNat`, `NNat`, `PSigma`, `PSum`, `QRat`) with zero `import` statements, zero `Init`, zero Mathlib, zero `axiom` declarations, zero `sorry`, and zero stubs. Lean checks it in about 12s, and `#print axioms` reports `does not depend on any axioms` (no `propext`, `Quot.sound`, or `Classical.choice`) for all 256 exported declarations.

## What FTN proves

The proof is split across [nc/ftn/FTN.n](./nc/ftn/FTN.n), three imported FTN modules ([01_logic_topos_forcing.n](./nc/ftn/01_logic_topos_forcing.n), [02_omega_woodin_continuum.n](./nc/ftn/02_omega_woodin_continuum.n), [03_continuum_spine_and_universes.n](./nc/ftn/03_continuum_spine_and_universes.n)), and the algebra library [nc/lib/categories.n](./nc/lib/categories.n).

`FTN` formalizes polarized Chu spaces over `Empty` with definitional carrier involution (`cperp(cperp(X))`), double-negated excluded middle (`~~(P + ~P)`), and `~(~P x ~~P)`. It formalizes Lawvere's fixed-point theorem, Cantor's theorem, Russell's naive-comprehension refutation, canonical isomorphism uniqueness for terminal objects in a small category, initial types, and the natural numbers object (`NNO`, with Lambek's pointwise isomorphism `1 + Nat ~= Nat`), pullbacks, a Boolean classifier and propext-free type-family comprehension (`Omega = U(0)`), the full and faithful contravariant Yoneda embedding (`C^op -> [C, U(0)]`), equivalence of sound semantically complete internal truth predicates on `U(0)`, double-negation forcing on the 3-element splitting poset, forcing and constant-predicate laws over the infinite binary-prefix preorder `2^{<omega}`, fresh-coordinate support escape in the synchronized-prefix multi-index preorder `Nat x (I -> Nat -> Bool)`, the proof that a perfect-set dichotomy for all predicates implies excluded middle and fails to be uniformly forced at every finite prefix, and splitting-oracle uncountability of binary-tree branches.

The bidirectional Martin-Lof type theory kernel checks a cumulative universe tower `U(0) : U(1) : U(2) : U(3) : U(4)` across stages 0 to 4 with strict `s < t` checks on explicit cross-stage `reflect` declarations. At stage 4 it proves the internal base-stage refutations `Not(Unit -> Empty)` and `Not(Unit -> Eq(Bool, btrue, bfalse))` (internal inhabitation refutations, not a Godelian metatheoretic consistency proof), while native `nc` probes confirm that Girard self-typing (`U(k) : U(k)`) and same-stage `reflect` commands are rejected.

On the rational algebraic side (certified over `Q`, extending to `R` by polynomial identity and SOS nonnegativity), the two-sided 4D Hamilton-quaternion pinch (`16D -> 8D -> 4D <- 2D`) shows that 2D complex multiplication kills 3-step order dependence, 8D octonions break associativity on the exhibited triple (`norm_sq(ocL) + norm_sq(ocR) == 4 * norm_sq(r8)`), and 16D sedenions break squared-norm multiplicativity (`sed_norm_diff == -4`). For nondegenerate nonnegative diagonal quadratic forms in the Hamilton basis (`g0` invertible), preserving squared-norm multiplicativity on the five basis products leaves zero continuous deformation freedom (`g0 = g1 = g2 = g3 = 1`, with `FTN.lean` certifying `g0 = 1`, `(g_m - 1)(g_m + 1) = 0`, and `g_m + 1 >= 1`).

For the 4D quaternion field `F(q) = -gamma*q + omega*q` with `omega` pure, `FTN` certifies the exact polynomial Lyapunov identity `2<q, F(q)> = -2*gamma*||q||^2`. Contraction at the chosen rational rate `gamma = 4/3` is certified by exact rational sum-of-squares, left multiplication by pure `omega` is tangent to every sphere `||q||^2 = const` (`dot_rot == 0`), and the separate anti-damped field `+(4/3)*q + omega*q` has nonnegative drift (`-dV_rev >= 0` fails at `q = 1`). Auxiliary polynomial blocks verify the radial Hopf normal-form dissipation (`4*r^2*(r^2 - mu)^2 >= 0`), the linear hyperbolic saddle (`dV_sad = 2*(y^2 - x^2)`), exact discrete Dirichlet-energy spectral gaps on `K4` (gap 4) and `Q3` (gap 2), algebraic fusion thresholds for the designated `T7/T5` rational input pair, and RVW-inspired scalar inequalities at `q = 163`.

## Scope

Paper 1 (`FTN`, [nc/ftn/FTN.n](./nc/ftn/FTN.n)) is strictly pure constructive mathematics and makes zero physics claims. The separate work-in-progress empirical physics program (Near's Hypothesis, developed in [nc/toe/rungs/](./nc/toe/rungs/) and [nc/toe/ToE.n](./nc/toe/ToE.n), and tracked in [NEARS_HYPOTHESIS.md](./NEARS_HYPOTHESIS.md)) builds explicit Standard Model representation and algebraic modules on top of `FTN.n` using standard Lorentz, Dirac, and matrix algebra, while marking all un-derived continuous Standard Model parameters, continuum Yang-Mills existence and mass gap, proton mass, and gravity as open.

## Reproduce the proof

### Unified N1 MCP plugin (`plugins/n1/`)

N1 (backed by the single canonical N compiler `nc`) is exposed exclusively through the unified MCP plugin in [plugins/n1/](./plugins/n1/plugin.json) (discovered automatically via [.agents/plugins.json](./.agents/plugins.json)). There is no standalone N CLI and `.n` files are edited exclusively through the compile-gated `n1` MCP tool, which provides a HyperTUI-style chalkboard workspace, universe-stratified proof verification (`@ U₀..Uₖ`), observation quarantine (`obs` / `matches`), and Universal IO (`[Ram, Disk, Sys, In, Out, Clock]` with Disk `fsync`-before-`commit` typestate).

Run the MCP server or full CI verification pipeline via Nix (or `./nc/verify_ftn.sh` directly in CI):

```bash
nix run .#n1-mcp
nix run .#verify-ftn
```

To enter the pinned development shell with `n1-mcp`, Lean 4.34.1, and build tools:

```bash
nix develop
```

### AWS NixOS EC2 (controller checkout)

From a controller checkout with the configured `lean-aws` runner:

```bash
nix develop --command lean-aws up --yes && nix develop --command lean-aws sync && nix develop --command lean-aws verify-ftn && nix develop --command lean-aws down --yes
```

### GitHub Actions CI

`.github/workflows/verify-ftn.yml` runs the Nix build, `nc` fixed-point check, and Lean 4.34.1 zero-axiom audit on pushes to `main`, pull requests, and manual dispatch.

## Repository map

| Path | Role |
| :--- | :--- |
| [PAPER.pdf](./PAPER.pdf), [PAPER.md](./PAPER.md) | Technical paper presenting the Mathematical Quasi-Theory of Everything (`FTN`). |
| [nc/ftn/FTN.n](./nc/ftn/FTN.n) | Main `FTN` entry point (imports `01..03` and `nc/lib/categories.n`; 1,306 + 115 lines, 256 proved declarations, 24 probes). |
| [nc/lean_out/FTN.lean](./nc/lean_out/FTN.lean) | Standalone `prelude` Lean 4.34.1 proof of all 256 exported `FTN` declarations with zero axioms (8,834 lines). |
| [plugins/n1/](./plugins/n1/plugin.json), [.agents/plugins.json](./.agents/plugins.json) | Unified N1 MCP plugin (`n1` chalkboard & Universal IO tool, `PreToolUse` MCP-only guard hook, rules, and skill). |
| [nc/src/](./nc/src/) | Self-hosted 8-module `nc` compiler, exact SOS/ideal verifier, numerical witness search, MLTT kernel, and Lean 4 exporter (`01..08`). |
| [nc/verify_ftn.sh](./nc/verify_ftn.sh) | One-command verification script for `nc` bootstrap, `FTN.n`, and zero-axiom `FTN.lean`. |
| [nc/README.md](./nc/README.md) | Developer guide for `nc`, `nc/ftn/`, `nc/lean_out/`, and `nc/toe/`. |
| [nc/toe/rungs/](./nc/toe/rungs/), [nc/toe/ToE.n](./nc/toe/ToE.n), [NEARS_HYPOTHESIS.md](./NEARS_HYPOTHESIS.md) | Separate work-in-progress empirical physics program (isolated rungs importing `FTN.n`, aggregate audit suite `ToE.n`, and open boundaries for Near's Hypothesis). |
| [flake.nix](./flake.nix), `.github/workflows/verify-ftn.yml` | Reproducible Nix flake, AWS NixOS runner (`lean-aws`), and CI workflow. |
| [LICENSE](./LICENSE) | MIT License. |

## License

MIT. See [LICENSE](./LICENSE).
