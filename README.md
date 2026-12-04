# N: Proof of the Mathematical Quasi-Theory of Everything

[![Verify FTN (Nix + Zero-Axiom Lean 4)](https://github.com/near-research-org/N/actions/workflows/verify-ftn.yml/badge.svg)](https://github.com/near-research-org/N/actions/workflows/verify-ftn.yml)

Technical paper: [PAPER.pdf](./PAPER.pdf) | [PAPER.md](./PAPER.md)

This repository contains a machine-checked proof of the Mathematical Quasi-Theory of Everything, internally called the Fundamental Theorem of N (`FTN`). Two independent kernels verify the proof with zero axioms.

1. The N compiler (`nc`) is a self-hosted compiler and prover written in N (`nc/src/`). Bootstrapping reaches a bit-for-bit C17 fixed point (`stage1.c == stage2.c == stage3.c`, SHA-256 `8308e6b468a9ab10ada68d9367701f9a820ad2415b55a7f618a3a6b091c6f67f` in the canonical checkout; all three stages match identically in any checkout path). `nc` checks all 256 theorems and 24 negative probes in [nc/ftn/FTN.n](./nc/ftn/FTN.n) (1,306 lines across 4 files) in about 0.15s.
2. Standalone Lean 4.34.1 checks [nc/lean_out/FTN.lean](./nc/lean_out/FTN.lean) (7,750 lines), which opens with `prelude` on line 1. The file has zero `import` statements, zero `Init`, zero Mathlib, zero `sorry`, and zero stubs. Lean checks it in about 12s, and `#print axioms` reports `does not depend on any axioms` (no `propext`, `Quot.sound`, or `Classical.choice`) for all 256 theorems.

## What FTN proves

The proof is split across [nc/ftn/FTN.n](./nc/ftn/FTN.n) and three imported modules ([01_logic_topos_forcing.n](./nc/ftn/01_logic_topos_forcing.n), [02_omega_woodin_continuum.n](./nc/ftn/02_omega_woodin_continuum.n), [03_continuum_spine_and_universes.n](./nc/ftn/03_continuum_spine_and_universes.n)).

`FTN` formalizes polarized Chu spaces pairing constructible (`Pos`) and refutable (`Neg`) witnesses with exact involution (`cperp(cperp(X))`) and constructive double-negation completeness (`~~(P + ~P)`). It proves Lawvere's fixed-point theorem, Cantor's theorem, Russell's comprehension boundary, uniqueness up to unique isomorphism for `0`, `1`, and the natural numbers object (`NNO`, with Lambek's isomorphism `1 + Nat ~= Nat`), an elementary topos subobject classifier (`Omega = U(0)`), the full and faithful Yoneda embedding, `omega`-maximality, syntactic forcing on `SplitPoset`, Shoenfield absoluteness, and the constructive continuum dichotomy (`CH` on rule-generated trees).

The bidirectional Martin-Lof type theory kernel checks a cumulative universe tower `U(0) : U(1) : U(2) : U(3) : U(4)` with strict `s < t` reflection lag across stages 0 to 4. Stage 4 proves the Stage-0 soundness shield (`Not(Unit -> Empty)` and `Not(Unit -> Eq(Bool, btrue, bfalse))`), while negative probes confirm that Girard self-typing (`U(k) : U(k)`) and same-stage Lob reflection are rejected.

On the continuous algebraic side, the two-sided 4D `HQ(R)` pinch (`16D -> 8D -> 4D <- 2D`) shows that 2D complex multiplication kills 3-step chiral order, 8D octonions break associativity (`norm_sq(ocL) + norm_sq(ocR) == 4 * norm_sq(r8)`), and 16D sedenions break norm multiplicativity (`sed_norm_diff == -4`). On 4D Hurwitz quaternions `HQ(R)`, preserving norm multiplicativity on `1, i, j, k` leaves zero diagonal metric deformation freedom (`g0 = g1 = g2 = g3 = 1`), and the `1+3` `K4` mitosis threshold `beta* = 9/4` fixes the continuous compass rate at `mu_0 = 4/3`.

For the 4D flow `dq/dt = -gamma*q + omega*q`, `FTN` proves the continuous Lyapunov law `dV/dt = -2*gamma*||q||^2`. Forward contraction (`gamma = 4/3`) is verified by exact rational sum-of-squares, the `SU(2)` unitary boundary has zero drift (`dot_rot == 0`), and reverse flow (`gamma < 0`) expands. The same space checks the nonlinear Hopf limit cycle (`4*r^2*(r^2 - mu)^2 >= 0`) and hyperbolic saddle (`dV_sad = 2*(y^2 - x^2)`) boundaries, and the remaining spine proves 2-cell Forman-Bochner and Lichnerowicz spectral gaps, async `T7/T5` fusion, and the constant-degree `q = 163` RVW expander tower.

## Scope

This release claims the pure mathematical foundation in `FTN` only. The physics half (Quasi-Hilbert's Sixth Problem / Near's Hypothesis, developed in [nc/toe/ToE.n](./nc/toe/ToE.n) and tracked in [NEARS_HYPOTHESIS.md](./NEARS_HYPOTHESIS.md)) is work in progress and comes next.

## Reproduce the proof

### Plain Linux or macOS

Requires `clang`, `python3`, and Lean 4.34.1 (`lean` on `PATH`):

```bash
./nc/verify_ftn.sh
```

To run each step manually:

```bash
./nc/bootstrap.sh
./nc/bin/nc check nc/ftn/FTN.n
lean nc/lean_out/FTN.lean
```

### Nix or NixOS (local)

Install the N compiler (`nc`) and check the proof:

```bash
nix profile install github:near-research-org/N
nc check nc/ftn/FTN.n
```

Or run the full verification pipeline (3-stage bootstrap, `nc check`, Lean 4.34.1 check, and zero-axiom audit):

```bash
nix run .#verify-ftn
```

To enter the pinned development shell with `nc`, Lean 4.34.1, and build tools:

```bash
nix develop
```

### AWS NixOS EC2 (clean cloud machine)

```bash
nix develop --command lean-aws up --yes && nix develop --command lean-aws sync && nix develop --command lean-aws verify-ftn && nix develop --command lean-aws down --yes
```

### GitHub Actions CI

`.github/workflows/verify-ftn.yml` runs the Nix build, `nc` fixed-point check, and Lean 4.34.1 zero-axiom audit on every push.

## Repository map

| Path | Role |
| :--- | :--- |
| [PAPER.pdf](./PAPER.pdf), [PAPER.md](./PAPER.md) | Technical paper presenting the Mathematical Quasi-Theory of Everything (`FTN`). |
| [nc/ftn/FTN.n](./nc/ftn/FTN.n) | Main `FTN` entry point (imports `01..03`; 1,306 lines, 256 theorems, 24 probes). |
| [nc/lean_out/FTN.lean](./nc/lean_out/FTN.lean) | Standalone `prelude` Lean 4.34.1 proof of all 256 `FTN` theorems with zero axioms (7,750 lines). |
| [nc/src/](./nc/src/) | Self-hosted 8-module `nc` compiler, CAD/SOS prover, MLTT kernel, and Lean 4 exporter (`01..08`). |
| [nc/verify_ftn.sh](./nc/verify_ftn.sh) | One-command verification script for `nc` bootstrap, `FTN.n`, and zero-axiom `FTN.lean`. |
| [nc/README.md](./nc/README.md) | Developer guide for `nc`, `nc/ftn/`, `nc/lean_out/`, and `nc/toe/`. |
| [nc/toe/ToE.n](./nc/toe/ToE.n), [NEARS_HYPOTHESIS.md](./NEARS_HYPOTHESIS.md) | Work-in-progress physics testbed and empirical boundaries for Near's Hypothesis. |
| [flake.nix](./flake.nix), `.github/workflows/verify-ftn.yml` | Reproducible Nix flake, AWS NixOS runner (`lean-aws`), and CI workflow. |
| [LICENSE](./LICENSE) | MIT License. |
| `kernel/`, `ToN/`, `ToN.lean`, `ToE/`, `riemann/`, `yang_mills/`, `stdlib/`, `gifts/`, `hypertui/`, `omega/`, `n/`, `bsd/`, `hodge/`, `navier_stokes/`, `pnp/`, `poincare/` | Auxiliary and archival research directories from earlier Lean, Bend, and problem-specific work. |

## License

MIT. See [LICENSE](./LICENSE).
