# Rung 18 Part 2: 4D Yang-Mills Mass Gap (`Delta > 0`)

Status: **OPEN (Clay Millennium Prize Part 2; Prototypes Underway)**

This folder holds the second stage of the strong-force program: proving that a
strictly positive spectral mass gap `Delta > 0` (empirically `M(0^{++}) = 1.653 +/- 0.026 GeV`
on the lattice) survives the infinite-volume continuum limit `L -> infinity, a -> 0`
of 4D pure `SU(3)` Yang-Mills theory.

## Verified Zero-Axiom Prototypes (`nc` + Standalone `prelude`-Only Lean 4.34.1)

1. `18f_ym_ir_mass_gap_wall.n` (`269` `nc` / `269` zero-axiom Lean): Exact two-regime `beta << 1` vs `beta >> 1` chasm, IR Landau crash of Balaban RG, exact continuous 4D 4-plaquette `SU(2)` Weingarten vertex from the 24-cell, and constructive Mass Gap => infinite-volume uniqueness (dissolving `Classical.choice` and Gelfand `C*`-algebra phase decomposition).
2. `18j_ym_bakry_emery_and_lu_shao_proto.n` (`269` `nc` / `269` zero-axiom Lean): Dimension-free Bakry-Emery / Lichnerowicz curvature on `SU(2) = S^3` (`Ric = 2`, sharp `lambda_1 = 3`, small-field Wilson Hessian positivity, negative-Hessian Peierls barrier, 4D single-scale window `beta <= 1/3`), plus the exact Lu-Shao (`arXiv:2611.20084`) nonlocal reflection-positivity obstruction witness.

Depends on: `../01_existence/` (asymptotic freedom UV engine + continuum existence checkpoint).
