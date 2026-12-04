# Rung 18 Part 2: 4D Yang-Mills Mass Gap (`Delta > 0`)

Status: **OPEN (Clay Millennium Prize Part 2; Prototypes Underway)**

This folder holds the second stage of the strong-force program: proving that a
strictly positive spectral mass gap `Delta > 0` (empirically `M(0^{++}) = 1.653 +/- 0.026 GeV`
on the lattice) survives the infinite-volume continuum limit `L -> infinity, a -> 0`
of 4D pure `SU(3)` Yang-Mills theory.

## Verified Zero-Axiom Prototypes (`nc` + Standalone `prelude`-Only Lean 4.34.1)

1. `18f_ym_ir_mass_gap_wall.n` (`269` `nc` / `269` zero-axiom Lean): Exact two-regime `beta << 1` vs `beta >> 1` chasm, IR Landau crash of Balaban RG, exact continuous 4D 4-plaquette `SU(2)` Weingarten vertex from the 24-cell, and constructive Mass Gap => infinite-volume uniqueness (dissolving `Classical.choice` and Gelfand `C*`-algebra phase decomposition).
2. `18j_ym_bakry_emery_and_lu_shao_proto.n` (`269` `nc` / `269` zero-axiom Lean): Dimension-free Bakry-Emery / Lichnerowicz curvature on `SU(2) = S^3` (`Ric = 2`, sharp `lambda_1 = 3`, small-field Wilson Hessian positivity, negative-Hessian Peierls barrier, 4D single-scale window `beta <= 1/3`), plus the exact Lu-Shao (`arXiv:2611.20084`) nonlocal reflection-positivity obstruction witness.
3. `18m_ym_2scale_bakry_emery_u1_vs_su2.n` (`279` `nc` / `279` zero-axiom Lean): 2-scale Polchinski-Bakry-Emery experiment on `SU(2) = S^3` vs `U(1) = S^1` ("opposite of a photon" litmus test). Proves `Ric(S^3) = C_A = 2` vs `Ric(S^1) = 0`, exact 2-link non-Abelian plaquette Hessian eigenvalue perfect squares (`lambda_min = -S_W(W)` staying `O(1)` uniformly on the small-field shell `beta * S_W <= 1/6`), exact 2-scale commutator effective-potential lifting (`V_eff''(0) = +beta/m_0^2` on `SU(2)` vs `0` on `U(1)` with global concave lower bound `-beta/(8 m_0^2)` via `(u - 3 m_0^2)^2 >= 0`, expanding the global window 48x from `beta <= 1/3` to `beta < 16 m_0^2`), Bauerschmidt-Bodineau Polchinski step SOS, and opposite UV-to-IR RG flows (`U(1)` vs `SU(2)`).
4. `18n_ym_mass_gap_narrowed_reduction.n` (`272` `nc` / `272` zero-axiom Lean): Consolidated zero-axiom conditional reduction theorem packaging all proved pillars (`P1`-`P6`: `Ric = C_A = 2`, exact multi-link Hessian `-S_W`, 2-scale concave bound, antipodal Peierls penalty `>= 1`, Poincare + constructive Cauchy uniqueness without `Classical.choice`, and `U(1)` zero-gap litmus separation) and isolating the exact two remaining open Millennium defect bounds (`O1`: gauge-covariant multiscale Polchinski/6-plaquette polymer defect `D_cov`; `O2`: antipodal large-field/center-vortex defect `D_large`) with `probe_saddle` necessity witnesses and a Stage-5 MLTT `Pi`-type conditional reduction theorem.
5. `18p_ym_z2_center_vortex_o2_proto.n` (`276` `nc` / `276` zero-axiom Lean): Rung 4 Experiment 2 attacking `O2` via the `SU(2) = Z_2 x SO(3)` center-vortex split (`2T / Z_2 = A_4` on Hurwitz units). Proves exact `Z_2`-invariance of `Ad(q)` and spin-1 adjoint characters, proves integrating out `Z_2` flips the antipodal Hessian at `W = -1` from `-beta` to `+beta * tanh(beta) >= 0` (`CertSOS`!) while keeping `Ric(S^1 / Z_2) = 0` on `U(1)`, exposes the exact equatorial `Re(W) = 0` tunneling ridge (`-beta^2`, `probe_saddle`), and proves the thick-vortex `1/A` scaling law (`S_thick <= pi^2/2 = O(1)` for area `A >= beta`, unifying `O2` directly back to multiscale coarsening `O1`).

Depends on: `../01_existence/` (asymptotic freedom UV engine + continuum existence checkpoint).
