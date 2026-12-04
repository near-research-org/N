# Rung 18 Part 1: 4D Yang-Mills Existence Prototype (`01_existence/`)

Status: **PROTOTYPING COMPRESSION ON TOP OF `FTN.n`** (benchmarking against `yang-mills-group/OpenAI-YM-20261028`, 987,594 LOC Mathlib Lean 4, `[propext, Classical.choice, Quot.sound]`).

## Verified Zero-Axiom Files (`nc` + Standalone `prelude`-Only Lean 4.34.1)

1. `18a_pqcd.n`: **Perturbative QCD & UV Asymptotic Freedom Engine** (`290` `nc` / `284` zero-axiom Lean):
   - Color-binding signs (`-4/3`, `-2/3`, `+1/6`), 1-loop Gross-Wilczek-Politzer `b_0(N_f) = 11 - (2/3) N_f > 0` for all `N_f <= 16` (`CertSOS`), 1-loop `1 + alpha_s/pi` via both KLN dim-reg and Catani-Seymour FTC, closing all 6 high-energy strong-force failures from one scale `alpha_s(M_Z)`.
2. `18b_ym_existence_proto.n`: **5-Pillar Algebraic/SOS Existence Spine on `SU(2) = S^3 subset HQ`** (`280` `nc` / `280` zero-axiom Lean):
   - Arbitrary-length Wilson loop gauge covariance & unitarity closure;
   - Temporal-gauge crossing-plaquette bilinear splitting, Osterwalder-Seiler reflection positivity (`CertSOS`), and exact OS Cauchy-Schwarz Lagrange SOS;
   - Exact global non-perturbative `SU(2) = S^3` Balaban coercivity sandwich (`(1/2)|Im W|^2 <= S_W <= |Im W|^2`) and large-field Peierls barrier (`S_W >= delta^2/2`) with ZERO Taylor series;
   - UV asymptotic-freedom RG contraction & Peierls suppression amplification;
   - Discrete 3-cube linearized Bianchi identity (`d F = 0`) + Stage-5 FTN reflection (`FTN_Bochner_2Cell_Lichnerowicz` & `FTN_Polarized_Continuum_Pinch`).
3. `18c_ym_stress_trace_and_su2.n`: **`su(2)` Simplicity, Rational Cayley Chart & Stage-7 Stress-Tensor Trace Anomaly** (`272` `nc` / `272` zero-axiom Lean):
   - Constructive `su(2)` simplicity in 5 lines of `PureHQ` (compressing ~112 lines of `YM/Examples/SU2.lean`);
   - Exact rational Cayley chart on `SU(2) = S^3` (`1 - Re(U(a)) = (1/2)|a|^2/(1 + |a|^2/4)`, zero transcendentals);
   - Exact 4D classical Yang-Mills stress-tensor tracelessness (`T_00 + T_11 + T_22 + T_33 = 0`) and exact `b_0`-cancellation in OpenAI's trace-anomaly non-freeness witness (`3 dim(g) / pi^4`: `9/pi^4` for `SU(2)`, `24/pi^4` for `SU(3)`).
4. `18d_ym_rg_blocking_and_haar_proto.n`: **24-Cell 5-Design `SU(2)` Haar Quadrature, Odd-Ratio `b=3` Balaban Blocking, Schur Gaussian Integration, Kotecky-Preiss Polymer Contraction & 2x2 Chessboard RP** (`274` `nc` / `274` zero-axiom Lean):
   - Proves that the Hurwitz 24-cell (`2T`, core of `FTN.n`) computes EXACT continuous `SU(2) = S^3` Peter-Weyl / Weingarten Haar convolutions for spin-0, spin-1/2, and spin-1 for ALL continuous `g, h in S^3` with ZERO measure theory!
   - Exact odd-ratio `b = 3` Balaban coarse-block covariance (`28` coords), exact Gaussian Schur-complement mode integration + relative `log det` remainder SOS, exact Kotecky-Preiss tree-graph polymer contraction (`4 M eps <= 1 => T <= 2`), and exact 2x2 chessboard RP bound (`6` SOS terms).
5. `18e_ym_chebyshev_haar_and_cauchy.n`: **Arbitrary-Degree Catalan-Chebyshev `SU(2)` Haar Dissolution, Positive Bessel-Wilson Weights, 2D Mass Gap Contraction & Zero-Axiom MLTT Dyadic Cauchy** (`283` `nc` / `283` zero-axiom Lean):
   - Dissolves arbitrary-degree `SU(2)` Haar integration into exact rational Catalan moments `C_k / 4^k` and Chebyshev `U_n(x)` characters, proves degree-6 SOS 2D mass gap contraction `2 c_0(b) - c_1(b) >= 1`, and proves zero-axiom MLTT `dyadic_cauchy_tail_all_nat`.
6. `18k_qcd_rtau_peel.n`: **QCD Observable-Peeling Rung 1 (`R_tau = 3.640 +/- 0.013` -> `3.62432`, 1.21 sigma PASS)** (`274` `nc` / `273` zero-axiom Lean):
   - Derives the V-A tau weight FTC normalization, exact Braaten-Narison-Pich log moments (`19/12`, `265/72`, `3355/288`), 2-loop Caswell-Jones `b_1`, and 3-loop TVZ `b_2(3) = 3863/6`, combining with constructive Adler `F_2, F_3`, explicit 4-loop BCK benchmark `F_4 = 49.076`, and Marciano-Sirlin `S_EW` to collapse `R_tau` from 49.2 sigma (tree) to 1.21 sigma PASS (with all 3 negative controls failing > 5 sigma).

## Honest Remaining Gap for Full Continuum Existence
Three analytic gears remain outside current `nc` primitives:
1. Arbitrary-degree / Boltzmann `exp(-beta E(U))` Haar integration on `N`-link 4D tori `(Z/L Z)^4` (beyond finite spherical 5-design / 11-design polynomial cubature);
2. Inductive multiscale Balaban RG polymer bounds across `k = 0, 1, ..., N` scales with uniform Banach-norm control;
3. Continuum UV Cauchy limit `a_N -> 0`, Arzelà-Ascoli IR subsequence extraction `L_p -> infinity` (which in OpenAI's repo uses `Classical.choice`), Gelfand `C*`-algebra phase decomposition, and holomorphic tube Wightman reconstruction.

## Exact Seam Where OpenAI Stops (Entry Point for `../02_mass_gap/`)
OpenAI's Balaban RG engine only integrates UV scales down to a fixed weak-coupling scale `a(0) = 1` (`beta_ref > 0`). It has zero IR / strong-coupling control, so it does NOT prove `Delta > 0`, exponential correlation decay, Wilson area law, or infinite-volume uniqueness.
