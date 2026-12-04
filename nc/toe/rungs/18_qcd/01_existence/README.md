# Rung 18 — Part 1: 4D Yang-Mills Existence Prototype (`01_existence/`)

Status: **PROTOTYPING COMPRESSION ON TOP OF `FTN.n`** (benchmarking against `yang-mills-group/OpenAI-YM-20261028`, 987,594 LOC Mathlib Lean 4, `[propext, Classical.choice, Quot.sound]`).

## Verified Zero-Axiom Files (`nc` + Standalone `prelude`-Only Lean 4.34.1)

1. `18a_pqcd.n` — **Perturbative QCD & UV Asymptotic Freedom Engine** (`290` `nc` / `284` zero-axiom Lean):
   - Color-binding signs (`-4/3`, `-2/3`, `+1/6`), 1-loop Gross-Wilczek-Politzer `b_0(N_f) = 11 - (2/3) N_f > 0` for all `N_f <= 16` (`CertSOS`), 1-loop `1 + alpha_s/pi` via both KLN dim-reg and Catani-Seymour FTC, closing all 6 high-energy strong-force failures from one scale `alpha_s(M_Z)`.
2. `18b_ym_existence_proto.n` — **5-Pillar Algebraic/SOS Existence Spine on `SU(2) = S^3 subset HQ`** (`280` `nc` / `280` zero-axiom Lean):
   - Arbitrary-length Wilson loop gauge covariance & unitarity closure;
   - Temporal-gauge crossing-plaquette bilinear splitting, Osterwalder-Seiler reflection positivity (`CertSOS`), and exact OS Cauchy-Schwarz Lagrange SOS;
   - Exact global non-perturbative `SU(2) = S^3` Balaban coercivity sandwich (`(1/2)|Im W|^2 <= S_W <= |Im W|^2`) and large-field Peierls barrier (`S_W >= delta^2/2`) with ZERO Taylor series;
   - UV asymptotic-freedom RG contraction & Peierls suppression amplification;
   - Discrete 3-cube linearized Bianchi identity (`d F = 0`) + Stage-5 FTN reflection (`FTN_Bochner_2Cell_Lichnerowicz` & `FTN_Polarized_Continuum_Pinch`).
3. `18c_ym_stress_trace_and_su2.n` — **`su(2)` Simplicity, Rational Cayley Chart & Stage-7 Stress-Tensor Trace Anomaly** (`272` `nc` / `272` zero-axiom Lean):
   - Constructive `su(2)` simplicity in 5 lines of `PureHQ` (compressing ~112 lines of `YM/Examples/SU2.lean`);
   - Exact rational Cayley chart on `SU(2) = S^3` (`1 - Re(U(a)) = (1/2)|a|^2/(1 + |a|^2/4)`, zero transcendentals);
   - Exact 4D classical Yang-Mills stress-tensor tracelessness (`T_00 + T_11 + T_22 + T_33 = 0`) and exact `b_0`-cancellation in OpenAI's trace-anomaly non-freeness witness (`3 dim(g) / pi^4`: `9/pi^4` for `SU(2)`, `24/pi^4` for `SU(3)`).

## Honest Remaining Gap for Full Continuum Existence
~65-70% of `OpenAI-YM-20261028` is infinite-dimensional analysis not yet in `nc`: product Haar measure integration on `SU(N)^{|E|}`, uniform Balaban multiscale polymer/cluster bounds as `k -> infinity`, Cauchy UV limit `a_N -> 0`, Arzelà-Ascoli IR subsequence extraction `L_p -> infinity`, Gelfand `C*`-algebra phase decomposition, and holomorphic tube Wightman reconstruction.

## Exact Seam Where OpenAI Stops (Entry Point for `../02_mass_gap/`)
OpenAI's Balaban RG engine only integrates UV scales down to a fixed weak-coupling scale `a(0) = 1` (`beta_ref > 0`). It has zero IR / strong-coupling control, so it does NOT prove `Delta > 0`, exponential correlation decay, Wilson area law, or infinite-volume uniqueness.
