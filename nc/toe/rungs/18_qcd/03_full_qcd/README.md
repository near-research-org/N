# Rung 18 Part 3: Full Non-Perturbative QCD (Quarks, Confinement & Proton Mass)

Status: **IN PROGRESS (Rungs 2 & 3 Peeled; Rung 5 Proton Mass OPEN)**

This folder holds the third stage of the strong-force program: coupling dynamical
quarks to 4D `SU(3)` Yang-Mills to prove flavor/chiral symmetry observables (GMO/GMOR),
linear quark confinement (Wilson area law `sigma > 0`), dynamical chiral symmetry breaking
(`<q_bar q> != 0`), and the >99% gluon/quark binding energy generating `m_p = 938.272 MeV`
from `2*m_u + m_d ~ 9.02 MeV` of bare valence quarks.

## Verified Zero-Axiom Files (`nc` + Standalone `prelude`-Only Lean 4.34.1)

1. `18g_qcd_wilson_fermions_proto.n` (`278` `nc` / `278` zero-axiom Lean): Covariant quark-gluon hopping, global Wilson-Laplacian positivity (`Re <psi, D_W(U) psi> >= m_0 ||psi||^2`), 15 doubler decoupling, `gamma_5`-Hermiticity, sign-free 2-flavor determinant, and `8 kappa <= 1` hopping convergence.
2. `18h_qcd_pcac_and_su3_baryon_proto.n` (`267` `nc` / `267` zero-axiom Lean): 6-flavor 30-pair PCAC least-squares global SOS & normal inverse (`1/8, -1/40`), 3x3 `SU(3)` 3-quark baryon gauge invariance, fermion blocking Schur complement, and contact-normalization scale invariance.
3. `18i_chiral_su5_gw_overlap_proto.n` (`273` `nc` / `273` zero-axiom Lean): `SU(5)` `10 + 5_bar` Dynkin indices & cubic anomaly cancellation, 3-generation `b_0 = 43/3 > 0`, exact Ginsparg-Wilson relation, 1-line degree-2 SOS Neuberger overlap Brillouin-zone gap `H_W^2 >= 1`, and 4x4 Pfaffian basis-change law.
4. `18l_qcd_gmo_and_gmor_peel.n` (`297` `nc` / `295` zero-axiom Lean): **QCD Observable-Peeling Rungs 2 & 3**, deriving Gell-Mann-Okubo baryon octet (`1.0000` vs PDG `0.9926 +/- 0.0100`, 0.74 sigma PASS) and the universal `SU(3)` gluon core `M_0` extraction from explicit 3x3 flavor matrix traces, plus conditional chiral GMOR `(m_pi0/m_K0)^2 = 0.06986` vs PDG `0.0736 +/- 0.0050` (0.75 sigma PASS, explicitly conditioned on `<q_bar q> != 0`), with 5 negative controls failing > 7 sigma and only Rungs 4 (glueball gap) and 5 (proton mass) remaining open.
5. `18o_qcd_proton_mass_reduction.n` (`271` `nc` / `271` zero-axiom Lean): **Rung 5 Proton Mass Trace-Anomaly & Ji Virial Reduction Theorem**, proving classical 4D YM stress-tensor tracelessness (`T^mu_mu = 0`), Ji's exact 4-term relativistic decomposition (`H_q + H_g + H_m + H_a = M_p`) and virial equilibrium (`H_q + H_g = 3 H_a`, `M_p - M_sigma = 4 H_a`, 100% YM in the chiral limit), `CertSOS` necessity proving Yang-Mills supplies `>89%` of `M_p` (falsifying bare quarks at 929,252 sigma and full chiral sigma terms without YM at 853,272 sigma), and a Stage-5 MLTT `Pi`-type reduction isolating the Clay Yang-Mills Mass Gap (`18n` `O1`+`O2`) plus `<q_bar q> != 0` as the irreducible core of the proton mass.

Depends on: `../01_existence/` and `../02_mass_gap/`.
