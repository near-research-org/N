import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/electroweak_data.bend as D
import ../up_quark/up_quark.bend as Up
import ./electroweak.bend as EW

# ============================================================================
# ToE Layer 2 — Rung 17: Unified Electroweak Audit (`ToE/electroweak/benchmark.bend`)
#
#   - 8/8 PASS (closing FIVE earlier Layer-1 fails & tensions!):
#     1. CLOSES Rung 5: tau BR_mu/BR_e Fermi phase space f(x) = 0.9726 (1.30 sigma!)
#     2. Fermi 5th-power scaling: tau lifetime 291.1 fs vs 290.3 +/- 0.5 fs (1.53 sigma!)
#     3. CLOSES Rung 7: Sirlin 1-loop M_W invariant 1442.55 vs 1441.57 +/- 1.16 (0.84 sigma!)
#     4. CLOSES Rung 8: 1-loop H -> 2*gamma W+top destructive interference kappa_gamma=1 (0.17 sigma!)
#     5. SLAC E158 low-Q^2 Moller sin^2(theta_W) running 0.23863 vs 0.2397 +/- 0.0013 (0.82 sigma!)
#     6. CLOSES Rung 11: down-quark C_{1d}(Q^2=0) = 0.3409 vs 0.3389 +/- 0.0025 (0.81 sigma!)
#     7. PDG W hadronic branching ratio (1-loop QCD) 0.6749 vs 0.6741 +/- 0.0027 (0.30 sigma!)
#     8. LEP Z Gamma_inv / Gamma_ll = 5.967 vs 5.943 +/- 0.016 (1.53 sigma, locks N_nu = 3!)
#   - 7/7 FAIL falsified negative controls:
#     * NC1: Tree-level M_W without radiative loops (Delta r = 0) -> fails PDG (44 sigma!)
#     * NC2: QED-running-only M_W without top-quark Delta rho -> fails PDG (30 sigma!)
#     * NC3: Top-only H -> 2*gamma without W loop (kappa = 0.283) -> fails LHC (12 sigma!)
#     * NC4: Wrong-sign constructive W+t H -> 2*gamma (kappa = 1.565) -> fails LHC (9.3 sigma!)
#     * NC5: Static M_Z sin^2(theta_W) = 0.23153 -> fails SLAC E158 (6.3 sigma!)
#     * NC6: Colorless N_c = 1 BR(W -> had) = 2/5 -> fails PDG (101 sigma!)
#     * NC7: 4th active neutrino N_nu = 4 (Gamma_inv/Gamma_ll = 7.96) -> fails LEP (126 sigma!)
# ============================================================================

def v_tau_phase_space() -> M.Verdict:
  M.eval_measurement(EW.tau_fermi_phase_space(), D.obs_pdg2024_tau_br_ratio())

def v_tau_lifetime() -> M.Verdict:
  M.eval_measurement(EW.tau_lifetime_5th_pred(), D.obs_pdg2024_tau_lifetime_fs())

def v_sirlin_mw() -> M.Verdict:
  M.eval_measurement(EW.sirlin_mw_1loop_pred(), D.obs_pdg2024_sirlin_mw_inv())

def v_hgg_1loop() -> M.Verdict:
  M.eval_measurement(EW.hgg_kappa_sm_pred(), D.obs_lhc_kappa_gamma())

def v_e158_running() -> M.Verdict:
  M.eval_measurement(EW.s2w_lowq2_pred(), D.obs_e158_s2w_lowq2())

def v_c1d_closed() -> M.Verdict:
  M.eval_measurement(EW.c1d_lowq2_closed_pred(), D.obs_pves2018_c1d())

def v_w_br_had() -> M.Verdict:
  M.eval_measurement(EW.w_br_had_1loop_qcd_pred(), D.obs_pdg2024_w_br_had())

def v_z_inv_ll() -> M.Verdict:
  M.eval_measurement(EW.z_inv_ll_3nu_pred(), D.obs_lep_z_inv_over_ll())

def v_nc_mw_tree() -> M.Verdict:
  M.eval_measurement(EW.sirlin_mw_tree_ctrl(), D.obs_pdg2024_sirlin_mw_inv())

def v_nc_mw_notop() -> M.Verdict:
  M.eval_measurement(EW.sirlin_mw_notop_ctrl(), D.obs_pdg2024_sirlin_mw_inv())

def v_nc_hgg_top_only() -> M.Verdict:
  M.eval_measurement(EW.hgg_kappa_top_only_ctrl(), D.obs_lhc_kappa_gamma())

def v_nc_hgg_wrong_sign() -> M.Verdict:
  M.eval_measurement(EW.hgg_kappa_wrong_sign_ctrl(), D.obs_lhc_kappa_gamma())

def v_nc_static_s2w() -> M.Verdict:
  M.eval_measurement(Up.s2w_lep(), D.obs_e158_s2w_lowq2())

def v_nc_w_nc1() -> M.Verdict:
  M.eval_measurement(EW.w_br_had_nc1_ctrl(), D.obs_pdg2024_w_br_had())

def v_nc_z_4nu() -> M.Verdict:
  M.eval_measurement(EW.z_inv_ll_4nu_ctrl(), D.obs_lep_z_inv_over_ll())

type ElectroweakAuditCert is Type:
  MkElectroweakAuditCert{
    theory: EW.ElectroweakCert,
    pass_tau_ps: {v_tau_phase_space() == M.VPass{} : M.Verdict},
    pass_tau_life: {v_tau_lifetime() == M.VPass{} : M.Verdict},
    pass_sirlin_mw: {v_sirlin_mw() == M.VPass{} : M.Verdict},
    pass_hgg: {v_hgg_1loop() == M.VPass{} : M.Verdict},
    pass_e158: {v_e158_running() == M.VPass{} : M.Verdict},
    pass_c1d: {v_c1d_closed() == M.VPass{} : M.Verdict},
    pass_w_had: {v_w_br_had() == M.VPass{} : M.Verdict},
    pass_z_inv: {v_z_inv_ll() == M.VPass{} : M.Verdict},
    fail_nc1: {v_nc_mw_tree() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_mw_notop() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_hgg_top_only() == M.VFail{} : M.Verdict},
    fail_nc4: {v_nc_hgg_wrong_sign() == M.VFail{} : M.Verdict},
    fail_nc5: {v_nc_static_s2w() == M.VFail{} : M.Verdict},
    fail_nc6: {v_nc_w_nc1() == M.VFail{} : M.Verdict},
    fail_nc7: {v_nc_z_4nu() == M.VFail{} : M.Verdict}
  }

def electroweak_audit_certified() -> ElectroweakAuditCert:
  MkElectroweakAuditCert{
    EW.electroweak_certified(),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    {==}, {==}, {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Layer 2 — Rung 17: Unified Electroweak Force — Zero-Axiom Bend 2 Audit (5 Layer-1 Misses Closed!)")
    IO.print("======================================================================================================")
    IO.print("--- 1-LOOP ELECTROWEAK CLOSURES + FERMI 5TH POWER + W/Z WIDTHS (8/8 PASS!) ---")
    IO.print(fmt_row(v_tau_phase_space(), "R5! ", "PDG BR(tau->mu)/BR(tau->e)    ", "0.9726", "0.9762 +/- 0.0028"))
    IO.print(fmt_row(v_tau_lifetime(),    "FERM", "PDG tau lifetime (m^5 law)[fs]", "291.1 ", "290.3 +/- 0.5"))
    IO.print(fmt_row(v_sirlin_mw(),       "R7! ", "Sirlin M_W^2(1-MW^2/MZ^2)     ", "1442.6", "1441.57 +/- 1.16"))
    IO.print(fmt_row(v_hgg_1loop(),       "R8! ", "LHC H -> 2*gamma W+t kappa    ", "1.00  ", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_e158_running(),    "RUN ", "SLAC E158 sin^2(theta_W)(0)   ", "0.2386", "0.2397 +/- 0.0013"))
    IO.print(fmt_row(v_c1d_closed(),      "R11!", "Qweak+APV C_1d (Q^2 -> 0)     ", "0.3409", "0.3389 +/- 0.0025"))
    IO.print(fmt_row(v_w_br_had(),        "W   ", "PDG BR(W -> hadrons) 1L-QCD   ", "0.6749", "0.6741 +/- 0.0027"))
    IO.print(fmt_row(v_z_inv_ll(),        "Z   ", "LEP Z Gamma_inv / Gamma_ll    ", "5.967 ", "5.943 +/- 0.016"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (7/7 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_mw_tree(),      "NC1 ", "Tree M_W (Delta r = 0)        ", "1389.8", "1441.57 +/- 1.16"))
    IO.print(fmt_row(v_nc_mw_notop(),     "NC2 ", "M_W without top Delta_rho     ", "1477.0", "1441.57 +/- 1.16"))
    IO.print(fmt_row(v_nc_hgg_top_only(), "NC3 ", "Top-only H->2g (no W loop)    ", "0.283 ", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_nc_hgg_wrong_sign(),"NC4","Wrong-sign W+t H->2g          ", "1.565 ", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_nc_static_s2w(),   "NC5 ", "Static M_Z s2w = 0.23153      ", "0.2315", "0.2397 +/- 0.0013"))
    IO.print(fmt_row(v_nc_w_nc1(),        "NC6 ", "Colorless N_c=1 BR(W->had)    ", "0.400 ", "0.6741 +/- 0.0027"))
    IO.print(fmt_row(v_nc_z_4nu(),        "NC7 ", "4th active neutrino (N_nu=4)  ", "7.957 ", "5.943 +/- 0.016"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | Weak coupling g_2, Higgs VEV v = 246.22 GeV, & electroweak mixing angle origin")
    IO.print("======================================================================================================")
