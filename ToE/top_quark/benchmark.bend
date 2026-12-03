import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/top_quark_data.bend as D
import ./top_quark.bend as Tp

# ============================================================================
# ToE Rung 15: Top Quark (`t` & `t_bar`) — THE 17TH & FINAL SM PARTICLE!
# Empirical Audit (`ToE/top_quark/benchmark.bend`)
#
#   - 7/7 PASS on ATLAS top electric charge Q_t = +2/3 (0.32 sigma!), ALL THREE
#     ATLAS+CMS W-helicity fractions in t -> W b (F_0 = 0.697, F_L = 0.303, F_R = 0),
#     PDG top decay width Gamma_t = 1.481 GeV (0.32 sigma, > 7x Lambda_QCD -> no toponium!),
#     ATLAS+CMS Run 2 top-Higgs Yukawa kappa_t = 1 (0.08 sigma!), AND LEP+SLD R_b
#     with exact 1-loop top Z b b vertex (0.2173 vs 0.21629 — 1.49 sigma PASS,
#     CLOSING Rung 14's 5.2-sigma fail!)
#   - 5/5 FAIL falsified negative controls:
#     * NC1: Exotic top charge Q_t = -4/3 -> fails ATLAS (24 sigma!)
#     * NC2: No Goldstone longitudinal W (F_0 = 0) -> fails ATLAS+CMS (49.5 sigma!)
#     * NC3: Parity-symmetric V coupling (F_R = 0.151) -> fails ATLAS+CMS (22.7 sigma!)
#     * NC4: Hadronizing-scale width (Gamma_t = 0.20 GeV) -> fails PDG (6.4 sigma!)
#     * NC5: Zero top Yukawa (kappa_t = 0) -> fails LHC Run 2 (8.25 sigma!)
# ============================================================================

def v_top_charge() -> M.Verdict:
  M.eval_measurement(Tp.q_t(), D.obs_atlas2013_top_charge())

def v_w_f0() -> M.Verdict:
  M.eval_measurement(Tp.f0_pred(), D.obs_lhc2020_w_f0())

def v_w_fl() -> M.Verdict:
  M.eval_measurement(Tp.fl_pred(), D.obs_lhc2020_w_fl())

def v_w_fr() -> M.Verdict:
  M.eval_measurement(Tp.fr_pred(), D.obs_lhc2020_w_fr())

def v_gamma_t() -> M.Verdict:
  M.eval_measurement(Tp.gamma_t_tree_pred(), D.obs_pdg2024_gamma_t())

def v_kappa_t() -> M.Verdict:
  M.eval_measurement(Tp.kappa_t_pred(), D.obs_lhc_kappa_t())

def v_rb_1loop_closed() -> M.Verdict:
  M.eval_measurement(Tp.rb_1loop_top_pred(), D.obs_lep_rb_retest())

def v_nc_exotic_qt() -> M.Verdict:
  M.eval_measurement(Tp.exotic_qt_ctrl(), D.obs_atlas2013_top_charge())

def v_nc_no_goldstone_f0() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_lhc2020_w_f0())

def v_nc_parity_fr() -> M.Verdict:
  M.eval_measurement(Tp.parity_fr_ctrl(), D.obs_lhc2020_w_fr())

def v_nc_hadron_width() -> M.Verdict:
  M.eval_measurement(Tp.lambda_qcd_gev(), D.obs_pdg2024_gamma_t())

def v_nc_zero_kt() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_lhc_kappa_t())

type TopQuarkAuditCert is Type:
  MkTopQuarkAuditCert{
    theory: Tp.TopQuarkCert,
    pass_qt: {v_top_charge() == M.VPass{} : M.Verdict},
    pass_f0: {v_w_f0() == M.VPass{} : M.Verdict},
    pass_fl: {v_w_fl() == M.VPass{} : M.Verdict},
    pass_fr: {v_w_fr() == M.VPass{} : M.Verdict},
    pass_gamma_t: {v_gamma_t() == M.VPass{} : M.Verdict},
    pass_kappa_t: {v_kappa_t() == M.VPass{} : M.Verdict},
    pass_rb_closed: {v_rb_1loop_closed() == M.VPass{} : M.Verdict},
    fail_nc1: {v_nc_exotic_qt() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_no_goldstone_f0() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_parity_fr() == M.VFail{} : M.Verdict},
    fail_nc4: {v_nc_hadron_width() == M.VFail{} : M.Verdict},
    fail_nc5: {v_nc_zero_kt() == M.VFail{} : M.Verdict}
  }

def top_quark_audit_certified() -> TopQuarkAuditCert:
  MkTopQuarkAuditCert{
    Tp.top_quark_certified(),
    {==}, {==}, {==}, {==}, {==}, {==}, {==},
    {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 15: Top Quark (t & t_bar) — 17/17 SM COMPLETE! Pure Zero-Axiom Bend 2 Audit")
    IO.print("======================================================================================================")
    IO.print("--- Q_t=+2/3 + t->Wb HELICITIES + Gamma_t + kappa_t + 1-LOOP R_b CLOSURE (7/7 PASS!) ---")
    IO.print(fmt_row(v_top_charge(),      "ANOM", "ATLAS 2013 top charge Q_t     ", "+2/3  ", "0.64 +/- 0.082"))
    IO.print(fmt_row(v_w_f0(),            "GOLD", "ATLAS+CMS t->Wb helicity F_0  ", "0.697 ", "0.693 +/- 0.014"))
    IO.print(fmt_row(v_w_fl(),            "CHIR", "ATLAS+CMS t->Wb helicity F_L  ", "0.303 ", "0.315 +/- 0.011"))
    IO.print(fmt_row(v_w_fr(),            "CHIR", "ATLAS+CMS t->Wb helicity F_R  ", "0     ", "-0.008 +/- 0.007"))
    IO.print(fmt_row(v_gamma_t(),         "EW  ", "PDG 2024 width Gamma_t [GeV]  ", "1.481 ", "1.42 +/- 0.19"))
    IO.print(fmt_row(v_kappa_t(),         "HIGG", "ATLAS+CMS Run 2 kappa_t       ", "1     ", "0.99 +/- 0.12"))
    IO.print(fmt_row(v_rb_1loop_closed(), "LOOP", "LEP R_b + 1-loop top vertex   ", "0.2173", "0.21629 +/- 0.00066"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (5/5 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_exotic_qt(),    "NC1 ", "Exotic top charge Q_t = -4/3  ", "-4/3  ", "0.64 +/- 0.082"))
    IO.print(fmt_row(v_nc_no_goldstone_f0(),"NC2","No Goldstone mode (F_0 = 0)   ", "0     ", "0.693 +/- 0.014"))
    IO.print(fmt_row(v_nc_parity_fr(),    "NC3 ", "Parity-sym V coupling F_R=.15 ", "0.151 ", "-0.008 +/- 0.007"))
    IO.print(fmt_row(v_nc_hadron_width(), "NC4 ", "Hadronizing width Gamma=0.20  ", "0.200 ", "1.42 +/- 0.19"))
    IO.print(fmt_row(v_nc_zero_kt(),      "NC5 ", "Zero top Yukawa kappa_t = 0   ", "0     ", "0.99 +/- 0.12"))
    IO.print("--- HONEST OPEN BOUNDARY ---")
    IO.print("OPEN    | B1  | Top-quark mass m_t = 172.52 GeV (y_t ~ 0.99) + CKM CP phase delta_CKM")
    IO.print("======================================================================================================")
