import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/charm_quark_data.bend as D
import ./charm_quark.bend as Ch

# ============================================================================
# ToE Rung 13: Charm Quark (`c` & `c_bar`) Empirical Audit (`ToE/charm_quark/benchmark.bend`)
#
#   - 5/5 PASS on PDG Lambda_c^+ charge (+1), charm R-ratio step Delta R_c = 4/3
#     (0.40 sigma!), LEP+SLD R_c = 0.1704 (0.56 sigma!), LEP+SLD A_c = 0.6675
#     (0.09 sigma!), and GIM FCNC cancellation (resolving Rung 12's K_L -> mu^+ mu^- fail!).
#   - 2 HONEST FAILS exposing real next-layer physics:
#     * Raw tree R_4 = 10/3 vs CLEO 3.597 +/- 0.069 (3.8 sigma — exposes 1+alpha_s/pi QCD boost!)
#     * Proved 2-gen CP conservation |epsilon_K| = 0 vs PDG 2.228e-3 (202 sigma —
#       KOBAYASHI-MASKAWA SMOKING GUN FORCING 3RD GENERATION (b, t) ON RUNGS 14 & 15!)
#   - 4/4 FAIL falsified negative controls (Q_c=-1/3, N_c=1, weak-singlet A_c=0, flat R_c=1/5).
# ============================================================================

def v_lambda_c() -> M.Verdict:
  M.eval_measurement(Ch.q_lambda_c(), D.obs_lambda_c_charge())

def v_delta_rc() -> M.Verdict:
  M.eval_measurement(Ch.delta_rc_pred(), D.obs_charm_delta_r())

def v_lep_rc() -> M.Verdict:
  M.eval_measurement(Ch.rc_tree_pred(), D.obs_lep_rc())

def v_lep_ac() -> M.Verdict:
  M.eval_measurement(Ch.ac_tree_pred(), D.obs_lep_ac())

def v_gim_fcnc() -> M.Verdict:
  M.eval_upper_bound(Ch.gim_tree_fcnc_pred(), D.obs_kl_mumu_gim_bound())

def v_r4_tree() -> M.Verdict:
  M.eval_measurement(Ch.r_udsc_pred(), D.obs_cleo2007_r_696gev())

def v_cp_2gen() -> M.Verdict:
  M.eval_measurement(Ch.epsilon_k_2gen_pred(), D.obs_pdg2024_epsilon_k())

def v_nc_wrong_qc() -> M.Verdict:
  M.eval_measurement(Ch.delta_rc_wrong_q_ctrl(), D.obs_charm_delta_r())

def v_nc_nc1_rc() -> M.Verdict:
  M.eval_measurement(Ch.delta_rc_nc1_ctrl(), D.obs_charm_delta_r())

def v_nc_singlet_ac() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_lep_ac())

def v_nc_flat_rc() -> M.Verdict:
  M.eval_measurement(Ch.rc_equal_5f_ctrl(), D.obs_lep_rc())

type CharmQuarkAuditCert is Type:
  MkCharmQuarkAuditCert{
    theory: Ch.CharmQuarkCert,
    pass_lambda_c: {v_lambda_c() == M.VPass{} : M.Verdict},
    pass_delta_rc: {v_delta_rc() == M.VPass{} : M.Verdict},
    pass_lep_rc: {v_lep_rc() == M.VPass{} : M.Verdict},
    pass_lep_ac: {v_lep_ac() == M.VPass{} : M.Verdict},
    pass_gim: {v_gim_fcnc() == M.VPass{} : M.Verdict},
    fail_r4_qcd: {v_r4_tree() == M.VFail{} : M.Verdict},
    fail_cp_2gen: {v_cp_2gen() == M.VFail{} : M.Verdict},
    fail_nc1: {v_nc_wrong_qc() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_nc1_rc() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_singlet_ac() == M.VFail{} : M.Verdict},
    fail_nc4: {v_nc_flat_rc() == M.VFail{} : M.Verdict}
  }

def charm_quark_audit_certified() -> CharmQuarkAuditCert:
  MkCharmQuarkAuditCert{
    Ch.charm_quark_certified(),
    {==}, {==}, {==}, {==}, {==},
    {==}, {==},
    {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 13: Charm Quark (c & c_bar) — Pure Zero-Axiom Bend 2 Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- Q_c=+2/3 ANOMALY + GIM FCNC + DELTA R_c=4/3 + LEP R_c & A_c (5/5 PASS!) ---")
    IO.print(fmt_row(v_lambda_c(),      "ANOM", "PDG Lambda_c+ (u d c) Q       ", "+1    ", "+1.000 +/- 0.001"))
    IO.print(fmt_row(v_delta_rc(),      "SU3 ", "CLEO-BES Delta R_c = 3*Q_c^2  ", "4/3   ", "1.379 +/- 0.114"))
    IO.print(fmt_row(v_lep_rc(),        "EW  ", "LEP+SLD Z -> c c_bar R_c      ", "0.1704", "0.1721 +/- 0.0030"))
    IO.print(fmt_row(v_lep_ac(),        "CHIR", "LEP+SLD Z -> c c_bar A_c      ", "0.6675", "0.670 +/- 0.027"))
    IO.print(fmt_row(v_gim_fcnc(),      "GIM ", "GIM tree K_L -> mu+ mu-       ", "0     ", "< 1e-8 (obs 6.84e-9)"))
    IO.print("--- HONEST FAILS EXPOSING 1-LOOP QCD + 3RD GENERATION CP VIOLATION! ---")
    IO.print(fmt_row(v_r4_tree(),       "QCD!", "CLEO R(6.96 GeV) tree 10/3    ", "3.333 ", "3.597 +/- 0.069"))
    IO.print(fmt_row(v_cp_2gen(),       "CP! ", "PDG |epsilon_K| (2-gen J=0)   ", "0     ", "(2.228 +/- 0.011)e-3"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (4/4 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_wrong_qc(),   "NC1 ", "Wrong Q_c=-1/3 Delta R_c=1/3  ", "1/3   ", "1.379 +/- 0.114"))
    IO.print(fmt_row(v_nc_nc1_rc(),     "NC2 ", "Colorless N_c=1 Delta R_c=4/9 ", "4/9   ", "1.379 +/- 0.114"))
    IO.print(fmt_row(v_nc_singlet_ac(), "NC3 ", "Weak singlet T_3=0 (A_c = 0)  ", "0     ", "0.670 +/- 0.027"))
    IO.print(fmt_row(v_nc_flat_rc(),    "NC4 ", "Equal 5-flavor R_c = 1/5      ", "0.200 ", "0.1721 +/- 0.0030"))
    IO.print("--- HONEST OPEN BOUNDARY ---")
    IO.print("OPEN    | B1  | Charm-quark mass m_c = 1.27 GeV (MS-bar at m_c)")
    IO.print("======================================================================================================")
