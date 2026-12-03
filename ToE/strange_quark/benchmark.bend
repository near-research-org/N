import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/strange_quark_data.bend as D
import ./strange_quark.bend as St

# ============================================================================
# ToE Rung 12: Strange Quark (`s` & `s_bar`) Empirical Audit (`ToE/strange_quark/benchmark.bend`)
#
#   - 1 PASS: PDG Omega^-(1672) = s_r s_g s_b charge (-1, color Pauli solved!)
#   - 2 HONEST TENSIONS:
#     * BES II R(2.60 GeV) = 2.218 +/- 0.091 vs tree R_{uds} = 2 (2.40 sigma — exposes missing QCD loops!)
#     * PDG Cabibbo unitarity |V_ud|^2 + |V_us|^2 = 0.9985 +/- 0.0007 vs 1 (2.14 sigma —
#       resolves Rung 11's 82-sigma fail by 40x AND flags the real Cabibbo Angle Anomaly!)
#   - 4/4 FAIL falsified negative controls (N_c=1, 2-flavor no-s, V_us=0, Q_s=+2/3).
#   - Zero smuggled decay-rate numbers: 3-quark anomaly deficit (-2 != 0) and
#     uncanceled Cabibbo FCNC (`c*s > 0`) are proved algebraically in `strange_quark.bend`.
# ============================================================================

def v_omega_minus() -> M.Verdict:
  M.eval_measurement(St.q_omega_minus(), D.obs_omega_minus_charge())

def v_r_uds_tree() -> M.Verdict:
  M.eval_measurement(St.r_uds_pred(), D.obs_bes2009_r_260gev())

def v_cabibbo_sum() -> M.Verdict:
  M.eval_measurement(St.cabibbo_sum_pred(), D.obs_pdg2024_cabibbo_sum())

def v_nc_r_nc1() -> M.Verdict:
  M.eval_measurement(St.r_uds_nc1_ctrl(), D.obs_bes2009_r_260gev())

def v_nc_r_no_s() -> M.Verdict:
  M.eval_measurement(St.r_ud_no_s_ctrl(), D.obs_bes2009_r_260gev())

def v_nc_zero_vus() -> M.Verdict:
  M.eval_measurement(St.cabibbo_zero_vus_ctrl(), D.obs_pdg2024_cabibbo_sum())

def v_nc_wrong_qs() -> M.Verdict:
  M.eval_measurement(B.Q.two(), D.obs_omega_minus_charge())

type StrangeQuarkAuditCert is Type:
  MkStrangeQuarkAuditCert{
    theory: St.StrangeQuarkCert,
    pass_omega: {v_omega_minus() == M.VPass{} : M.Verdict},
    tension_r_uds: {v_r_uds_tree() == M.VTension{} : M.Verdict},
    tension_cabibbo: {v_cabibbo_sum() == M.VTension{} : M.Verdict},
    fail_nc1: {v_nc_r_nc1() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_r_no_s() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_zero_vus() == M.VFail{} : M.Verdict},
    fail_nc4: {v_nc_wrong_qs() == M.VFail{} : M.Verdict}
  }

def strange_quark_audit_certified() -> StrangeQuarkAuditCert:
  MkStrangeQuarkAuditCert{
    St.strange_quark_certified(),
    {==}, {==}, {==},
    {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 12: Strange Quark (s & s_bar) — Pure Zero-Axiom Bend 2 Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- OMEGA- COLOR SINGLET + R_uds + CABIBBO UNITARITY ---")
    IO.print(fmt_row(v_omega_minus(),   "SU3 ", "PDG Omega- (s_r s_g s_b) Q    ", "-1    ", "-1.000 +/- 0.001"))
    IO.print(fmt_row(v_r_uds_tree(),    "QCD ", "BES II R(2.60 GeV) tree R=2   ", "2     ", "2.218 +/- 0.091"))
    IO.print(fmt_row(v_cabibbo_sum(),   "CKM ", "PDG |V_ud|^2 + |V_us|^2       ", "1     ", "0.9985 +/- 0.0007"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (4/4 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_r_nc1(),      "NC1 ", "Colorless N_c=1 R_uds = 2/3   ", "2/3   ", "2.218 +/- 0.091"))
    IO.print(fmt_row(v_nc_r_no_s(),     "NC2 ", "2-flavor (u,d) only R = 5/3   ", "5/3   ", "2.218 +/- 0.091"))
    IO.print(fmt_row(v_nc_zero_vus(),   "NC3 ", "Unmixed |V_us| = 0 (0.948)    ", "0.948 ", "0.9985 +/- 0.0007"))
    IO.print(fmt_row(v_nc_wrong_qs(),   "NC4 ", "Wrong Q_s=+2/3 (Q(Omega)=+2)  ", "+2    ", "-1.000 +/- 0.001"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | Strange-quark mass m_s = 93.4 MeV (MS-bar at 2 GeV) + Cabibbo angle |V_us| = 0.2243")
    IO.print("OPEN    | B2  | Quantitative K_L -> mu+ mu- rate needs weak loop amplitudes (3-quark anomaly = -2 & c*s > 0 proved!)")
    IO.print("======================================================================================================")
