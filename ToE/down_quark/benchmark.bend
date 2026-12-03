import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/down_quark_data.bend as D
import ./down_quark.bend as Dn

# ============================================================================
# ToE Rung 11: Down Quark (`d` & `d_bar`) Empirical Audit (`ToE/down_quark/benchmark.bend`)
#
# Evaluates the zero-axiom deductions in `ToE/down_quark/down_quark.bend` against
# independently replicated lab datasets in `ToE/data/down_quark_data.bend`:
#   - 5/5 PASS on PDG Delta^- charge (-1), H1/HERA a_d (-1/2) & v_d (-0.346),
#     Qweak Nature 2018 proton weak charge Q_W(p) = 1 - 4*s2w (0.44 sigma!), and
#     JLab MARATHON 2022 F_2^n/F_2^p inside exact Nachtmann interval [1/4, 4] (>3 sigma margin!).
#   - 2 HONEST TENSIONS (both ~2.7 sigma!) exposing Q^2 -> 0 electroweak running
#     of sin^2(theta_W) from 0.2315 at M_Z to 0.2386 at low energy:
#     * Qweak + Cs APV world fit C_{1d} = 0.3389 +/- 0.0025 vs M_Z tree 0.3456 (2.70 sigma)
#     * Cesium-133 APV Q_W(Cs) = -72.82 +/- 0.42 vs M_Z tree -73.94 (2.66 sigma)
#   - 1 HONEST >82 SIGMA FAIL on unmixed 1-generation |V_ud| = 1 vs Hardy-Towner /
#     PDG 2024 superallowed 0^+ -> 0^+ beta decay 0.97367 +/- 0.00032:
#     SMOKING GUN FORCING CABIBBO MIXING & THE STRANGE QUARK (`s`) ON RUNG 12!
#   - 5/5 FAIL falsified negative controls:
#     * NC1: Equal-charge |Q_d| = |Q_u| (F_2^n/F_2^p == 1) -> fails MARATHON (11.4 sigma!)
#     * NC2: Wrong weak isospin a_d = +1/2 -> fails H1/HERA (8.7 sigma!)
#     * NC3: Parity-conserving Q_W(p) = 0 -> fails Qweak (16.0 sigma!)
#     * NC4: Integer-charge Q_d = 0 (Q(Delta^-) = 0) -> fails PDG Delta^- (1000 sigma!)
#     * NC5: Zero neutron weak charge Q_W(n) = 0 -> fails Cs-133 APV (183 sigma!)
# ============================================================================

# --- Exact Interval Checker for Proved Nachtmann Bounds [1/4, 4] (3-sigma margin!) ---

def eval_nachtmann_band(+m: M.Measurement) -> M.Verdict:
  match m:
    case M.Measurement{val, _, _, err, _, _}:
      +sig = B.Q.of_posq(err)
      +lo = B.Q.sub(val, B.Q.mul(B.Q.three(), sig))
      +hi = B.Q.add(val, B.Q.mul(B.Q.three(), sig))
      M.verdict_from_bound(B.Q.dec_le(B.Q.quarter(), lo), B.Q.dec_le(hi, B.Q.four()))

# --- Exact FTN Deduced Verdicts ---

def v_delta_minus() -> M.Verdict:
  M.eval_measurement(Dn.q_delta_minus(), D.obs_delta_minus_charge())

def v_hera_ad() -> M.Verdict:
  M.eval_measurement(Dn.down_ad_pred(), D.obs_hera_ad())

def v_hera_vd() -> M.Verdict:
  M.eval_measurement(Dn.down_vd_pred(), D.obs_hera_vd())

def v_qweak_p() -> M.Verdict:
  M.eval_measurement(Dn.proton_qw_pred(), D.obs_qweak2018_proton_qw())

def v_marathon_band() -> M.Verdict:
  eval_nachtmann_band(D.obs_marathon2022_f2n_f2p_highx())

def v_c1d_lowq2() -> M.Verdict:
  M.eval_measurement(Dn.down_c1d_pred(), D.obs_pves2018_c1d())

def v_cs133_apv() -> M.Verdict:
  M.eval_measurement(Dn.cs133_qw_pred(), D.obs_apv_cs133_qw())

def v_vud_unmixed() -> M.Verdict:
  M.eval_measurement(Dn.vud_unmixed_pred(), D.obs_pdg2024_vud())

# --- Falsified Negative Controls (ALL MUST evaluate to `VFail{}`!) ---

def v_nc_equal_q_dis() -> M.Verdict:
  M.eval_measurement(B.Q.one(), D.obs_marathon2022_f2n_f2p_highx())

def v_nc_wrong_isospin_ad() -> M.Verdict:
  M.eval_measurement(B.Q.half(), D.obs_hera_ad())

def v_nc_parity_conserving_p() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_qweak2018_proton_qw())

def v_nc_int_charge_delta() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_delta_minus_charge())

def v_nc_zero_neutron_qw() -> M.Verdict:
  M.eval_measurement(Dn.cs133_no_n_ctrl_pred(), D.obs_apv_cs133_qw())

# --- Compile-Time Zero-Axiom Audit Certificates (`{==}`) ---

type DownQuarkAuditCert is Type:
  MkDownQuarkAuditCert{
    theory: Dn.DownQuarkCert,
    pass_delta_minus: {v_delta_minus() == M.VPass{} : M.Verdict},
    pass_ad: {v_hera_ad() == M.VPass{} : M.Verdict},
    pass_vd: {v_hera_vd() == M.VPass{} : M.Verdict},
    pass_qweak: {v_qweak_p() == M.VPass{} : M.Verdict},
    pass_marathon: {v_marathon_band() == M.VPass{} : M.Verdict},
    tension_c1d: {v_c1d_lowq2() == M.VTension{} : M.Verdict},
    tension_cs133: {v_cs133_apv() == M.VTension{} : M.Verdict},
    fail_vud_unmixed: {v_vud_unmixed() == M.VFail{} : M.Verdict},
    fail_nc_eq_q: {v_nc_equal_q_dis() == M.VFail{} : M.Verdict},
    fail_nc_ad: {v_nc_wrong_isospin_ad() == M.VFail{} : M.Verdict},
    fail_nc_qweak: {v_nc_parity_conserving_p() == M.VFail{} : M.Verdict},
    fail_nc_int_q: {v_nc_int_charge_delta() == M.VFail{} : M.Verdict},
    fail_nc_no_n: {v_nc_zero_neutron_qw() == M.VFail{} : M.Verdict}
  }

def down_quark_audit_certified() -> DownQuarkAuditCert:
  MkDownQuarkAuditCert{
    Dn.down_quark_certified(),
    {==}, {==}, {==}, {==}, {==},
    {==}, {==},
    {==},
    {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 11: Down Quark (d & d_bar) — Pure Zero-Axiom Bend 2 Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- CHARGE (Q_d=-1/3) + NACHTMANN DIS [1/4,4] + WEAK NEUTRAL CURRENT (5/5 PASS!) ---")
    IO.print(fmt_row(v_delta_minus(),          "SU3 ", "PDG Delta- (d_r d_g d_b) Q    ", "-1    ", "-1.000 +/- 0.001"))
    IO.print(fmt_row(v_hera_ad(),              "CHIR", "H1/HERA down-quark Z axial a_d", "-1/2  ", "-0.54 +/- 0.12"))
    IO.print(fmt_row(v_hera_vd(),              "CHIR", "H1/HERA down-quark Z vec v_d  ", "-0.346", "-0.19 +/- 0.35"))
    IO.print(fmt_row(v_qweak_p(),              "EW  ", "Qweak 2018 proton Q_W(p)      ", "0.0739", "0.0719 +/- 0.0045"))
    IO.print(fmt_row(v_marathon_band(),        "DIS ", "MARATHON F2n/F2p in [1/4, 4]  ", "[.25,4]", "0.43 +/- 0.05"))
    IO.print("--- HONEST LOW-Q^2 ELECTROWEAK RUNNING TENSIONS (2/2 TENSION ~2.7 SIGMA) ---")
    IO.print(fmt_row(v_c1d_lowq2(),            "RUN ", "Qweak+APV C_1d (M_Z tree)     ", "0.3456", "0.3389 +/- 0.0025"))
    IO.print(fmt_row(v_cs133_apv(),            "RUN ", "Cs-133 APV Q_W (Q_W(n)=-1)    ", "-73.94", "-72.82 +/- 0.42"))
    IO.print("--- HONEST >82 SIGMA FAIL EXPOSING CABIBBO MIXING & THE STRANGE QUARK! ---")
    IO.print(fmt_row(v_vud_unmixed(),          "CKM!", "PDG/Hardy-Towner |V_ud|       ", "1     ", "0.97367 +/- 0.00032"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (5/5 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_equal_q_dis(),       "NC1 ", "Equal |Q_d|=|Q_u| (F2n/F2p=1) ", "1     ", "0.43 +/- 0.05"))
    IO.print(fmt_row(v_nc_wrong_isospin_ad(),  "NC2 ", "Wrong isospin a_d = +1/2      ", "+1/2  ", "-0.54 +/- 0.12"))
    IO.print(fmt_row(v_nc_parity_conserving_p(),"NC3 ", "Parity-conserving Q_W(p) = 0  ", "0     ", "0.0719 +/- 0.0045"))
    IO.print(fmt_row(v_nc_int_charge_delta(),  "NC4 ", "Integer Q_d = 0 (Q(Delta-)=0) ", "0     ", "-1.000 +/- 0.001"))
    IO.print(fmt_row(v_nc_zero_neutron_qw(),   "NC5 ", "No neutron weak Q_W(n) = 0    ", "+4.06 ", "-72.82 +/- 0.42"))
    IO.print("--- HONEST OPEN BOUNDARY ---")
    IO.print("OPEN    | B1  | Down-quark mass m_d = 4.67 MeV (MS-bar at 2 GeV; m_d > m_u keeps protons stable!)")
    IO.print("======================================================================================================")
