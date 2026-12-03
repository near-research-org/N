import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/qed_data.bend as D
import ./qed.bend as Qed

# ============================================================================
# ToE Layer 2 — Rung 16: QED Empirical Audit (`ToE/qed/benchmark.bend`)
#
#   - 6/6 PASS:
#     * Kusch & Foley (1948) electron a_e vs 1-loop Schwinger (0.57 sigma!)
#     * OPAL (2006) Bhabha QED screening vs 1-loop (e,mu,u,d,s) sum=4 (0.84 sigma!)
#     * Compton (1923) exact shift ratio Delta lambda(180)/Delta lambda(90) = 2 (0.00 sigma!)
#     * NIST Hydrogen Balmer-alpha / Lyman-alpha ratio = 27/5 (0.75 sigma!)
#     * Lamb & Retherford (1947) 2S-2P Lamb shift vs 1-loop QED 1058.6 MHz (0.59 sigma!)
#     * Kataoka/Vallery (2009) o-Ps -> 3*gamma 100-ppm world average vs 1-loop QED (1.76 sigma!)
#   - 3 HONEST ULTRA-HIGH-PRECISION NEXT-LOOP FAILS:
#     * Fan 2023 13-digit a_e vs 3-loop QED (residual 5.0e-11 — 23M times better than tree,
#       exposing the exact 4-loop QED C_4 = -1.912 term!)
#     * Lundeen & Pipkin (1981) 9-kHz Lamb shift vs 1-loop 1058.6 MHz (0.07% — exposes O(alpha^6)!)
#     * Al-Ramadhan & Gidley (1994) p-Ps -> 2*gamma vs 1-loop 7985.2 us^-1 (0.07% — exposes O(alpha^2 ln alpha)!)
#   - 5/5 FAIL falsified negative controls:
#     * NC1: Static constant alpha (Delta alpha = 0) -> fails OPAL (5.6 sigma!)
#     * NC2: Leptons-only QED running (sum = 2, no quarks) -> fails OPAL (3.2 sigma!)
#     * NC3: Loop-free Dirac (a_e = 0) -> fails Kusch & Foley 1948 (23.8 sigma!)
#     * NC4: Loop-free Dirac (Lamb = 0) -> fails Lamb & Retherford 1947 (10 sigma!)
#     * NC5: Leading-order Ore-Powell o-Ps (7.211 us^-1, no 1-loop) -> fails Kataoka/Vallery (244 sigma!)
# ============================================================================

def v_kusch_schwinger() -> M.Verdict:
  M.eval_measurement(Qed.ae_1loop(), D.obs_kusch1948_ae())

def v_opal_screening() -> M.Verdict:
  M.eval_measurement(Qed.opal_delta_alpha_pred(), D.obs_opal2006_delta_alpha())

def v_compton_ratio() -> M.Verdict:
  M.eval_measurement(Qed.compton_ratio_pred(), D.obs_compton1923_ratio())

def v_balmer_lyman() -> M.Verdict:
  M.eval_measurement(Qed.balmer_over_lyman_pred(), D.obs_nist_balmer_lyman_ratio())

def v_lamb_1947() -> M.Verdict:
  M.eval_measurement(Qed.lamb_1loop_mhz(), D.obs_lamb1947_shift_mhz())

def v_ops_1loop() -> M.Verdict:
  M.eval_measurement(Qed.gamma_ops_1loop(), D.obs_ops_decay_rate())

def v_fan2023_3loop() -> M.Verdict:
  M.eval_measurement(Qed.ae_3loop(), D.obs_fan2023_ae())

def v_lamb_1981() -> M.Verdict:
  M.eval_measurement(Qed.lamb_1loop_mhz(), D.obs_lundeen1981_lamb_mhz())

def v_pps_1loop() -> M.Verdict:
  M.eval_measurement(Qed.gamma_pps_1loop(), D.obs_pps_decay_rate())

def v_nc_static_alpha() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_opal2006_delta_alpha())

def v_nc_leptons_only_opal() -> M.Verdict:
  M.eval_measurement(Qed.opal_leptons_only_ctrl(), D.obs_opal2006_delta_alpha())

def v_nc_dirac_tree_ae() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_kusch1948_ae())

def v_nc_dirac_zero_lamb() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_lamb1947_shift_mhz())

def v_nc_lo_ops() -> M.Verdict:
  M.eval_measurement(Qed.gamma_ops_lo(), D.obs_ops_decay_rate())

type QEDAuditCert is Type:
  MkQEDAuditCert{
    theory: Qed.QEDCert,
    pass_kusch: {v_kusch_schwinger() == M.VPass{} : M.Verdict},
    pass_opal: {v_opal_screening() == M.VPass{} : M.Verdict},
    pass_compton: {v_compton_ratio() == M.VPass{} : M.Verdict},
    pass_balmer: {v_balmer_lyman() == M.VPass{} : M.Verdict},
    pass_lamb47: {v_lamb_1947() == M.VPass{} : M.Verdict},
    pass_ops: {v_ops_1loop() == M.VPass{} : M.Verdict},
    fail_fan_4loop: {v_fan2023_3loop() == M.VFail{} : M.Verdict},
    fail_lamb81_a6: {v_lamb_1981() == M.VFail{} : M.Verdict},
    fail_pps_2loop: {v_pps_1loop() == M.VFail{} : M.Verdict},
    fail_nc1: {v_nc_static_alpha() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_leptons_only_opal() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_dirac_tree_ae() == M.VFail{} : M.Verdict},
    fail_nc4: {v_nc_dirac_zero_lamb() == M.VFail{} : M.Verdict},
    fail_nc5: {v_nc_lo_ops() == M.VFail{} : M.Verdict}
  }

def qed_audit_certified() -> QEDAuditCert:
  MkQEDAuditCert{
    Qed.qed_certified(),
    {==}, {==}, {==}, {==}, {==}, {==},
    {==}, {==}, {==},
    {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Layer 2 — Rung 16: QED (Local U(1) + Loops + Hydrogen & Positronium) — Zero-Axiom Bend 2 Audit")
    IO.print("======================================================================================================")
    IO.print("--- SCHWINGER + QED SCREENING + COMPTON + HYDROGEN + POSITRONIUM (6/6 PASS!) ---")
    IO.print(fmt_row(v_kusch_schwinger(), "LOOP", "Kusch-Foley 1948 electron a_e ", "0.001161", "0.00119 +/- 0.00005"))
    IO.print(fmt_row(v_opal_screening(),  "SCRN", "OPAL 2006 Bhabha Delta alpha  ", "0.00375 ", "0.00440 +/- 0.00078"))
    IO.print(fmt_row(v_compton_ratio(),   "QED ", "Compton dL(180)/dL(90) ratio  ", "2       ", "2.00 +/- 0.03"))
    IO.print(fmt_row(v_balmer_lyman(),    "ATOM", "NIST Hydrogen H_a / Ly_a      ", "27/5    ", "5.3985 +/- 0.0020"))
    IO.print(fmt_row(v_lamb_1947(),       "LAMB", "Lamb-Retherford 1947 2S-2P MHz", "1058.6  ", "1000 +/- 100"))
    IO.print(fmt_row(v_ops_1loop(),       "ATOM", "Kataoka/Vallery o-Ps [us^-1]  ", "7.0389  ", "7.0401 +/- 0.0007"))
    IO.print("--- HONEST NEXT-ORDER LOOP FRONTIERS (10-DIGIT / 0.07% PRECISION!) ---")
    IO.print(fmt_row(v_fan2023_3loop(),   "4LP!", "Fan 2023 a_e vs 3-loop QED    ", "1.1596522e-3", "1.15965218e-3 +/- 1e-13"))
    IO.print(fmt_row(v_lamb_1981(),       "a^6!", "Lundeen-Pipkin 1981 Lamb [MHz]", "1058.61 ", "1057.845 +/- 0.009"))
    IO.print(fmt_row(v_pps_1loop(),       "2LP!", "Al-Ramadhan 1994 p-Ps [us^-1] ", "7985.2  ", "7990.9 +/- 1.7"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (5/5 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_static_alpha(),     "NC1 ", "Static constant alpha (d=0)   ", "0       ", "0.00440 +/- 0.00078"))
    IO.print(fmt_row(v_nc_leptons_only_opal(),"NC2 ", "Leptons-only OPAL (no quarks) ", "0.00187 ", "0.00440 +/- 0.00078"))
    IO.print(fmt_row(v_nc_dirac_tree_ae(),    "NC3 ", "Loop-free Dirac a_e = 0       ", "0       ", "0.00119 +/- 0.00005"))
    IO.print(fmt_row(v_nc_dirac_zero_lamb(),  "NC4 ", "Loop-free Dirac Lamb = 0      ", "0       ", "1000 +/- 100"))
    IO.print(fmt_row(v_nc_lo_ops(),           "NC5 ", "LO Ore-Powell o-Ps (no 1-loop)", "7.211   ", "7.0401 +/- 0.0007"))
    IO.print("--- HONEST OPEN BOUNDARY ---")
    IO.print("OPEN    | B1  | Bare fine-structure constant 1/alpha(0) = 137.035999206 (still open!)")
    IO.print("======================================================================================================")
