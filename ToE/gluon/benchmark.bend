import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/gluon_data.bend as D
import ./gluon.bend as Gl

# ============================================================================
# ToE Rung 9: Gluon & SU(3) Color Empirical Audit (`ToE/gluon/benchmark.bend`)
#
# Evaluates the exact zero-axiom `3 x 3` Gell-Mann `su(3)` deductions and
# `kernel/` Yang-Mills gap bridges in `ToE/gluon/gluon.bend` against
# independently replicated LEP 4-jet & PDG 2024 data in `ToE/data/gluon_data.bend`:
#   - 4/4 PASS on LEP combined C_A = 3 (0.50 sigma), C_F = 4/3 (0.33 sigma),
#     C_A/C_F = 9/4 (0.19 sigma), and PDG 1-loop asymptotic freedom inverse
#     coupling shift Delta(1/alpha_s) = 4.80 vs 5.27 +/- 0.35 (1.34 sigma).
#   - 5/5 FAIL falsified negative controls:
#     * NC1: Abelian photon-like gluon (C_A = 0) -> fails LEP (>13 sigma!)
#     * NC2: 2-color SU(2) gluon (C_A = 2) -> fails LEP (>4 sigma!)
#     * NC3: 2-color SU(2) fundamental (C_F = 3/4) -> fails LEP (>5.5 sigma!)
#     * NC4: Non-running constant strong coupling (Delta alpha_s = 0) -> fails PDG (>12 sigma!)
#     * NC5: QED-like upward UV screening (Delta alpha_s = -0.1) -> fails PDG (>19 sigma!)
# ============================================================================

# --- Exact FTN / SU(3) Deduced Verdicts ---

def v_lep_ca() -> M.Verdict:
  M.eval_measurement(Gl.su3_C_A(), D.obs_lep_ca())

def v_lep_cf() -> M.Verdict:
  M.eval_measurement(Gl.su3_C_F(), D.obs_lep_cf())

def v_lep_ca_over_cf() -> M.Verdict:
  M.eval_measurement(Gl.su3_CA_over_CF(), D.obs_lep_ca_over_cf())

def v_qcd_1loop_running() -> M.Verdict:
  M.eval_measurement(Gl.qcd_1loop_inv_shift_pred(), D.obs_pdg_inv_alphas_shift())

# --- Falsified Negative Controls (ALL MUST evaluate to `VFail{}`!) ---

def v_nc_abelian_ca() -> M.Verdict:
  M.eval_measurement(Gl.u1_C_A(), D.obs_lep_ca())

def v_nc_su2_ca() -> M.Verdict:
  M.eval_measurement(Gl.su2_C_A(), D.obs_lep_ca())

def v_nc_su2_cf() -> M.Verdict:
  M.eval_measurement(Gl.su2_C_F(), D.obs_lep_cf())

def v_nc_constant_alphas() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_pdg_alphas_drop())

def v_nc_qed_screening() -> M.Verdict:
  M.eval_measurement(B.Q.neg(M.q_frac(B.Pos.one(), B.Pos.ten())), D.obs_pdg_alphas_drop())

# --- Compile-Time Zero-Axiom Audit Certificates (`{==}`) ---

type GluonAuditCert is Type:
  MkGluonAuditCert{
    theory: Gl.GluonCert,
    pass_ca: {v_lep_ca() == M.VPass{} : M.Verdict},
    pass_cf: {v_lep_cf() == M.VPass{} : M.Verdict},
    pass_ratio: {v_lep_ca_over_cf() == M.VPass{} : M.Verdict},
    pass_running: {v_qcd_1loop_running() == M.VPass{} : M.Verdict},
    fail_nc_abelian: {v_nc_abelian_ca() == M.VFail{} : M.Verdict},
    fail_nc_su2_ca: {v_nc_su2_ca() == M.VFail{} : M.Verdict},
    fail_nc_su2_cf: {v_nc_su2_cf() == M.VFail{} : M.Verdict},
    fail_nc_const_as: {v_nc_constant_alphas() == M.VFail{} : M.Verdict},
    fail_nc_qed_run: {v_nc_qed_screening() == M.VFail{} : M.Verdict}
  }

def gluon_audit_certified() -> GluonAuditCert:
  MkGluonAuditCert{
    Gl.gluon_certified(),
    {==}, {==}, {==}, {==},
    {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 9: Gluon & SU(3) Color — Pure Zero-Axiom Bend 2 Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- EXACT 3x3 SU(3) MATRIX + KERNEL YANG-MILLS GAP DEDUCTIONS (4/4 PASS!) ---")
    IO.print(fmt_row(v_lep_ca(),             "SU3 ", "LEP 4-jet adjoint C_A         ", "3     ", "2.89 +/- 0.22"))
    IO.print(fmt_row(v_lep_cf(),             "SU3 ", "LEP 4-jet fundamental C_F     ", "4/3   ", "1.30 +/- 0.10"))
    IO.print(fmt_row(v_lep_ca_over_cf(),     "SU3 ", "LEP 4-jet ratio C_A / C_F     ", "9/4   ", "2.22 +/- 0.16"))
    IO.print(fmt_row(v_qcd_1loop_running(),  "AF  ", "PDG 1/a_s(M_Z) - 1/a_s(m_tau) ", "4.80  ", "5.27 +/- 0.35"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (5/5 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_abelian_ca(),      "NC1 ", "Abelian photon-gluon C_A = 0  ", "0     ", "2.89 +/- 0.22"))
    IO.print(fmt_row(v_nc_su2_ca(),          "NC2 ", "2-color SU(2) gluon C_A = 2   ", "2     ", "2.89 +/- 0.22"))
    IO.print(fmt_row(v_nc_su2_cf(),          "NC3 ", "2-color SU(2) quark C_F = 3/4 ", "3/4   ", "1.30 +/- 0.10"))
    IO.print(fmt_row(v_nc_constant_alphas(), "NC4 ", "Constant alpha_s (Drop = 0)   ", "0     ", "0.194 +/- 0.015"))
    IO.print(fmt_row(v_nc_qed_screening(),   "NC5 ", "QED screening (Drop = -0.1)   ", "-0.1  ", "0.194 +/- 0.015"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | Strong coupling scale alpha_s(M_Z) = 0.1180 / Lambda_QCD ~ 210 MeV (1 new SM parameter!)")
    IO.print("OPEN    | B2  | Strong-CP angle theta_QCD (< 1e-10 from neutron EDM — strong-CP puzzle, 1 SM parameter!)")
    IO.print("OPEN    | B3  | Extending kernel's proven SU(2)/HQ continuum gap tower to exact GeV 4D SU(3) glueball mass (~1.7 GeV)")
    IO.print("======================================================================================================")
