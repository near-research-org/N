import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/gluon_data.bend as D
import ./gluon.bend as Gl

# ============================================================================
# ToE Rung 9: Gluon & SU(3) Color Empirical Audit (`ToE/gluon/benchmark.bend`)
#
# Evaluates ONLY the exact zero-axiom `3 x 3` Gell-Mann `su(3)` matrix
# deductions in `ToE/gluon/gluon.bend` against independently replicated LEP
# 4-jet & PDG 2024 data in `ToE/data/gluon_data.bend`:
#   - 3/3 PASS on LEP combined C_A = 3 (0.50 sigma), C_F = 4/3 (0.33 sigma),
#     and C_A/C_F = 9/4 (0.19 sigma).
#   - 1 HONEST TREE-LEVEL FAIL: static non-running coupling (Delta alpha_s = 0)
#     vs PDG observed drop 0.194 +/- 0.015 (>12 sigma!), proving 1-loop QCD
#     asymptotic freedom running must be derived from `kernel/` (still OPEN!).
#   - 3/3 FAIL falsified negative controls:
#     * NC1: Abelian photon-like gluon (C_A = 0) -> fails LEP (>13 sigma!)
#     * NC2: 2-color SU(2) gluon (C_A = 2) -> fails LEP (>4 sigma!)
#     * NC3: 2-color SU(2) fundamental (C_F = 3/4) -> fails LEP (>5.5 sigma!)
# ============================================================================

# --- Exact SU(3) Matrix Deduced Verdicts ---

def v_lep_ca() -> M.Verdict:
  M.eval_measurement(Gl.su3_C_A(), D.obs_lep_ca())

def v_lep_cf() -> M.Verdict:
  M.eval_measurement(Gl.su3_C_F(), D.obs_lep_cf())

def v_lep_ca_over_cf() -> M.Verdict:
  M.eval_measurement(Gl.su3_CA_over_CF(), D.obs_lep_ca_over_cf())

# --- Honest Tree-Level Fail (No 1-Loop QCD Running Derived From kernel/ Yet!) ---

def v_tree_static_alphas() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_pdg_alphas_drop())

# --- Falsified Negative Controls (ALL MUST evaluate to `VFail{}`!) ---

def v_nc_abelian_ca() -> M.Verdict:
  M.eval_measurement(Gl.u1_C_A(), D.obs_lep_ca())

def v_nc_su2_ca() -> M.Verdict:
  M.eval_measurement(Gl.su2_C_A(), D.obs_lep_ca())

def v_nc_su2_cf() -> M.Verdict:
  M.eval_measurement(Gl.su2_C_F(), D.obs_lep_cf())

# --- Compile-Time Zero-Axiom Audit Certificates (`{==}`) ---

type GluonAuditCert is Type:
  MkGluonAuditCert{
    theory: Gl.GluonCert,
    pass_ca: {v_lep_ca() == M.VPass{} : M.Verdict},
    pass_cf: {v_lep_cf() == M.VPass{} : M.Verdict},
    pass_ratio: {v_lep_ca_over_cf() == M.VPass{} : M.Verdict},
    honest_fail_static_as: {v_tree_static_alphas() == M.VFail{} : M.Verdict},
    fail_nc_abelian: {v_nc_abelian_ca() == M.VFail{} : M.Verdict},
    fail_nc_su2_ca: {v_nc_su2_ca() == M.VFail{} : M.Verdict},
    fail_nc_su2_cf: {v_nc_su2_cf() == M.VFail{} : M.Verdict}
  }

def gluon_audit_certified() -> GluonAuditCert:
  MkGluonAuditCert{
    Gl.gluon_certified(),
    {==}, {==}, {==},
    {==},
    {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 9: Gluon & SU(3) Color — Pure Zero-Axiom Bend 2 Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- EXACT 3x3 SU(3) MATRIX DEDUCTIONS (3 PASS + 1 HONEST TREE-LEVEL RUNNING FAIL) ---")
    IO.print(fmt_row(v_lep_ca(),             "SU3 ", "LEP 4-jet adjoint C_A         ", "3     ", "2.89 +/- 0.22"))
    IO.print(fmt_row(v_lep_cf(),             "SU3 ", "LEP 4-jet fundamental C_F     ", "4/3   ", "1.30 +/- 0.10"))
    IO.print(fmt_row(v_lep_ca_over_cf(),     "SU3 ", "LEP 4-jet ratio C_A / C_F     ", "9/4   ", "2.22 +/- 0.16"))
    IO.print(fmt_row(v_tree_static_alphas(), "BARE", "PDG alpha_s(m_tau)-alpha_s(MZ)", "0     ", "0.194 +/- 0.015 (1-loop AF OPEN!)"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (3/3 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_abelian_ca(),      "NC1 ", "Abelian photon-gluon C_A = 0  ", "0     ", "2.89 +/- 0.22"))
    IO.print(fmt_row(v_nc_su2_ca(),          "NC2 ", "2-color SU(2) gluon C_A = 2   ", "2     ", "2.89 +/- 0.22"))
    IO.print(fmt_row(v_nc_su2_cf(),          "NC3 ", "2-color SU(2) quark C_F = 3/4 ", "3/4   ", "1.30 +/- 0.10"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | 1-loop QCD beta_0 asymptotic freedom & RG running not yet derived from kernel/")
    IO.print("OPEN    | B2  | Strong coupling scale alpha_s(M_Z) = 0.1180 / Lambda_QCD ~ 210 MeV & theta_QCD = 0")
    IO.print("OPEN    | B3  | Continuum 4D SU(3) Yang-Mills existence & glueball mass gap (~1.65 GeV) still OPEN!")
    IO.print("======================================================================================================")
