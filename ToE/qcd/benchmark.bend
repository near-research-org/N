import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/qcd_data.bend as D
import ../strange_quark/strange_quark.bend as St
import ../charm_quark/charm_quark.bend as Ch
import ../bottom_quark/bottom_quark.bend as Bt
import ./qcd.bend as Qcd

# ============================================================================
# ToE Layer 2 — Rung 18: QCD Empirical Audit (`ToE/qcd/benchmark.bend`)
#
# ZERO smuggled 1-loop RG logs, ZERO `1 + alpha_s/pi` closures, ZERO chiral
# GMOR/GMO formulas, and NO fake PASS pretending `kernel/`'s discrete graph gap
# already solves continuum 4D `SU(3)` Yang-Mills!
#   - 1 HONEST TREE-LEVEL TENSION + 4 HONEST TREE-LEVEL / NO-CONFINEMENT FAILS:
#     1. Tree R_3 = 2 vs BES II 2.218 +/- 0.091 (2.40 sigma TENSION — gluon loop OPEN!)
#     2. Tree R_4 = 10/3 vs CLEO III 3.597 +/- 0.069 (3.8 sigma FAIL — gluon loop OPEN!)
#     3. Tree R_5 = 11/3 vs PETRA 3.880 +/- 0.030 (7.1 sigma FAIL — gluon loop OPEN!)
#     4. Tree R_tau = 3 vs PDG 3.640 +/- 0.013 (49 sigma FAIL — gluon loops OPEN!)
#     5. Bare valence quarks 8.99 MeV vs PDG proton 938.272 MeV (FAIL — >99% binding OPEN!)
#   - 3/3 FAIL falsified negative controls:
#     * NC1: Colorless N_c = 1 tree R_tau = 1 -> fails PDG (203 sigma!)
#     * NC2: Gapless pure SU(3) YM M(0++) = 0 -> fails Athenodorou-Teper lattice (63.6 sigma!)
#     * NC3: Colorless N_c = 1 tree R_5 = 11/9 -> fails PETRA (88 sigma!)
# ============================================================================

def v_bes_tree() -> M.Verdict: M.eval_measurement(St.r_uds_pred(), D.obs_bes_r_260())
def v_cleo_tree() -> M.Verdict: M.eval_measurement(Ch.r_udsc_pred(), D.obs_cleo_r_696())
def v_petra_tree() -> M.Verdict: M.eval_measurement(Bt.r_udscb_pred(), D.obs_petra_r_34())
def v_r_tau_tree() -> M.Verdict: M.eval_measurement(Qcd.r_tau_tree_pred(), D.obs_pdg_r_tau())
def v_bare_proton() -> M.Verdict: M.eval_measurement(Qcd.proton_bare_quarks_mev(), D.obs_pdg_proton_mev())

def v_nc_rtau_nc1() -> M.Verdict: M.eval_measurement(Qcd.r_tau_tree_nc1_ctrl(), D.obs_pdg_r_tau())
def v_nc_gapless_ym() -> M.Verdict: M.eval_measurement(B.Q.zero(), D.obs_lattice_glueball_gev())
def v_nc_petra_nc1() -> M.Verdict: M.eval_measurement(Bt.r_udscb_nc1_ctrl(), D.obs_petra_r_34())

type QCDAuditCert is Type:
  MkQCDAuditCert{
    theory: Qcd.QCDCert,
    tension_bes_tree: {v_bes_tree() == M.VTension{} : M.Verdict},
    honest_fail_cleo_tree: {v_cleo_tree() == M.VFail{} : M.Verdict},
    honest_fail_petra_tree: {v_petra_tree() == M.VFail{} : M.Verdict},
    honest_fail_rtau_tree: {v_r_tau_tree() == M.VFail{} : M.Verdict},
    honest_fail_bare_proton: {v_bare_proton() == M.VFail{} : M.Verdict},
    fail_nc1: {v_nc_rtau_nc1() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_gapless_ym() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_petra_nc1() == M.VFail{} : M.Verdict}
  }

def qcd_audit_certified() -> QCDAuditCert:
  MkQCDAuditCert{
    Qcd.qcd_certified(),
    {==}, {==}, {==}, {==}, {==},
    {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Layer 2 — Rung 18: QCD Structural Audit (Zero Smuggled Loop Numbers, Zero Fake YM Pass)")
    IO.print("======================================================================================================")
    IO.print("--- HONEST TREE-LEVEL / NO-LOOP TENSIONS & FAILS (EXPOSING MISSING QCD LOOPS & CONFINEMENT!) ---")
    IO.print(fmt_row(v_bes_tree(),    "BARE", "BES II R(2.60 GeV) tree R_3   ", "2     ", "2.218 +/- 0.091 (QCD loop OPEN!)"))
    IO.print(fmt_row(v_cleo_tree(),   "BARE", "CLEO III R(6.96 GeV) tree R_4 ", "10/3  ", "3.597 +/- 0.069 (QCD loop OPEN!)"))
    IO.print(fmt_row(v_petra_tree(),  "BARE", "PETRA R(34 GeV) tree R_5      ", "11/3  ", "3.880 +/- 0.030 (QCD loop OPEN!)"))
    IO.print(fmt_row(v_r_tau_tree(),  "BARE", "PDG R_tau tree N_c = 3        ", "3     ", "3.640 +/- 0.013 (QCD loops OPEN!)"))
    IO.print(fmt_row(v_bare_proton(), "BARE", "PDG proton vs bare quarks     ", "8.99  ", "938.272 +/- 0.001 (>99% binding OPEN!)"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (3/3 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_rtau_nc1(), "NC1 ", "Colorless N_c = 1 R_tau       ", "1     ", "3.640 +/- 0.013"))
    IO.print(fmt_row(v_nc_gapless_ym(),"NC2","Gapless pure SU(3) M(0++) = 0 ", "0     ", "1.653 +/- 0.026"))
    IO.print(fmt_row(v_nc_petra_nc1(),"NC3 ","Colorless N_c = 1 R_5 = 11/9  ", "1.222 ", "3.880 +/- 0.030"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | Continuum 4D SU(3) Yang-Mills existence, string tension sigma > 0, & glueball mass gap (~1.65 GeV)")
    IO.print("OPEN    | B2  | Deriving 1-loop QCD beta_0 asymptotic freedom & (1 + alpha_s/pi) gluon radiation from kernel/")
    IO.print("OPEN    | B3  | Strong scale alpha_s(M_Z) = 0.1180 (Lambda_QCD), theta_QCD = 0, & non-perturbative hadron spectrum")
    IO.print("======================================================================================================")
