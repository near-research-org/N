import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/top_quark_data.bend as D
import ../bottom_quark/bottom_quark.bend as Bt
import ./top_quark.bend as Tp

# ============================================================================
# ToE Rung 15: Top Quark (`t` & `t_bar`) Empirical Audit (`ToE/top_quark/benchmark.bend`)
#
# Zero underived QFT loop formulas or Feynman spinor decay rates!
#   - 3/3 PASS on genuinely deduced structural predictions:
#     * ATLAS top electric charge Q_t = +2/3 (0.32 sigma!)
#     * ATLAS+CMS pure left-handed W-helicity F_R = 0 (1.14 sigma!)
#     * ATLAS+CMS Run 2 top-Higgs mass-proportional coupling kappa_t = 1 (0.08 sigma!)
#   - 1 HONEST TREE-LEVEL FAIL:
#     * Bare tree R_b = 0.2197 vs LEP+SLD 0.21629 +/- 0.00066 (5.2 sigma —
#       remains OPEN until 1-loop top Z b b vertex is genuinely derived from kernel/!)
#   - 3/3 FAIL falsified negative controls:
#     * NC1: Exotic top charge Q_t = -4/3 -> fails ATLAS (24 sigma!)
#     * NC2: Parity-symmetric V coupling (F_R = 1/3) -> fails ATLAS+CMS (>45 sigma!)
#     * NC3: Zero top Yukawa (kappa_t = 0) -> fails LHC Run 2 (8.25 sigma!)
# ============================================================================

def v_top_charge() -> M.Verdict:
  M.eval_measurement(Tp.q_t(), D.obs_atlas2013_top_charge())

def v_w_fr() -> M.Verdict:
  M.eval_measurement(Tp.fr_pred(), D.obs_lhc2020_w_fr())

def v_kappa_t() -> M.Verdict:
  M.eval_measurement(Tp.kappa_t_pred(), D.obs_lhc_kappa_t())

# HONEST FAIL: bare tree R_b without an underived 1-loop top vertex formula!
def v_rb_tree_unclosed() -> M.Verdict:
  M.eval_measurement(Bt.rb_tree_pred(), D.obs_lep_rb_retest())

def v_nc_exotic_qt() -> M.Verdict:
  M.eval_measurement(Tp.exotic_qt_ctrl(), D.obs_atlas2013_top_charge())

def v_nc_parity_fr() -> M.Verdict:
  M.eval_measurement(Tp.parity_fr_ctrl(), D.obs_lhc2020_w_fr())

def v_nc_zero_kt() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_lhc_kappa_t())

type TopQuarkAuditCert is Type:
  MkTopQuarkAuditCert{
    theory: Tp.TopQuarkCert,
    pass_qt: {v_top_charge() == M.VPass{} : M.Verdict},
    pass_fr: {v_w_fr() == M.VPass{} : M.Verdict},
    pass_kappa_t: {v_kappa_t() == M.VPass{} : M.Verdict},
    honest_fail_rb_tree: {v_rb_tree_unclosed() == M.VFail{} : M.Verdict},
    fail_nc1: {v_nc_exotic_qt() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_parity_fr() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_zero_kt() == M.VFail{} : M.Verdict}
  }

def top_quark_audit_certified() -> TopQuarkAuditCert:
  MkTopQuarkAuditCert{
    Tp.top_quark_certified(),
    {==}, {==}, {==},
    {==},
    {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 15: Top Quark (t & t_bar) — Pure Zero-Axiom Bend 2 Audit (Zero Smuggled Loop Formulas)")
    IO.print("======================================================================================================")
    IO.print("--- Q_t=+2/3 + F_R=0 + kappa_t=1 (3 PASS + 1 HONEST TREE-LEVEL R_b FAIL) ---")
    IO.print(fmt_row(v_top_charge(),       "ANOM", "ATLAS 2013 top charge Q_t     ", "+2/3  ", "0.64 +/- 0.082"))
    IO.print(fmt_row(v_w_fr(),             "CHIR", "ATLAS+CMS t->Wb helicity F_R  ", "0     ", "-0.008 +/- 0.007"))
    IO.print(fmt_row(v_kappa_t(),          "HIGG", "ATLAS+CMS Run 2 kappa_t       ", "1     ", "0.99 +/- 0.12"))
    IO.print(fmt_row(v_rb_tree_unclosed(), "BARE", "LEP R_b (tree, no loop yet)   ", "0.2197", "0.21629 +/- 0.00066"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (3/3 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_exotic_qt(),     "NC1 ", "Exotic top charge Q_t = -4/3  ", "-4/3  ", "0.64 +/- 0.082"))
    IO.print(fmt_row(v_nc_parity_fr(),     "NC2 ", "Parity-sym V coupling F_R=1/3 ", "1/3   ", "-0.008 +/- 0.007"))
    IO.print(fmt_row(v_nc_zero_kt(),       "NC3 ", "Zero top Yukawa kappa_t = 0   ", "0     ", "0.99 +/- 0.12"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | Spinor decay amplitudes F_0/F_L, width Gamma_t, and 1-loop Delta_rho / R_b not yet derived from kernel/")
    IO.print("OPEN    | B2  | Top-quark mass m_t = 172.52 GeV (y_t ~ 0.99) + CKM CP phase delta_CKM")
    IO.print("======================================================================================================")
