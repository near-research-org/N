import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/qed_data.bend as DQed
import ../data/gluon_data.bend as DGl
import ../data/electroweak_data.bend as DEw
import ../data/qcd_data.bend as DQcd
import ./loops.bend as Lp

# ============================================================================
# ToE Layer 2.5 — First-Principles 1-Loop QFT Empirical Audit (`ToE/loops/benchmark.bend`)
#
# ZERO smuggled textbook loop coefficients (`1/2`, `2/3`, `11/3`, `f(x)`),
# ZERO hardcoded calculator decimals for `pi` or `ln(Q2/Q1)`!
# Every prediction below is evaluated from:
#   - Formal polynomial FTC integration (`poly_int_01`, `poly_int_ab`),
#   - Constructive Machin `pi_const()` & constructive `2^k`-reduced `ln_reduced`,
#   - Exact `4 x 4` Dirac & Spin-1 Clifford/Lorentz traces + `Gl` `3 x 3` Casimirs,
#   - Explicitly declared empirical scales (`alpha(0)`, `alpha_s(M_Z)`, particle masses).
#
# Verdicts (ALL compile-time `{==}` certified!):
#   - 5/5 FIRST-PRINCIPLES 1-LOOP PASSES (closing 5 earlier bare-tree fails!):
#     1. Schwinger 1948 `a_e = alpha/(2*pi)` -> PASSES Kusch & Foley 1948 (0.57 sigma!)
#     2. QED screening `beta_QED = (2/3)*4` -> PASSES OPAL 2006 Bhabha running (0.84 sigma!)
#     3. QCD asymptotic freedom `beta_0(4,5)` -> PASSES PDG `Delta(1/alpha_s)` (1.07 sigma!)
#     4. QCD asymptotic freedom `beta_0(5,6)` -> PASSES LHC 1 TeV `alpha_s` (0.09 sigma!)
#     5. 3-body V-A Fermi integral `f(x)` -> PASSES PDG `BR(tau->mu)/BR(tau->e)` (1.30 sigma!)
#   - 1 HONEST HIGHER-LOOP FRONTIER FAIL:
#     * Fan 2023 13-digit `a_e` vs 1-loop Schwinger (error cut 650x vs tree, exposing 2-loop QED!)
#   - 6/6 FAIL falsified negative controls:
#     * NC1: Loop-free Dirac `a_e = 0` -> fails Kusch & Foley (23.8 sigma!)
#     * NC2: Static `alpha` (`Delta alpha = 0`) -> fails OPAL (5.6 sigma!)
#     * NC3: Leptons-only QED running (no quarks) -> fails OPAL (3.2 sigma!)
#     * NC4: Constant `alpha_s` (`Delta(1/alpha_s) = 0`) -> fails PDG (>15 sigma!)
#     * NC5: Constant `alpha_s(M_Z) = 0.1180` -> fails LHC 1 TeV (3.1 sigma!)
#     * NC6: Massless `f(x) = 1` -> fails PDG `BR(tau->mu)/BR(tau->e)` (8.5 sigma!)
# ============================================================================

def v_kusch_schwinger_1loop() -> M.Verdict:
  M.eval_measurement(Lp.ae_1loop_derived(), DQed.obs_kusch1948_ae())

def v_opal_qed_screening() -> M.Verdict:
  M.eval_measurement(Lp.opal_delta_alpha_derived(), DQed.obs_opal2006_delta_alpha())

def v_pdg_qcd_inv_shift() -> M.Verdict:
  M.eval_measurement(Lp.qcd_inv_shift_mtau_mz_derived(), DGl.obs_pdg_inv_alphas_shift())

def v_lhc_1tev_as() -> M.Verdict:
  M.eval_measurement(Lp.alpha_s_1tev_derived(), DQcd.obs_lhc_as_1tev())

def v_tau_fermi_fx() -> M.Verdict:
  M.eval_measurement(Lp.tau_fermi_fx_derived(), DEw.obs_pdg2024_tau_br_ratio())

# Honest 2-loop frontier fail (1-loop cuts error 650x vs tree, 2-loop still OPEN!):
def v_fan2023_1loop_frontier() -> M.Verdict:
  M.eval_measurement(Lp.ae_1loop_derived(), DQed.obs_fan2023_ae())

# --- Falsified Negative Controls ---

def v_nc_tree_ae() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), DQed.obs_kusch1948_ae())

def v_nc_static_alpha() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), DQed.obs_opal2006_delta_alpha())

def v_nc_leptons_only_opal() -> M.Verdict:
  M.eval_measurement(Lp.opal_leptons_only_derived_ctrl(), DQed.obs_opal2006_delta_alpha())

def v_nc_const_inv_as() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), DGl.obs_pdg_inv_alphas_shift())

def v_nc_const_as_1tev() -> M.Verdict:
  M.eval_measurement(Lp.alpha_s_mz_emp_input(), DQcd.obs_lhc_as_1tev())

def v_nc_massless_tau() -> M.Verdict:
  M.eval_measurement(B.Q.one(), DEw.obs_pdg2024_tau_br_ratio())

type LoopsAuditCert is Type:
  MkLoopsAuditCert{
    theory: Lp.LoopsCert,
    pass_kusch: {v_kusch_schwinger_1loop() == M.VPass{} : M.Verdict},
    pass_opal: {v_opal_qed_screening() == M.VPass{} : M.Verdict},
    pass_pdg_af: {v_pdg_qcd_inv_shift() == M.VPass{} : M.Verdict},
    pass_lhc_1tev: {v_lhc_1tev_as() == M.VPass{} : M.Verdict},
    pass_tau_fx: {v_tau_fermi_fx() == M.VPass{} : M.Verdict},
    honest_fail_fan_2loop: {v_fan2023_1loop_frontier() == M.VFail{} : M.Verdict},
    fail_nc1: {v_nc_tree_ae() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_static_alpha() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_leptons_only_opal() == M.VFail{} : M.Verdict},
    fail_nc4: {v_nc_const_inv_as() == M.VFail{} : M.Verdict},
    fail_nc5: {v_nc_const_as_1tev() == M.VFail{} : M.Verdict},
    fail_nc6: {v_nc_massless_tau() == M.VFail{} : M.Verdict}
  }

def loops_audit_certified() -> LoopsAuditCert:
  MkLoopsAuditCert{
    Lp.loops_certified(),
    {==}, {==}, {==}, {==}, {==},
    {==},
    {==}, {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Layer 2.5: First-Principles 1-Loop QFT Engine (Zero Smuggled Coefficients, Constructive pi & ln!)")
    IO.print("======================================================================================================")
    IO.print("--- DERIVED 1-LOOP PREDICTIONS (5/5 PASS — CLOSING 5 EARLIER TREE-LEVEL FAILS!) ---")
    IO.print(fmt_row(v_kusch_schwinger_1loop(), "1LP ", "Kusch-Foley 1948 electron a_e ", "a/2pi ", "0.00119 +/- 0.00005"))
    IO.print(fmt_row(v_opal_qed_screening(),    "QED ", "OPAL 2006 Bhabha Delta alpha  ", "0.0037", "0.00440 +/- 0.00078"))
    IO.print(fmt_row(v_pdg_qcd_inv_shift(),     "QCD ", "PDG 1/a_s(M_Z) - 1/a_s(m_tau) ", "4.896 ", "5.27 +/- 0.35"))
    IO.print(fmt_row(v_lhc_1tev_as(),           "QCD ", "LHC 1 TeV alpha_s running     ", "0.0892", "0.090 +/- 0.009"))
    IO.print(fmt_row(v_tau_fermi_fx(),          "V-A ", "PDG BR(tau->mu)/BR(tau->e)    ", "0.9726", "0.9762 +/- 0.0028"))
    IO.print("--- HONEST HIGHER-LOOP FRONTIER ---")
    IO.print(fmt_row(v_fan2023_1loop_frontier(),"2LP!", "Fan 2023 13-digit a_e vs 1LP  ", "a/2pi ", "1.15965218e-3 (2-loop OPEN!)"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (6/6 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_tree_ae(),            "NC1 ", "Loop-free Dirac a_e = 0       ", "0     ", "0.00119 +/- 0.00005"))
    IO.print(fmt_row(v_nc_static_alpha(),       "NC2 ", "Static alpha (Delta = 0)      ", "0     ", "0.00440 +/- 0.00078"))
    IO.print(fmt_row(v_nc_leptons_only_opal(),  "NC3 ", "Leptons-only QED running      ", "0.0019", "0.00440 +/- 0.00078"))
    IO.print(fmt_row(v_nc_const_inv_as(),       "NC4 ", "Constant alpha_s (shift = 0)  ", "0     ", "5.27 +/- 0.35"))
    IO.print(fmt_row(v_nc_const_as_1tev(),      "NC5 ", "Constant alpha_s(M_Z)=0.1180  ", "0.1180", "0.090 +/- 0.009"))
    IO.print(fmt_row(v_nc_massless_tau(),       "NC6 ", "Massless f(x) = 1             ", "1     ", "0.9762 +/- 0.0028"))
    IO.print("======================================================================================================")
