import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/electroweak_data.bend as D
import ../up_quark/up_quark.bend as Up
import ./electroweak.bend as EW

# ============================================================================
# ToE Layer 2 — Rung 17: Unified Electroweak Audit (`ToE/electroweak/benchmark.bend`)
#
# ZERO smuggled 1-loop numbers (`Delta r`, `A_1(W)`, `A_{1/2}(t)`, `+0.00710`
# running, Fermi `f(x)`/`m^5`, or `1.038` QCD factor)!
#   - 1/1 PASS:
#     * LEP Z Gamma_inv / Gamma_ll = 5.967 vs 5.943 +/- 0.016 (1.53 sigma, pure proved Z g_L/g_R!)
#   - 1 HONEST TREE-LEVEL TENSION:
#     * Tree BR(W -> had) = 2/3 = 0.6667 vs PDG 0.6741 +/- 0.0027 (2.75 sigma — exposes missing QCD loops!)
#   - 3 HONEST TREE-LEVEL FAILS (exposing missing 1-loop EW & phase-space derivations!):
#     * Static s2w(M_Z) = 0.23153 vs SLAC E158 0.2397 +/- 0.0013 (6.3 sigma — EW running OPEN!)
#     * Tree H -> 2*gamma kappa_gamma = 0 vs LHC 1.01 +/- 0.06 (16.8 sigma — W/top loop OPEN!)
#     * Massless tree BR(tau->mu)/BR(tau->e) = 1 vs PDG 0.9762 +/- 0.0028 (8.5 sigma — phase space OPEN!)
#   - 3/3 FAIL falsified negative controls:
#     * NC1: Colorless N_c = 1 BR(W -> had) = 2/5 -> fails PDG (101 sigma!)
#     * NC2: 4th active neutrino N_nu = 4 -> fails LEP (126 sigma!)
#     * NC3: 2 active neutrinos N_nu = 2 -> fails LEP (123 sigma!)
# ============================================================================

def v_z_inv_ll() -> M.Verdict:
  M.eval_measurement(EW.z_inv_ll_3nu_pred(), D.obs_lep_z_inv_over_ll())

def v_w_br_had_tree() -> M.Verdict:
  M.eval_measurement(EW.w_br_had_tree(), D.obs_pdg2024_w_br_had())

# --- Honest Tree-Level Fails (1-Loop EW & Phase-Space Integrals Not Derived From kernel/ Yet!) ---

def v_tree_static_s2w_e158() -> M.Verdict:
  M.eval_measurement(Up.s2w_lep(), D.obs_e158_s2w_lowq2())

def v_tree_hgg_zero() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_lhc_kappa_gamma())

def v_tree_tau_br_massless() -> M.Verdict:
  M.eval_measurement(B.Q.one(), D.obs_pdg2024_tau_br_ratio())

# --- Falsified Negative Controls ---

def v_nc_w_nc1() -> M.Verdict:
  M.eval_measurement(EW.w_br_had_nc1_ctrl(), D.obs_pdg2024_w_br_had())

def v_nc_z_4nu() -> M.Verdict:
  M.eval_measurement(EW.z_inv_ll_4nu_ctrl(), D.obs_lep_z_inv_over_ll())

def v_nc_z_2nu() -> M.Verdict:
  M.eval_measurement(EW.z_inv_ll_2nu_ctrl(), D.obs_lep_z_inv_over_ll())

type ElectroweakAuditCert is Type:
  MkElectroweakAuditCert{
    theory: EW.ElectroweakCert,
    pass_z_inv: {v_z_inv_ll() == M.VPass{} : M.Verdict},
    tension_w_had_tree: {v_w_br_had_tree() == M.VTension{} : M.Verdict},
    honest_fail_e158: {v_tree_static_s2w_e158() == M.VFail{} : M.Verdict},
    honest_fail_hgg: {v_tree_hgg_zero() == M.VFail{} : M.Verdict},
    honest_fail_tau_br: {v_tree_tau_br_massless() == M.VFail{} : M.Verdict},
    fail_nc1: {v_nc_w_nc1() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_z_4nu() == M.VFail{} : M.Verdict},
    fail_nc3: {v_nc_z_2nu() == M.VFail{} : M.Verdict}
  }

def electroweak_audit_certified() -> ElectroweakAuditCert:
  MkElectroweakAuditCert{
    EW.electroweak_certified(),
    {==},
    {==},
    {==}, {==}, {==},
    {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Layer 2 — Rung 17: Unified Electroweak Force (Tree Algebra Only — Zero Smuggled Loop Numbers)")
    IO.print("======================================================================================================")
    IO.print("--- TREE W/Z CHANNEL DEDUCTIONS (1 PASS + 1 TENSION) + HONEST MISSING-LOOP FAILS (3 FAIL) ---")
    IO.print(fmt_row(v_z_inv_ll(),             "Z   ", "LEP Z Gamma_inv / Gamma_ll    ", "5.967 ", "5.943 +/- 0.016"))
    IO.print(fmt_row(v_w_br_had_tree(),        "W   ", "PDG BR(W -> had) tree 2/3     ", "0.6667", "0.6741 +/- 0.0027 (QCD loop OPEN!)"))
    IO.print(fmt_row(v_tree_static_s2w_e158(), "BARE", "SLAC E158 static s2w(M_Z)     ", "0.2315", "0.2397 +/- 0.0013 (EW RG OPEN!)"))
    IO.print(fmt_row(v_tree_hgg_zero(),        "BARE", "LHC H -> 2*gamma tree kappa   ", "0     ", "1.01 +/- 0.06 (W/t loop OPEN!)"))
    IO.print(fmt_row(v_tree_tau_br_massless(), "BARE", "PDG BR(tau->mu)/BR(e) tree=1  ", "1     ", "0.9762 +/- 0.0028 (f(x) OPEN!)"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (3/3 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_w_nc1(),             "NC1 ", "Colorless N_c=1 BR(W->had)    ", "0.400 ", "0.6741 +/- 0.0027"))
    IO.print(fmt_row(v_nc_z_4nu(),             "NC2 ", "4th active neutrino (N_nu=4)  ", "7.957 ", "5.943 +/- 0.016"))
    IO.print(fmt_row(v_nc_z_2nu(),             "NC3 ", "2 active neutrinos (N_nu=2)   ", "3.978 ", "5.943 +/- 0.016"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | 1-loop EW corrections (Delta r, s2w running, H->2*gamma, tau f(x) & m^5) not yet derived from kernel/")
    IO.print("OPEN    | B2  | Weak coupling g_2, Higgs VEV v = 246.22 GeV, & electroweak mixing angle origin")
    IO.print("======================================================================================================")
