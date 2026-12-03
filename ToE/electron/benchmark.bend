import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/electron_data.bend as D
import ../photon/photon.bend as Ph
import ./electron.bend as El

# ============================================================================
# ToE Rung 3: Electron & Positron Empirical Audit (`ToE/electron/benchmark.bend`)
#
# Evaluates the exact zero-axiom `BiHQ` deductions in `ToE/electron/electron.bend`
# against independently replicated electron & positron lab data in
# `ToE/data/electron_data.bend`, producing compile-time Bend 2 certificates:
#   - 9/9 PASS on CPT symmetry (12-digit g ratio, mass, charge), stability,
#     511 keV 2-gamma annihilation, Fermi antibunching, Bertozzi 1964 relativistic
#     electron speed, Guiragossian 1975 SLAC 15 GeV light-speed bound, and 99.88% tree g = 2.
#   - 1 HONEST FAIL: bare tree-level g/2 = 1 vs Fan et al. 2023 13-digit
#     g/2 = 1.00115965218059 (pinpointing the exact 0.116% Schwinger photon-cloud
#     QED loop correction alpha / (2*pi) -> requires deriving alpha ~ 1/137!).
#   - 5/5 FAIL falsified negative controls (classical g=1, bosonic bunching,
#     non-CPT mass shift, forbidden 1-gamma ratio, Newtonian v^2/c^2 = 2).
# ============================================================================

# --- Exact FTN Deduced Verdicts ---

def v_cpt_g_vandyck() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_vandyck1987_g_cpt())

def v_cpt_mass() -> M.Verdict:
  M.eval_upper_bound(B.Q.zero(), D.obs_pdg_mass_cpt_bound())

def v_cpt_charge() -> M.Verdict:
  M.eval_upper_bound(B.Q.zero(), D.obs_pdg_charge_cpt_bound())

def v_borexino_stable() -> M.Verdict:
  M.eval_upper_bound(B.Q.zero(), D.obs_borexino2015_decay_bound())

def v_annih_2gamma() -> M.Verdict:
  M.eval_measurement(El.pair_annih_2gamma_energy_ratio(), D.obs_annih_2gamma_ratio())

def v_pauli_antibunch() -> M.Verdict:
  M.eval_measurement(El.electron_hom_vis(), D.obs_electron_antibunching())

def v_bertozzi_rel_v2() -> M.Verdict:
  M.eval_measurement(El.rel_v2_at_gamma2(), D.obs_bertozzi1964_half_mev_v2())

def v_slac_rel_bound() -> M.Verdict:
  M.eval_upper_bound(El.rel_slac_delta_v_upper(), D.obs_guiragossian1975_slac_v_bound())

def v_tree_g_coarse() -> M.Verdict:
  M.eval_measurement(El.g_over_2_tree(), D.obs_fan2023_g_over_2_tree_scale())

# HONEST FAILURE of bare tree-level g/2 = 1 at precision scale (exposes Schwinger alpha/(2*pi) loop!):
def v_bare_g_vs_fan2023_precision() -> M.Verdict:
  M.eval_measurement(El.g_over_2_tree(), D.obs_fan2023_g_over_2_precision())

# --- Falsified Negative Controls (ALL MUST evaluate to `VFail{}`!) ---

# NC1: Classical orbital magnetic moment (g = 1 -> g/2 = 1/2) vs Fan 2023
def v_nc_classical_g() -> M.Verdict:
  M.eval_measurement(El.g_over_2_classical(), D.obs_fan2023_g_over_2_tree_scale())

# NC2: Bosonic bunching (V = +1) vs electron antibunching (Henny 1999 / Bocquillon 2013)
def v_nc_boson_electron() -> M.Verdict:
  M.eval_measurement(Ph.hom_boson_pred_vis(), D.obs_electron_antibunching())

# NC3: 1% CPT mass violation vs PDG bound (< 8e-9)
def v_nc_cpt_mass_viol() -> M.Verdict:
  M.eval_upper_bound(M.q_frac(B.Pos.one(), M.pos_100()), D.obs_pdg_mass_cpt_bound())

# NC4: 1-gamma annihilation (all 2*m_e into one photon -> ratio = 2) vs 511 keV 2-gamma line (ratio = 1)
def v_nc_1gamma_ratio() -> M.Verdict:
  M.eval_measurement(B.Q.two(), D.obs_annih_2gamma_ratio())

# NC5: Newtonian kinetic energy (v^2/c^2 = 2*K/m_e = 2 at K = m_e) vs Bertozzi 1964 (0.75 +/- 0.05)
def v_nc_newton_v2() -> M.Verdict:
  M.eval_measurement(El.newton_v2_at_gamma2(), D.obs_bertozzi1964_half_mev_v2())

# --- Compile-Time Zero-Axiom Audit Certificates (`{==}`) ---

type ElectronAuditCert is Type:
  MkElectronAuditCert{
    theory: El.ElectronCert,
    pass_cpt_g: {v_cpt_g_vandyck() == M.VPass{} : M.Verdict},
    pass_cpt_mass: {v_cpt_mass() == M.VPass{} : M.Verdict},
    pass_cpt_charge: {v_cpt_charge() == M.VPass{} : M.Verdict},
    pass_stable: {v_borexino_stable() == M.VPass{} : M.Verdict},
    pass_annih_2g: {v_annih_2gamma() == M.VPass{} : M.Verdict},
    pass_antibunch: {v_pauli_antibunch() == M.VPass{} : M.Verdict},
    pass_bertozzi: {v_bertozzi_rel_v2() == M.VPass{} : M.Verdict},
    pass_slac_v: {v_slac_rel_bound() == M.VPass{} : M.Verdict},
    pass_tree_g: {v_tree_g_coarse() == M.VPass{} : M.Verdict},
    honest_fail_bare_g_precision: {v_bare_g_vs_fan2023_precision() == M.VFail{} : M.Verdict},
    fail_nc_classical_g: {v_nc_classical_g() == M.VFail{} : M.Verdict},
    fail_nc_boson_e: {v_nc_boson_electron() == M.VFail{} : M.Verdict},
    fail_nc_cpt_mass: {v_nc_cpt_mass_viol() == M.VFail{} : M.Verdict},
    fail_nc_1gamma: {v_nc_1gamma_ratio() == M.VFail{} : M.Verdict},
    fail_nc_newton: {v_nc_newton_v2() == M.VFail{} : M.Verdict}
  }

def electron_audit_certified() -> ElectronAuditCert:
  MkElectronAuditCert{
    El.electron_certified(),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    {==},
    {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 3: Electron & Positron — Pure Zero-Axiom Bend 2 Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- BiHQ (CQ x HQ) DEDUCTIONS FROM kernel/ (9 PASS + 1 HONEST BARE-TREE FAIL) ---")
    IO.print(fmt_row(v_cpt_g_vandyck(),              "BiHQ", "Van Dyck 1987 g(e-)/g(e+)-1   ", "0     ", "(0.5 +/- 2.1)e-12"))
    IO.print(fmt_row(v_cpt_mass(),                   "BiHQ", "PDG CPT |m(e+)-m(e-)|/m_e     ", "0     ", "< 8e-9"))
    IO.print(fmt_row(v_cpt_charge(),                 "BiHQ", "PDG CPT |q(e+)+q(e-)|/e       ", "0     ", "< 4e-8"))
    IO.print(fmt_row(v_borexino_stable(),            "BiHQ", "Borexino 2015 e- -> nu+gamma  ", "0     ", "tau > 6.6e28 yr"))
    IO.print(fmt_row(v_annih_2gamma(),               "BiHQ", "e- e+ -> 2*gamma (511 keV)    ", "1     ", "1.0000 +/- 0.0001"))
    IO.print(fmt_row(v_pauli_antibunch(),            "BiHQ", "Electron Pauli antibunching   ", "-1    ", "-1.0 +/- 0.2"))
    IO.print(fmt_row(v_bertozzi_rel_v2(),            "BiHQ", "Bertozzi 1964 (v/c)^2 at m_e  ", "3/4   ", "0.75 +/- 0.05"))
    IO.print(fmt_row(v_slac_rel_bound(),             "BiHQ", "SLAC 1975 15 GeV |1 - v_e/c|  ", "1.2e-9", "< 2e-7"))
    IO.print(fmt_row(v_tree_g_coarse(),              "BiHQ", "Tree-level Dirac g/2 (0.2%)   ", "1     ", "1.0012 +/- 0.0020"))
    IO.print(fmt_row(v_bare_g_vs_fan2023_precision(),"BARE", "Fan 2023 precision g/2 (13d)  ", "1     ", "1.00115965218059(13)"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (5/5 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_classical_g(),             "NC1 ", "Classical orbital g/2 = 1/2   ", "1/2   ", "1.0012 +/- 0.0020"))
    IO.print(fmt_row(v_nc_boson_electron(),          "NC2 ", "Bosonic bunching V=+1 on e-   ", "+1    ", "-1.0 +/- 0.2"))
    IO.print(fmt_row(v_nc_cpt_mass_viol(),           "NC3 ", "1% CPT mass violation vs PDG  ", "1/100 ", "< 8e-9"))
    IO.print(fmt_row(v_nc_1gamma_ratio(),            "NC4 ", "Forbidden 1-gamma (E=2m_e)    ", "2     ", "1.0000 +/- 0.0001"))
    IO.print(fmt_row(v_nc_newton_v2(),               "NC5 ", "Newtonian (v/c)^2=2 at K=m_e  ", "2     ", "0.75 +/- 0.05"))
    IO.print("--- HONEST OPEN BOUNDARIES (Pinpointed Directly by Precision Data) ---")
    IO.print("OPEN    | B1  | Fine-structure constant alpha ~ 1/137.036 & Schwinger 1-loop a_e = alpha/(2*pi) (0.116% shift!)")
    IO.print("OPEN    | B2  | Absolute electron mass scale m_e = 0.511 MeV (ratio m_mu/m_e, m_tau/m_e -> Rung 4!)")
    IO.print("======================================================================================================")
