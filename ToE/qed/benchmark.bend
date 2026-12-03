import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/qed_data.bend as D
import ./qed.bend as Qed

# ============================================================================
# ToE Layer 2 — Rung 16: QED Empirical Audit (`ToE/qed/benchmark.bend`)
#
# ZERO smuggled perturbative loop constants (`C_2`, `C_3`, Bethe log, Schwinger,
# OPAL log, positronium loop coefficients, or unproved Bohr `1/n^2` spectrum)!
#   - 1/1 PASS on genuinely proved Lorentz-kinematic Compton shift ratio:
#     * Compton (1923) Delta lambda(180)/Delta lambda(90) = 2 vs 2.00 +/- 0.03!
#   - 4 HONEST ZERO-LOOP / TREE-LEVEL FAILS (exposing missing QFT loop proofs!):
#     * Tree a_e = 0 vs Kusch & Foley (1948) 0.00119 +/- 0.00005 (23.8 sigma!)
#     * Tree a_e = 0 vs Fan et al. (2023) 0.00115965218059 (13-digit fail!)
#     * Tree static alpha (Delta alpha = 0) vs OPAL (2006) 0.00440 +/- 0.00078 (5.6 sigma!)
#     * Tree Dirac 2S-2P Lamb shift = 0 vs Lamb & Retherford (1947) 1000 +/- 100 MHz (10 sigma!)
#   - 2/2 FAIL falsified negative controls on Compton kinematics:
#     * NC1: Classical Thomson scattering (no shift -> ratio 0) -> fails Compton (66 sigma!)
#     * NC2: Angle-independent shift (ratio 1) -> fails Compton (33 sigma!)
# ============================================================================

def v_compton_ratio() -> M.Verdict:
  M.eval_measurement(Qed.compton_ratio_pred(), D.obs_compton1923_ratio())

# --- Honest Zero-Loop Tree-Level Fails (QFT Loop Integrals Not Derived From kernel/ Yet!) ---

def v_tree_ae_kusch() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_kusch1948_ae())

def v_tree_ae_fan() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_fan2023_ae())

def v_tree_static_opal() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_opal2006_delta_alpha())

def v_tree_dirac_lamb() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_lamb1947_shift_mhz())

# --- Falsified Negative Controls ---

def v_nc_thomson_zero() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_compton1923_ratio())

def v_nc_isotropic_one() -> M.Verdict:
  M.eval_measurement(B.Q.one(), D.obs_compton1923_ratio())

type QEDAuditCert is Type:
  MkQEDAuditCert{
    theory: Qed.QEDCert,
    pass_compton: {v_compton_ratio() == M.VPass{} : M.Verdict},
    honest_fail_kusch: {v_tree_ae_kusch() == M.VFail{} : M.Verdict},
    honest_fail_fan: {v_tree_ae_fan() == M.VFail{} : M.Verdict},
    honest_fail_opal: {v_tree_static_opal() == M.VFail{} : M.Verdict},
    honest_fail_lamb: {v_tree_dirac_lamb() == M.VFail{} : M.Verdict},
    fail_nc1: {v_nc_thomson_zero() == M.VFail{} : M.Verdict},
    fail_nc2: {v_nc_isotropic_one() == M.VFail{} : M.Verdict}
  }

def qed_audit_certified() -> QEDAuditCert:
  MkQEDAuditCert{
    Qed.qed_certified(),
    {==},
    {==}, {==}, {==}, {==},
    {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Layer 2 — Rung 16: QED (Local U(1) Gauge & Tree Kinematics — Zero Smuggled Loop Numbers)")
    IO.print("======================================================================================================")
    IO.print("--- GENUINELY PROVED KINEMATICS (1 PASS) + HONEST ZERO-LOOP TREE FAILS (4 FAIL) ---")
    IO.print(fmt_row(v_compton_ratio(),    "QED ", "Compton dL(180)/dL(90) ratio  ", "2     ", "2.00 +/- 0.03"))
    IO.print(fmt_row(v_tree_ae_kusch(),    "BARE", "Kusch-Foley 1948 tree a_e     ", "0     ", "0.00119 +/- 0.00005 (loops OPEN!)"))
    IO.print(fmt_row(v_tree_ae_fan(),      "BARE", "Fan 2023 13-digit tree a_e    ", "0     ", "1.15965218e-3 (loops OPEN!)"))
    IO.print(fmt_row(v_tree_static_opal(), "BARE", "OPAL 2006 static Delta alpha  ", "0     ", "0.00440 +/- 0.00078 (RG OPEN!)"))
    IO.print(fmt_row(v_tree_dirac_lamb(),  "BARE", "Lamb-Retherford 1947 2S-2P    ", "0     ", "1000 +/- 100 MHz (loops OPEN!)"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (2/2 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_thomson_zero(),  "NC1 ", "Classical Thomson shift = 0   ", "0     ", "2.00 +/- 0.03"))
    IO.print(fmt_row(v_nc_isotropic_one(), "NC2 ", "Isotropic shift ratio = 1     ", "1     ", "2.00 +/- 0.03"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | Bare fine-structure constant 1/alpha(0) = 137.035999206")
    IO.print("OPEN    | B2  | Perturbative QED loops (a_e, running alpha, Lamb shift, positronium rates) not yet derived from kernel/")
    IO.print("OPEN    | B3  | Quantum Coulomb 1/n^2 bound-state spectrum (Hydrogen Balmer/Lyman 27/5) not yet derived from kernel/")
    IO.print("======================================================================================================")
