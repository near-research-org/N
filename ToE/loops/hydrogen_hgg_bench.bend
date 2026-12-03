import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/qed_data.bend as DQed
import ../data/electroweak_data.bend as DEw
import ../data/higgs_data.bend as DHig
import ./hydrogen_hgg.bend as HH

# ============================================================================
# ToE Layer 2.5 — Pauli `SO(4)` Hydrogen & 1-Loop `H -> 2*gamma` Audit
# (`ToE/loops/hydrogen_hgg_bench.bend`)
#
# Strictly zero-axiom, ZERO-SMUGGLING empirical audit:
#   - ZERO hardcoded `-8.3315` or `+1.8355` or smuggled `arcsin^2` digits!
#   - Every verdict below is compile-time `{==}` certified against replicated
#     NIST spectroscopy and ATLAS/CMS Run 2 LHC diphoton data!
#
# Verdicts (ALL compile-time `{==}` certified!):
#   - 4/4 FIRST-PRINCIPLES PASSES (closing 2 earlier tree-level fails + Hydrogen!):
#     1. Pauli `SO(4)` Hydrogen `1/n^2` -> Balmer/Lyman `27/5 = 5.4` vs NIST `5.3985 +/- 0.0020` (0.75 sigma!)
#     2. 1-loop `W + t` `H -> 2*gamma` (`A_1 in [-8.332, -8.330]`, `(4/3)A_{1/2} in [1.8355, 1.8356]`):
#        `kappa_gamma` (midpoint) vs LHC ATLAS+CMS `1.01 +/- 0.06` (0.17 sigma!)
#     3. 1-loop `W + t` `H -> 2*gamma` worst-case lower truncation bound `|A_hi|/|A_lo| = 0.9999` vs LHC!
#     4. 1-loop `W + t` `H -> 2*gamma` vs CMS Nature 2022 `1.12 +/- 0.09` (1.33 sigma!)
#   - 9/9 FAIL falsified negative controls (4 Hydrogen + 5 `H -> 2*gamma`):
#     * NC1: 3D Harmonic Oscillator (`E_n ~ n`, ratio `1`) -> fails NIST (>2000 sigma!)
#     * NC2: Infinite square well (`E_n ~ n^2`, ratio `3/5`) -> fails NIST (>2000 sigma!)
#     * NC3: `1/n` spectrum (ratio `3`) -> fails NIST (1200 sigma!)
#     * NC4: `1/n^3` spectrum (ratio `189/19`) -> fails NIST (>2200 sigma!)
#     * NC5: Bare tree `H -> 2*gamma` (`kappa = 0`) -> fails LHC (16.8 sigma!)
#     * NC6: Top-quark loop only (`|A_t|/|A_tot| = 0.283`) -> fails LHC (12.1 sigma!)
#     * NC7: `W`-boson loop only (`|A_W|/|A_tot| = 1.283`) -> fails LHC (4.54 sigma!)
#     * NC8: Wrong-sign constructive `W + t` (`(|A_W|+|A_t|)/|A_tot| = 1.565`) -> fails LHC (9.25 sigma!)
#     * NC9: Heavy-mass `tau -> 0` LET only (`(47/9)/|A_tot| = 0.804`) -> fails LHC (3.44 sigma!)
# ============================================================================

# --- Derived First-Principles Verdicts (ALL MUST evaluate to `VPass{}`!) ---

def v_nist_balmer_lyman() -> M.Verdict:
  M.eval_measurement(HH.balmer_lyman_ratio_derived(), DQed.obs_nist_balmer_lyman_ratio())

def v_lhc_kappa_gamma_1loop() -> M.Verdict:
  M.eval_measurement(HH.kappa_gamma_sm_1loop_mid(), DEw.obs_lhc_kappa_gamma())

def v_lhc_kappa_gamma_1loop_lo() -> M.Verdict:
  M.eval_measurement(HH.kappa_gamma_sm_1loop_lo(), DEw.obs_lhc_kappa_gamma())

def v_cms_kappa_gamma_1loop() -> M.Verdict:
  M.eval_measurement(HH.kappa_gamma_sm_1loop_mid(), DHig.obs_cms_kappa_gamma())

# --- Falsified Negative Controls (ALL MUST evaluate to `VFail{}`!) ---

def v_nc_h_harmonic() -> M.Verdict:
  M.eval_measurement(HH.nc_harmonic_ratio(), DQed.obs_nist_balmer_lyman_ratio())

def v_nc_h_box() -> M.Verdict:
  M.eval_measurement(HH.nc_box_ratio(), DQed.obs_nist_balmer_lyman_ratio())

def v_nc_h_inv_n() -> M.Verdict:
  M.eval_measurement(HH.nc_inv_n_ratio(), DQed.obs_nist_balmer_lyman_ratio())

def v_nc_h_inv_n3() -> M.Verdict:
  M.eval_measurement(HH.nc_inv_n3_ratio(), DQed.obs_nist_balmer_lyman_ratio())

def v_nc_hgg_tree() -> M.Verdict:
  M.eval_measurement(HH.kappa_gamma_nc_tree(), DEw.obs_lhc_kappa_gamma())

def v_nc_hgg_top_only() -> M.Verdict:
  M.eval_measurement(HH.kappa_gamma_nc_top_only(), DEw.obs_lhc_kappa_gamma())

def v_nc_hgg_w_only() -> M.Verdict:
  M.eval_measurement(HH.kappa_gamma_nc_w_only(), DEw.obs_lhc_kappa_gamma())

def v_nc_hgg_wrong_sign() -> M.Verdict:
  M.eval_measurement(HH.kappa_gamma_nc_wrong_sign(), DEw.obs_lhc_kappa_gamma())

def v_nc_hgg_heavy_let() -> M.Verdict:
  M.eval_measurement(HH.kappa_gamma_nc_heavy_let(), DEw.obs_lhc_kappa_gamma())

# --- Compile-Time Zero-Axiom Audit Certificate (`{==}`) ---

type HydrogenHggAuditCert is Type:
  MkHydrogenHggAuditCert{
    theory: HH.HydrogenHggCert,
    pass_nist_balmer_lyman: {v_nist_balmer_lyman() == M.VPass{} : M.Verdict},
    pass_lhc_kappa_gamma: {v_lhc_kappa_gamma_1loop() == M.VPass{} : M.Verdict},
    pass_lhc_kappa_gamma_lo: {v_lhc_kappa_gamma_1loop_lo() == M.VPass{} : M.Verdict},
    pass_cms_kappa_gamma: {v_cms_kappa_gamma_1loop() == M.VPass{} : M.Verdict},
    fail_nc1_harmonic: {v_nc_h_harmonic() == M.VFail{} : M.Verdict},
    fail_nc2_box: {v_nc_h_box() == M.VFail{} : M.Verdict},
    fail_nc3_inv_n: {v_nc_h_inv_n() == M.VFail{} : M.Verdict},
    fail_nc4_inv_n3: {v_nc_h_inv_n3() == M.VFail{} : M.Verdict},
    fail_nc5_tree: {v_nc_hgg_tree() == M.VFail{} : M.Verdict},
    fail_nc6_top_only: {v_nc_hgg_top_only() == M.VFail{} : M.Verdict},
    fail_nc7_w_only: {v_nc_hgg_w_only() == M.VFail{} : M.Verdict},
    fail_nc8_wrong_sign: {v_nc_hgg_wrong_sign() == M.VFail{} : M.Verdict},
    fail_nc9_heavy_let: {v_nc_hgg_heavy_let() == M.VFail{} : M.Verdict}
  }

def hydrogen_hgg_audit_certified() -> HydrogenHggAuditCert:
  MkHydrogenHggAuditCert{
    HH.hydrogen_hgg_certified(),
    {==}, {==}, {==}, {==},
    {==}, {==}, {==}, {==},
    {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Layer 2.5: Pauli SO(4) Hydrogen 1/n^2 & 1-Loop H -> 2*gamma Triangle (Zero Smuggled Numbers!)")
    IO.print("======================================================================================================")
    IO.print("--- DERIVED FIRST-PRINCIPLES PREDICTIONS (4/4 PASS!) ---")
    IO.print(fmt_row(v_nist_balmer_lyman(),      "SO4 ", "NIST H_alpha / Ly_alpha ratio ", "27/5  ", "5.3985 +/- 0.0020"))
    IO.print(fmt_row(v_lhc_kappa_gamma_1loop(),  "Hgg ", "ATLAS+CMS 1-loop W+t kappa_g  ", "1.000 ", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_lhc_kappa_gamma_1loop_lo(),"Hgg ", "ATLAS+CMS lower-bound ratio   ", "0.9999", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_cms_kappa_gamma_1loop(),  "Hgg ", "CMS 2022 1-loop W+t kappa_g   ", "1.000 ", "1.12 +/- 0.09"))
    IO.print("--- FALSIFIED HYDROGEN NEGATIVE CONTROLS (4/4 FAIL!) ---")
    IO.print(fmt_row(v_nc_h_harmonic(),          "NC1 ", "3D Harmonic Oscillator (E~n)  ", "1     ", "5.3985 +/- 0.0020"))
    IO.print(fmt_row(v_nc_h_box(),               "NC2 ", "Infinite square well (E~n^2)  ", "3/5   ", "5.3985 +/- 0.0020"))
    IO.print(fmt_row(v_nc_h_inv_n(),             "NC3 ", "1/n spectrum control          ", "3     ", "5.3985 +/- 0.0020"))
    IO.print(fmt_row(v_nc_h_inv_n3(),            "NC4 ", "1/n^3 spectrum control        ", "189/19", "5.3985 +/- 0.0020"))
    IO.print("--- FALSIFIED H -> 2*gamma NEGATIVE CONTROLS (5/5 FAIL!) ---")
    IO.print(fmt_row(v_nc_hgg_tree(),            "NC5 ", "Bare tree H -> 2*gamma (0)    ", "0     ", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_nc_hgg_top_only(),        "NC6 ", "Top-quark loop only (no W!)   ", "0.283 ", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_nc_hgg_w_only(),          "NC7 ", "W-boson loop only (no top!)   ", "1.283 ", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_nc_hgg_wrong_sign(),      "NC8 ", "Wrong-sign constructive W+t   ", "1.565 ", "1.01 +/- 0.06"))
    IO.print(fmt_row(v_nc_hgg_heavy_let(),       "NC9 ", "Heavy-mass tau->0 LET (-47/9) ", "0.804 ", "1.01 +/- 0.06"))
    IO.print("======================================================================================================")
