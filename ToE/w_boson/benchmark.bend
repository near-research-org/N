import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/w_boson_data.bend as D
import ./w_boson.bend as W

# ============================================================================
# ToE Rung 6: W+ & W- Boson Empirical Audit (`ToE/w_boson/benchmark.bend`)
#
# Evaluates the exact zero-axiom `BiHQ` `SU(2)_L` deductions in
# `ToE/w_boson/w_boson.bend` against independently replicated W boson data in
# `ToE/data/w_boson_data.bend`, producing compile-time Bend 2 `{==}` certs:
#   - 4/4 PASS on LEP2 non-Abelian `kappa_gamma = g_W - 1 = 1`, ATLAS CPT
#     `m(W+) - m(W-) = 0`, ATLAS+CMS left-handed chirality `F_R = 0`, and
#     ATLAS 2021 W leptonic universality `BR(W->tau)/BR(W->mu) = 1`.
#   - 4/4 FAIL falsified negative controls:
#     * NC1: Non-gauge Proca vector boson (`kappa_gamma = 0`, `g_W = 1`) -> fails LEP2 (>23 sigma!)
#     * NC2: Parity-symmetric vector boson (`F_R = 1/3`) -> fails ATLAS+CMS (>45 sigma!)
#     * NC3: Massless 2-polarization photon model (`F_0 = 0`) -> fails ATLAS+CMS (>49 sigma!)
#     * NC4: 2x flavor-biased W coupling (`BR_tau/BR_mu = 2`) -> fails ATLAS 2021 (>75 sigma!)
# ============================================================================

# --- Exact FTN Deduced Verdicts ---

def v_lep2_kappa_gamma() -> M.Verdict:
  M.eval_measurement(W.kappa_gamma_tree(), D.obs_lep2_kappa_gamma())

def v_atlas_w_cpt_mass() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_atlas_w_mass_cpt())

def v_lhc_w_fr_chiral() -> M.Verdict:
  M.eval_measurement(W.w_helicity_fr_pred(), D.obs_lhc_w_helicity_fr())

def v_atlas_w_lfu() -> M.Verdict:
  M.eval_measurement(W.w_lfu_ratio_pred(), D.obs_atlas2021_w_tau_mu_univ())

# --- Falsified Negative Controls (ALL MUST evaluate to `VFail{}`!) ---

def v_nc_proca_kappa() -> M.Verdict:
  M.eval_measurement(W.kappa_gamma_proca_ctrl(), D.obs_lep2_kappa_gamma())

def v_nc_parity_fr() -> M.Verdict:
  M.eval_measurement(W.w_helicity_fr_parity_ctrl(), D.obs_lhc_w_helicity_fr())

def v_nc_massless_f0() -> M.Verdict:
  M.eval_measurement(W.massless_photon_f0_ctrl(), D.obs_lhc_w_helicity_f0())

def v_nc_2x_lfu() -> M.Verdict:
  M.eval_measurement(B.Q.two(), D.obs_atlas2021_w_tau_mu_univ())

# --- Compile-Time Zero-Axiom Audit Certificates (`{==}`) ---

type WBosonAuditCert is Type:
  MkWBosonAuditCert{
    theory: W.WBosonCert,
    pass_kappa: {v_lep2_kappa_gamma() == M.VPass{} : M.Verdict},
    pass_cpt_mass: {v_atlas_w_cpt_mass() == M.VPass{} : M.Verdict},
    pass_fr_chiral: {v_lhc_w_fr_chiral() == M.VPass{} : M.Verdict},
    pass_w_lfu: {v_atlas_w_lfu() == M.VPass{} : M.Verdict},
    fail_nc_proca: {v_nc_proca_kappa() == M.VFail{} : M.Verdict},
    fail_nc_parity: {v_nc_parity_fr() == M.VFail{} : M.Verdict},
    fail_nc_massless: {v_nc_massless_f0() == M.VFail{} : M.Verdict},
    fail_nc_2x_lfu: {v_nc_2x_lfu() == M.VFail{} : M.Verdict}
  }

def w_boson_audit_certified() -> WBosonAuditCert:
  MkWBosonAuditCert{
    W.w_boson_certified(),
    {==}, {==}, {==}, {==},
    {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 6: W+ & W- Bosons — Pure Zero-Axiom Bend 2 Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- SU(2)_L BiHQ DEDUCTIONS FROM kernel/ (4/4 PASS!) ---")
    IO.print(fmt_row(v_lep2_kappa_gamma(),   "SU2L", "LEP2 kappa_gamma (g_W - 1)    ", "1     ", "0.982 +/- 0.042"))
    IO.print(fmt_row(v_atlas_w_cpt_mass(),   "BiHQ", "ATLAS CPT m(W+) - m(W-) [GeV] ", "0     ", "-0.029 +/- 0.028"))
    IO.print(fmt_row(v_lhc_w_fr_chiral(),    "SU2L", "ATLAS+CMS right helicity F_R  ", "0     ", "-0.008 +/- 0.007"))
    IO.print(fmt_row(v_atlas_w_lfu(),        "STC ", "ATLAS 2021 BR(W->tau/mu)      ", "1     ", "0.992 +/- 0.013"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (4/4 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_proca_kappa(),     "NC1 ", "Non-gauge Proca kappa_gamma=0 ", "0     ", "0.982 +/- 0.042"))
    IO.print(fmt_row(v_nc_parity_fr(),       "NC2 ", "Parity-symmetric W (F_R=1/3)  ", "1/3   ", "-0.008 +/- 0.007"))
    IO.print(fmt_row(v_nc_massless_f0(),     "NC3 ", "Massless 2-pol photon (F_0=0) ", "0     ", "0.693 +/- 0.014"))
    IO.print(fmt_row(v_nc_2x_lfu(),          "NC4 ", "2x flavor bias BR_tau/BR_mu=2 ", "2     ", "0.992 +/- 0.013"))
    IO.print("--- HONEST OPEN BOUNDARIES ---")
    IO.print("OPEN    | B1  | Weak gauge coupling g_2 (~ 0.653) & Fermi scale G_F")
    IO.print("OPEN    | B2  | Absolute W mass scale m_W = 80.369 GeV (m_W = g_2*v/2 -> links to Z^0 & Higgs rungs!)")
    IO.print("======================================================================================================")
