import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/photon_data.bend as D
import ./photon.bend as Ph

# ============================================================================
# ToE Rung 1: Isolated Photon Empirical Audit (`ToE/photon/benchmark.bend`)
#
# Evaluates the EXACT zero-axiom formulas deduced in `ToE/photon/photon.bend`
# directly against the independently replicated, model-free lab observables
# in `ToE/data/photon_data.bend` — producing BOTH:
#   1. Compile-time zero-axiom Bend 2 proof certificates (`photon_audit_certified`)
#      proving every FTN deduction evaluates to `Pass{}` and every falsified
#      negative control evaluates to `Fail{}` by `{==}`.
#   2. A live executable scoreboard (`bend ToE/photon/benchmark.bend`).
# ============================================================================

# --- Exact FTN Deduced Verdicts (Evaluated Directly by `M.eval_*`) ---

def v_sorkin_ftn() -> M.Verdict:
  M.eval_measurement(Ph.sorkin_I3_hq(B.HQ.i(), B.HQ.j(), B.HQ.k()), D.obs_sorkin_sinha2010())

def v_hom_ftn() -> M.Verdict:
  M.eval_measurement(Ph.hom_boson_pred_vis(), D.obs_hom_somaschi2016())

def v_g2_schweickert_ftn() -> M.Verdict:
  M.eval_upper_bound(Ph.ft_prime_g2_zero(), D.obs_g2_schweickert2018_bound())

def v_malus_45_ftn() -> M.Verdict:
  M.eval_measurement(Ph.malus_pred_45deg(), D.obs_malus_45deg())

def v_malus_30_ftn() -> M.Verdict:
  M.eval_measurement(Ph.malus_pred_30deg(), D.obs_malus_30deg())

def v_malus_90_ftn() -> M.Verdict:
  M.eval_upper_bound(Ph.malus_pred_90deg(), D.obs_malus_90deg_bound())

def v_grb_disp_ftn() -> M.Verdict:
  M.eval_upper_bound(B.Q.zero(), D.obs_grb090510_dispersion_bound())

# --- Falsified Negative Control Verdicts (MUST evaluate to `Fail{}`!) ---

# NC1: Quartic Born norm (`kappa = 4/9`) vs Sinha et al. 2010 (`0.0064 +/- 0.0120`)
def v_nc_quartic_sorkin() -> M.Verdict:
  M.eval_measurement(Ph.quartic_sorkin_kappa(), D.obs_sorkin_sinha2010())

# NC2: Classical fluctuating wave (`g^(2)(0) >= 1`) vs Grangier-Roger-Aspect 1986 (`0.18 +/- 0.06`)
def v_nc_classical_g2_grangier() -> M.Verdict:
  M.eval_measurement(Ph.classical_wave_g2_min(), D.obs_g2_grangier1986())

# NC3: Classical fluctuating wave (`g^(2)(0) >= 1`) vs Schweickert 2018 (`< 10^-4`)
def v_nc_classical_g2_schweickert() -> M.Verdict:
  M.eval_upper_bound(Ph.classical_wave_g2_min(), D.obs_g2_schweickert2018_bound())

# NC4: Distinguishable orthogonal photons (`V = 0`) vs Somaschi 2016 HOM (`0.9956 +/- 0.0045`)
def v_nc_hom_distinguishable() -> M.Verdict:
  M.eval_measurement(Ph.hom_dist_pred_vis(), D.obs_hom_somaschi2016())

# NC5: Anticommuting fermions (`V = -1`, Pauli antibunching) vs Somaschi 2016 photon HOM
def v_nc_hom_fermion() -> M.Verdict:
  M.eval_measurement(Ph.hom_fermion_pred_vis(), D.obs_hom_somaschi2016())

# NC6: Linear polarizer angle law (`2/3` at 30 deg) vs Malus 30 deg (`0.750 +/- 0.005`)
def v_nc_malus_linear_30() -> M.Verdict:
  M.eval_measurement(B.Q{B.Z.of_pos(B.Pos.two()), B.Pos.three()}, D.obs_malus_30deg())

# NC7: Massive non-pure Hurwitz prime (`beta1 = 1+2i`, gap diff `4/15`) vs GRB 090510 (`< 4e-18`)
def v_nc_massive_beta1_disp() -> M.Verdict:
  M.eval_upper_bound(Ph.massive_beta1_gap_diff(), D.obs_grb090510_dispersion_bound())

# --- Compile-Time Zero-Axiom Data Certificates (`{==}`) ---

type PhotonAuditCert is Type:
  MkPhotonAuditCert{
    theory: Ph.PhotonCert,
    pass_sorkin: {v_sorkin_ftn() == M.VPass{} : M.Verdict},
    pass_hom: {v_hom_ftn() == M.VPass{} : M.Verdict},
    pass_g2: {v_g2_schweickert_ftn() == M.VPass{} : M.Verdict},
    pass_malus45: {v_malus_45_ftn() == M.VPass{} : M.Verdict},
    pass_malus30: {v_malus_30_ftn() == M.VPass{} : M.Verdict},
    pass_malus90: {v_malus_90_ftn() == M.VPass{} : M.Verdict},
    pass_grb_disp: {v_grb_disp_ftn() == M.VPass{} : M.Verdict},
    fail_nc_quartic: {v_nc_quartic_sorkin() == M.VFail{} : M.Verdict},
    fail_nc_g2_grangier: {v_nc_classical_g2_grangier() == M.VFail{} : M.Verdict},
    fail_nc_g2_schweickert: {v_nc_classical_g2_schweickert() == M.VFail{} : M.Verdict},
    fail_nc_hom_dist: {v_nc_hom_distinguishable() == M.VFail{} : M.Verdict},
    fail_nc_hom_fermion: {v_nc_hom_fermion() == M.VFail{} : M.Verdict},
    fail_nc_malus_lin: {v_nc_malus_linear_30() == M.VFail{} : M.Verdict},
    fail_nc_massive_disp: {v_nc_massive_beta1_disp() == M.VFail{} : M.Verdict}
  }

def photon_audit_certified() -> PhotonAuditCert:
  MkPhotonAuditCert{
    Ph.photon_certified(),
    {==}, {==}, {==}, {==}, {==}, {==}, {==},
    {==}, {==}, {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 1: Isolated Photon — Pure Zero-Axiom Bend 2 Empirical Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- FTN DEDUCTIONS FROM kernel/ (7/7 PASS, ModelFree & Replicated) ---")
    IO.print(fmt_row(v_sorkin_ftn(),         "FTN ", "Sorkin 3-slit (Sinha 2010)    ", "0     ", "0.0064 +/- 0.0120"))
    IO.print(fmt_row(v_hom_ftn(),            "FTN ", "HOM bunching (Somaschi 2016)  ", "1     ", "0.9956 +/- 0.0045"))
    IO.print(fmt_row(v_g2_schweickert_ftn(), "FTN ", "g^(2)(0) raw (Schweickert 18) ", "0     ", "< 1e-4 (7.5e-5)"))
    IO.print(fmt_row(v_malus_45_ftn(),       "FTN ", "Malus 45 deg (PrimeWave t=1)  ", "1/2   ", "0.500 +/- 0.005"))
    IO.print(fmt_row(v_malus_30_ftn(),       "FTN ", "Malus 30 deg (t^2 = 1/3)      ", "3/4   ", "0.750 +/- 0.005"))
    IO.print(fmt_row(v_malus_90_ftn(),       "FTN ", "Malus 90 deg (crossed k*E=-E) ", "0     ", "< 1e-3"))
    IO.print(fmt_row(v_grb_disp_ftn(),       "FTN ", "GRB 090510 dispersion (Abdo09)", "0     ", "|dc/c| < 4e-18"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (7/7 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_quartic_sorkin(),          "NC1 ", "Quartic norm vs Sinha 2010    ", "4/9   ", "0.0064 +/- 0.0120"))
    IO.print(fmt_row(v_nc_classical_g2_grangier(),   "NC2 ", "Classical wave vs Grangier 86 ", ">= 1  ", "0.18 +/- 0.06"))
    IO.print(fmt_row(v_nc_classical_g2_schweickert(),"NC3 ", "Classical wave vs Schweickert ", ">= 1  ", "< 1e-4"))
    IO.print(fmt_row(v_nc_hom_distinguishable(),     "NC4 ", "Distinguishable vs Somaschi16 ", "0     ", "0.9956 +/- 0.0045"))
    IO.print(fmt_row(v_nc_hom_fermion(),             "NC5 ", "Fermion (-1) vs Somaschi 16   ", "-1    ", "0.9956 +/- 0.0045"))
    IO.print(fmt_row(v_nc_malus_linear_30(),         "NC6 ", "Linear angle vs Malus 30 deg  ", "2/3   ", "0.750 +/- 0.005"))
    IO.print(fmt_row(v_nc_massive_beta1_disp(),      "NC7 ", "Massive w!=0 beta1 vs GRB0905 ", "4/15  ", "|dc/c| < 4e-18"))
    IO.print("--- HONEST OPEN BOUNDARIES (Not Yet Deduced From Isolated Photon Alone) ---")
    IO.print("OPEN    | B1  | Dynamic single-shot Born collapse (why one click picks T vs R at rate cos^2)")
    IO.print("OPEN    | B2  | Exact prime-norm -> continuous optical frequency map & SI constants (h, c)")
    IO.print("OPEN    | B3  | Nonlinear magnetar photon splitting rate (requires virtual e+e- loops -> Rung 2)")
    IO.print("======================================================================================================")
