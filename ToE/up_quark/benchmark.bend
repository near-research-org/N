import Base
import ../../kernel/rationals.bend as B
import ../data/measurement.bend as M
import ../data/up_quark_data.bend as D
import ./up_quark.bend as U

# ============================================================================
# ToE Rung 10: Up Quark (`u` & `u_bar`) Empirical Audit (`ToE/up_quark/benchmark.bend`)
#
# Evaluates the exact zero-axiom anomaly-charge (`Q_u = +2/3`), 3-color triplet,
# spin-1/2, and weak-coupling deductions in `ToE/up_quark/up_quark.bend` against
# independently replicated lab data in `ToE/data/up_quark_data.bend`:
#   - 7/7 PASS on Baumann 1988 neutron neutrality (21 digits!), Bressi 2011
#     hydrogen neutrality (21 digits!), PrimEx-II 2020 `pi^0 -> 2*gamma` N_c = 3,
#     Callan-Gross spin-1/2, HERA up-quark `a_u = +1/2` & `v_u = +0.191`, and
#     `Delta^{++}` baryon charge `3*(2/3) = +2`.
#   - 5/5 FAIL falsified negative controls:
#     * NC1: Colorless N_c = 1 (`pi^0` width 1/9) -> fails PrimEx-II (>59 sigma!)
#     * NC2: 4-color N_c = 4 (`pi^0` width 16/9) -> fails PrimEx-II (>51 sigma!)
#     * NC3: Integer-charge quark (`Q_u = 1, Q_d = 0 -> q_n = 1`) -> fails Baumann 1988 (>10^21 sigma!)
#     * NC4: Spin-0 scalar parton (`2xF1/F2 = 0`) -> fails Callan-Gross (20 sigma!)
#     * NC5: Wrong-isospin `a_u = -1/2` -> fails HERA (>30 sigma!)
# ============================================================================

# --- Exact FTN Deduced Verdicts ---

def v_neutron_neutral() -> M.Verdict:
  M.eval_measurement(U.q_neutron(), D.obs_baumann1988_neutron_charge())

def v_hydrogen_neutral() -> M.Verdict:
  M.eval_upper_bound(B.Q.add(U.q_proton(), B.Q.neg_one()), D.obs_bressi2011_hydrogen_neutrality())

def v_primex_nc3() -> M.Verdict:
  M.eval_measurement(U.pi0_anomaly_factor(B.Q.three()), D.obs_primex2020_pi0_nc_ratio())

def v_callan_gross() -> M.Verdict:
  M.eval_measurement(U.callan_gross_spin_half_pred(), D.obs_callan_gross_spin_half())

def v_hera_au() -> M.Verdict:
  M.eval_measurement(U.up_au_pred(), D.obs_hera_au())

def v_hera_vu() -> M.Verdict:
  M.eval_measurement(U.up_vu_pred(), D.obs_hera_vu())

def v_delta_pp() -> M.Verdict:
  M.eval_measurement(U.q_delta_pp(), D.obs_delta_pp_charge())

# --- Falsified Negative Controls (ALL MUST evaluate to `VFail{}`!) ---

def v_nc_nc1_pi0() -> M.Verdict:
  M.eval_measurement(U.pi0_nc1_ctrl(), D.obs_primex2020_pi0_nc_ratio())

def v_nc_nc4_pi0() -> M.Verdict:
  M.eval_measurement(U.pi0_nc4_ctrl(), D.obs_primex2020_pi0_nc_ratio())

def v_nc_int_charge_n() -> M.Verdict:
  M.eval_measurement(U.nc1_neutron_charge_ctrl(), D.obs_baumann1988_neutron_charge())

def v_nc_spin0_parton() -> M.Verdict:
  M.eval_measurement(B.Q.zero(), D.obs_callan_gross_spin_half())

def v_nc_wrong_isospin_au() -> M.Verdict:
  M.eval_measurement(B.Q.neg(B.Q.half()), D.obs_hera_au())

# --- Compile-Time Zero-Axiom Audit Certificates (`{==}`) ---

type UpQuarkAuditCert is Type:
  MkUpQuarkAuditCert{
    theory: U.UpQuarkCert,
    pass_neutron: {v_neutron_neutral() == M.VPass{} : M.Verdict},
    pass_hydrogen: {v_hydrogen_neutral() == M.VPass{} : M.Verdict},
    pass_primex: {v_primex_nc3() == M.VPass{} : M.Verdict},
    pass_cg: {v_callan_gross() == M.VPass{} : M.Verdict},
    pass_au: {v_hera_au() == M.VPass{} : M.Verdict},
    pass_vu: {v_hera_vu() == M.VPass{} : M.Verdict},
    pass_delta: {v_delta_pp() == M.VPass{} : M.Verdict},
    fail_nc1: {v_nc_nc1_pi0() == M.VFail{} : M.Verdict},
    fail_nc4: {v_nc_nc4_pi0() == M.VFail{} : M.Verdict},
    fail_int_q: {v_nc_int_charge_n() == M.VFail{} : M.Verdict},
    fail_spin0: {v_nc_spin0_parton() == M.VFail{} : M.Verdict},
    fail_wrong_au: {v_nc_wrong_isospin_au() == M.VFail{} : M.Verdict}
  }

def up_quark_audit_certified() -> UpQuarkAuditCert:
  MkUpQuarkAuditCert{
    U.up_quark_certified(),
    {==}, {==}, {==}, {==}, {==}, {==}, {==},
    {==}, {==}, {==}, {==}, {==}
  }

def fmt_row(v: M.Verdict, tag: String, exp: String, pred: String, obs: String) -> String:
  M.verdict_str(v) ++ " | " ++ tag ++ " | " ++ exp ++ " | pred=" ++ pred ++ " | obs=" ++ obs

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print("======================================================================================================")
    IO.print("ToE Rung 10: Up Quark (u & u_bar) — Pure Zero-Axiom Bend 2 Audit (All Verdicts Machine-Certified)")
    IO.print("======================================================================================================")
    IO.print("--- ANOMALY CHARGE (Q_u=+2/3) + SU(3) COLOR + SPIN-1/2 DEDUCTIONS (7/7 PASS!) ---")
    IO.print(fmt_row(v_neutron_neutral(),    "ANOM", "Baumann 1988 neutron q_n [e]  ", "0     ", "(-0.4 +/- 1.1)e-21"))
    IO.print(fmt_row(v_hydrogen_neutral(),   "ANOM", "Bressi 2011 |q_p + q_e| [e]   ", "0     ", "< 1e-21"))
    IO.print(fmt_row(v_primex_nc3(),         "SU3 ", "PrimEx-II pi^0 [N_c*dQ^2]^2   ", "1     ", "1.007 +/- 0.015"))
    IO.print(fmt_row(v_callan_gross(),       "BiHQ", "SLAC/BCDMS Callan-Gross 2xF1  ", "1     ", "1.00 +/- 0.05"))
    IO.print(fmt_row(v_hera_au(),            "CHIR", "H1/HERA up-quark Z axial a_u  ", "+1/2  ", "0.50 +/- 0.03"))
    IO.print(fmt_row(v_hera_vu(),            "CHIR", "H1/HERA up-quark Z vector v_u ", "0.191 ", "0.19 +/- 0.03"))
    IO.print(fmt_row(v_delta_pp(),           "SU3 ", "PDG Delta++ (u_r u_g u_b) Q   ", "+2    ", "2.000 +/- 0.001"))
    IO.print("--- FALSIFIED NEGATIVE CONTROLS (5/5 FAIL — Benchmark Discriminates!) ---")
    IO.print(fmt_row(v_nc_nc1_pi0(),         "NC1 ", "Colorless N_c=1 pi^0 = 1/9    ", "1/9   ", "1.007 +/- 0.015"))
    IO.print(fmt_row(v_nc_nc4_pi0(),         "NC2 ", "4-color N_c=4 pi^0 = 16/9     ", "16/9  ", "1.007 +/- 0.015"))
    IO.print(fmt_row(v_nc_int_charge_n(),    "NC3 ", "Integer Q_u=1,Q_d=0 (q_n=1)   ", "1     ", "(-0.4 +/- 1.1)e-21"))
    IO.print(fmt_row(v_nc_spin0_parton(),    "NC4 ", "Spin-0 scalar parton (2xF1=0) ", "0     ", "1.00 +/- 0.05"))
    IO.print(fmt_row(v_nc_wrong_isospin_au(),"NC5 ", "Wrong isospin a_u = -1/2      ", "-1/2  ", "0.50 +/- 0.03"))
    IO.print("--- HONEST OPEN BOUNDARY ---")
    IO.print("OPEN    | B1  | Up-quark mass m_u = 2.16 MeV (MS-bar at 2 GeV — 1 new SM parameter!)")
    IO.print("======================================================================================================")
