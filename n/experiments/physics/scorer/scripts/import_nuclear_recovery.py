#!/usr/bin/env python3
"""Compose a published nuclear/molecular prediction; no nuclear simulation.

python n/experiments/physics/scorer/scripts/import_nuclear_recovery.py [--check]
Only nuclear_recovery.json is generated. All numerical inputs are pinned below.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "catalogue/nuclear_recovery.json"


def source(citation, year, url, locator):
    return dict(citation=citation, year=year, url=url, locator=locator)


NUCLEAR = source(
    "A. A. Filin et al., Phys. Rev. C 103, 024313 (2021)", 2021,
    "https://arxiv.org/pdf/2009.08911v1",
    "Eq. (65), Table I, Secs. II D, VI and VII A/E; doi:10.1103/PhysRevC.103.024313",
)
MOLECULAR = source(
    "M. Puchalski, J. Komasa and K. Pachucki, Phys. Rev. Lett. 125, 253001 (2020)", 2020,
    "https://arxiv.org/pdf/2010.06888v2",
    "Eqs. (14), (23), Tables I and II; discussion following Eq. (24)",
)
FORCE = source(
    "P. Reinert, H. Krebs and E. Epelbaum, Phys. Rev. Lett. 126, 092501 (2021)", 2021,
    "https://arxiv.org/pdf/2006.15360",
    "33-parameter NN fit; supplement Secs. 1 and 3, Table S1; deuteron binding energy included in fit",
)
BASIS = source(
    "P. Reinert, H. Krebs and E. Epelbaum, Eur. Phys. J. A 54, 86 (2018)", 2018,
    "https://arxiv.org/pdf/1711.08821",
    "Partial-wave contact basis, Eq. (2.17) and Appendix A, Eq. (A.1)",
)
CODATA = source(
    "CODATA 2022 adjustment, NIST SRD 121", 2022,
    "https://physics.nist.gov/cuu/Constants/Table/allascii.txt",
    "fine-structure constant and Rydberg constant; SI speed of light is exact",
)


def build():
    # q is the nonadiabatic electric field gradient in atomic units, not the
    # experimentally inferred Q_d. In particular, never form a coefficient by
    # dividing measured d by the spectroscopically inferred quadrupole moment.
    alpha, u_alpha = 0.0072973525643, 1.1e-12
    rydberg, u_rydberg = 10973731.568157, 1.2e-5
    c = 299792458.0
    q, u_q = 0.3352307, 0.0000007
    d1, u_d1 = 2.7376260374, 0.0000000012
    quadrupole = 0.2854
    quadrupole_error = dict(minus=0.0017, plus=0.0038)
    # a0 = alpha/(4*pi*R_inf); Q_d is supplied in fm^2. The result is
    # d = d1 - d2, with d2 = -(2 R_inf c) q Q_d/(10 a0^2), in kHz.
    a0_fm = alpha / (4 * math.pi * rydberg) * 1e15
    coefficient = (2 * rydberg * c / 1000) * q / (10 * a0_fm ** 2)
    d_quadrupole = coefficient * quadrupole
    prediction = d1 + d_quadrupole
    # Use the paper's alpha^2 relative allowance for omitted molecular
    # relativistic/QED effects. Adding the d1 and d2 allowances linearly is
    # conservative about their unknown correlation. Source errors are not a
    # joint probability model; this reported budget is not used for a pull.
    molecular_allowance = alpha ** 2 * (abs(d1) + abs(d_quadrupole))
    numerical_q = abs(d_quadrupole) * u_q / q
    # A linear bound avoids assuming an unprovided CODATA correlation matrix.
    constants_allowance = abs(d_quadrupole) * (
        3 * u_rydberg / rydberg + 2 * u_alpha / alpha)
    errors = {
        side: math.hypot(coefficient * error, numerical_q, u_d1,
                         molecular_allowance, constants_allowance)
        for side, error in quadrupole_error.items()
    }

    # The force source fits a full 25+5 contact basis. These IDs disclose that
    # calibration inventory; they do not assert all channels independently
    # affect the deuteron or are new fundamental SM parameters.
    contacts = []
    for wave in ("1S0", "3S1"):
        contacts += [f"Ctilde_{wave}", f"C_{wave}", f"D_{wave}"]
    for wave in ("1P1", "3P0", "3P1", "3P2"):
        contacts += [f"C_{wave}", f"D_{wave}"]
    contacts += [f"D_{wave}" for wave in ("1D2", "3D1", "3D2", "3D3")]
    contacts += ["C_epsilon1", "D_epsilon1", "D_epsilon2"]
    contacts += [f"E_{wave}" for wave in ("1F3", "3F2", "3F3", "3F4")]
    assert len(contacts) == 25
    iso_ids = ["nuclear.sms.nn." + name for name in contacts]
    ib_ids = ["nuclear.sms.ib." + name for name in
              ("Ctilde_1S0", "C_1S0", "C_3P0", "C_3P1", "C_3P2")]
    pion_ids = ["nuclear.sms.pion." + name for name in
                ("f_c_squared", "f_p_squared", "f_0_squared", "c1", "c2", "c3", "c4",
                 "d1_plus_d2", "d3", "d5", "d14_minus_d15", "e14", "e17")]
    current_ids = ["nuclear.chiral_em.A_plus_B_plus_C_over_3", "nuclear.chiral_em.C"]
    other_ids = ["nuclear.sms.pion_decay_constant", "nuclear.sms.effective_axial_coupling",
                 "nuclear.sms.neutron_proton_qcd_mass_difference"]
    external_ids = iso_ids + ib_ids + pion_ids + current_ids + other_ids
    input_ids = [
        "em.alpha_zero", "particle.electron.mass", "particle.proton.mass",
        "particle.neutron.mass", "particle.proton.magnetic_moment",
        "particle.neutron.magnetic_moment", "particle.deuteron.magnetic_moment",
        "particle.proton.charge_radius", "pdg.s008m", "pdg.s009m",
        "nuclear.binding_per_nucleon.h2",
    ] + external_ids
    note = (
        "Composed prediction, not a rerun of chiral EFT: Filin's nuclear Q_d is inserted into "
        "the independently calculated Puchalski molecular field gradient using Eq. (23) in reverse. "
        "Neither measured d nor spectroscopically inferred Q_d enters the prediction. "
        "The nuclear force and two electromagnetic contact combinations are fitted to scattering "
        "and deuteron binding data; this is conditional nuclear recovery, not a parameter-free SM calculation. "
        "The asymmetric propagated error budget mixes the published nuclear interval and the molecular "
        "alpha^2 allowance; it is not a one-standard-deviation Gaussian total. Therefore uncertainty "
        "is null and no calibrated pull is computed; reported_uncertainty preserves the numerical budget. "
        "R_inf is used numerically but has the alpha/electron-mass parameter roles, through "
        "R_inf=alpha^2*m_e*c/(2h). The full source-force calibration basis is disclosed conservatively; "
        "its label count is not the minimal parameter dimension of this one observable."
    )
    entry = {
        "id": "nuclear.deuteron_tensor_coupling_d2_code1971",
        "area": "nuclear", "part": "C", "kind": "measurement",
        "quantity": "D2 (v=0, J=1) second-rank hyperfine tensor coupling d, probing the deuteron quadrupole moment",
        "value": 25.2414, "uncertainty": 0.0014, "units": "kHz",
        "source": source(
            "R. F. Code and N. F. Ramsey, Phys. Rev. A 4, 1945 (1971)", 1971,
            "https://journals.aps.org/pra/abstract/10.1103/PhysRevA.4.1945",
            "Abstract: first rotational state d=25.2414(14) kHz; also Puchalski2020 Table II",
        ),
        "tests": "Nuclear tensor-force and two-body charge-current prediction of deuteron shape, transduced through molecular spectroscopy.",
        "reference": {
            "value": prediction, "uncertainty": None, "status": "derived", "source": NUCLEAR,
            "reported_uncertainty": dict(errors, kind="Propagated mixed nuclear and molecular error budget; not a standard deviation"),
            "input_ids": input_ids,
            "input_metadata": {
                ident: {"category": "calibration", "note":
                        "Externally fitted nuclear EFT calibration; provenance and scope in nuclear_recovery.json calibration blocks."}
                for ident in external_ids
            },
            "nuisance_inputs": [
                "NN scattering dataset normalization factors in the source fit",
                "Empirical proton/neutron form-factor parametrization and its fitted coefficients",
                "np coherent scattering length used in the source-force fit",
            ],
            "input_inventory_complete": False,
            "input_inventory_omissions": [
                "Individual coefficients of the empirical nucleon form-factor fits and their full covariance",
                "Individual normalization nuisance parameters of the NN scattering dataset",
                "A minimal independent-coordinate reduction for the deuteron channel",
            ],
            "nuclear_prediction": {"quantity": "deuteron electric quadrupole moment Q_d", "value": quadrupole,
                                   "uncertainty": quadrupole_error, "units": "fm^2", "source": NUCLEAR},
            "molecular_calculation": {"electric_field_gradient_au": q, "electric_field_gradient_numerical_uncertainty_au": u_q,
                                      "magnetic_d1_kHz": d1, "magnetic_d1_numerical_uncertainty_kHz": u_d1,
                                      "source": MOLECULAR},
            "conversion_constants": {"alpha": alpha, "rydberg_m_inverse": rydberg,
                                     "speed_of_light_m_per_s": c, "source": CODATA},
            "propagation": {"coefficient_kHz_per_fm2": coefficient,
                            "molecular_relativistic_qed_allowance_kHz": molecular_allowance,
                            "molecular_q_numerical_uncertainty_kHz": numerical_q,
                            "constant_uncertainty_linear_allowance_kHz": constants_allowance,
                            "method": "Each published asymmetric nuclear error is scaled linearly. The molecular alpha^2 allowances for d1 and d2 are summed before a diagnostic quadrature combination with numerical and constant errors. This budget is not a Gaussian standard deviation, so neither a pull nor summed chi-square is calculated."},
            "note": note,
        },
        "correlated_with": ["em.alpha_zero", "atomic.rydberg_constant", "particle.electron.mass",
                            "particle.proton.mass", "particle.neutron.mass", "particle.proton.magnetic_moment",
                            "particle.neutron.magnetic_moment", "particle.deuteron.magnetic_moment",
                            "particle.proton.charge_radius", "nuclear.binding_per_nucleon.h2",
                            "pdg.s008m", "pdg.s009m"],
        "likelihood_group": "deuteron_nuclear_molecular_shared_calibrations",
        "note": "The raw spectroscopic coupling is retained, rather than a duplicate row for its inferred nuclear Q_d. No statistical/systematic split is reported for d. The reference has a mixed error budget rather than a Gaussian standard uncertainty, so no calibrated pull is available. This is a conditional deuteron benchmark; AME binding-energy and wider nuclear recovery remain incomplete.",
    }
    return {
        "schema_version": 1,
        "description": "One independent deuteron-shape test using an actual molecular measurement and a composed published nuclear/molecular prediction.",
        "calibration_blocks": [
            {"ids": iso_ids, "source": BASIS, "note": "25 isospin-invariant NN contact coefficients; full source-force inventory, not a minimal deuteron subset."},
            {"ids": ib_ids, "source": FORCE, "note": "Five isospin-breaking short-range coefficients in the 1S0 and triplet-P channels."},
            {"ids": pion_ids + other_ids, "source": FORCE, "note": "Three fitted pion-nucleon couplings, ten Roy-Steiner LECs, F_pi, effective g_A and QCD n-p splitting; supplement Table S1. The force fit also uses deuteron binding and coherent np scattering length."},
            {"ids": current_ids, "source": NUCLEAR, "note": "Two N4LO electromagnetic contact combinations fitted to finite-momentum charge/quadrupole e-d form factors, not molecular spectroscopy; Eq. (61)."},
        ],
        "entries": [entry],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = json.dumps(build(), indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    if args.check:
        if not OUTPUT.exists() or OUTPUT.read_text() != text:
            raise SystemExit("nuclear_recovery.json differs; regenerate with this script")
        print("nuclear recovery snapshot matches")
    else:
        OUTPUT.write_text(text)
        print(f"wrote {OUTPUT}")


if __name__ == "__main__":
    main()
