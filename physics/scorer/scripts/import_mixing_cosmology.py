#!/usr/bin/env python3
"""Rebuild the pinned, manually verified mixing/cosmology source transcription.

No network or third-party packages are required. See the adjacent catalogue's
mixing_cosmology_sources.md for exact tables, release choices and limitations.
"""

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
CKM_SOURCE = {
    "citation": "A. Ceccucci, Z. Ligeti and Y. Sakai, CKM Quark-Mixing Matrix, PDG 2025 update",
    "year": 2025,
    "url": "https://pdg.lbl.gov/2025/reviews/rpp2025-rev-ckm-matrix.pdf",
    "locator": "Section 12.4, Eq. (12.26), PDF page 12; CKMfitter-method global fit",
}
NUFIT_SOURCE = {
    "citation": "I. Esteban et al., NuFit-6.0, JHEP 12 (2024) 216, arXiv:2410.05380",
    "year": 2024,
    "url": "https://arxiv.org/pdf/2410.05380",
    "locator": "Table 1 (PDF page 8), IC24 with SK atmospheric data, Normal Ordering",
}
PLANCK_SOURCE = {
    "citation": "Planck Collaboration, Planck 2018 results VI, A&A 641 (2020) A6, arXiv:1807.06209v4",
    "year": 2020,
    "url": "https://arxiv.org/pdf/1807.06209v4",
    "locator": "Table 2 (PDF page 16), TT,TE,EE+lowE+lensing, 68% limits",
}


def asymmetric(minus, plus):
    return {"minus": minus, "plus": plus}


def entry(id_, quantity, value, uncertainty, units, area, group, source, note, input_ids=None):
    return {
        "id": id_, "area": area, "part": "A", "quantity": quantity,
        "value": value, "uncertainty": uncertainty, "units": units,
        "source": source, "kind": "measurement", "tests": {
            "flavour": "Quark mixing and CP violation in the three-generation CKM fit.",
            "neutrinos": "Three-flavour neutrino oscillations conditional on normal mass ordering.",
            "cosmology": "Parameters inferred from CMB data conditional on flat six-parameter LambdaCDM.",
        }[area],
        "reference": {
            "value": value, "uncertainty": uncertainty, "status": "input",
            "note": "The observation is a fitted parameter summary, not an independent prediction. " + note,
            "source": source, "input_ids": input_ids or [id_],
        },
        "correlated_with": [], "likelihood_group": group, "note": note,
    }


def build():
    rows = []
    ckm_note = (
        "Pinned PDG 2025 global fit using the CKMfitter method; four independent Wolfenstein coordinates "
        "encode the three mixing angles and one CP phase. Asymmetric fit intervals are retained; "
        "joint likelihood and theory-error treatment are not represented by independent Gaussians."
    )
    for key, quantity, value, minus, plus in [
        ("lambda", "CKM Wolfenstein lambda", 0.22501, 0.00068, 0.00068),
        ("A", "CKM Wolfenstein A", 0.826, 0.015, 0.016),
        ("rho_bar", "CKM Wolfenstein rho-bar", 0.1591, 0.0094, 0.0094),
        ("eta_bar", "CKM Wolfenstein eta-bar", 0.3523, 0.0071, 0.0073),
    ]:
        rows.append(entry("ckm." + key, quantity, value, asymmetric(minus, plus), "1",
                          "flavour", "ckmfitter_pdg2025", CKM_SOURCE, ckm_note))

    nufit_note = (
        "NuFIT 6.0 (2024), IC24 with SK atmospheric data; normal ordering, local best fit. "
        "Intervals are profiled one-sigma intervals, not a joint Gaussian likelihood. "
        "Absolute neutrino masses and Majorana phases are not determined by oscillations."
    )
    for key, quantity, value, minus, plus, units in [
        ("theta12", "PMNS theta12 (normal ordering)", 33.68, 0.70, 0.73, "deg"),
        ("theta23", "PMNS theta23 (normal ordering)", 43.3, 0.8, 1.0, "deg"),
        ("theta13", "PMNS theta13 (normal ordering)", 8.56, 0.11, 0.11, "deg"),
        ("delta_cp", "PMNS Dirac CP phase (normal ordering)", 212.0, 41.0, 26.0, "deg"),
        ("delta_m21_squared", "Neutrino mass-squared difference m2^2 - m1^2 (NO)",
         7.49e-5, 0.19e-5, 0.19e-5, "eV^2"),
        ("delta_m31_squared", "Neutrino mass-squared difference m3^2 - m1^2 (NO)",
         2.513e-3, 0.019e-3, 0.021e-3, "eV^2"),
    ]:
        rows.append(entry("pmns.no." + key, quantity, value, asymmetric(minus, plus), units,
                          "neutrinos", "nufit60_ic24_sk_no", NUFIT_SOURCE, nufit_note))
        if key == "delta_cp":
            rows[-1]["period"] = 360.0
            rows[-1]["note"] += " Phase is periodic modulo 360 degrees and strongly non-Gaussian."

    planck_note = (
        "Planck 2018 baseline Plik TT,TE,EE+lowE+lensing; spatially flat base-LambdaCDM, "
        "sum of neutrino masses fixed to 0.06 eV. These posterior summaries cannot replace "
        "the CMB likelihood or be applied as model-independent measurements."
    )
    planck_ids = ["cosmology." + key for key in (
        "omega_b_h2", "omega_c_h2", "theta_mc_100", "tau", "A_s", "n_s")]
    for key, quantity, value, uncertainty, units in [
        ("omega_b_h2", "Physical baryon density Omega_b h^2", 0.02237, 0.00015, "1"),
        ("omega_c_h2", "Physical cold dark matter density Omega_c h^2", 0.1200, 0.0012, "1"),
        ("theta_mc_100", "100 times CosmoMC approximate acoustic angle theta_MC", 1.04092, 0.00031, "1"),
        ("tau", "Reionization Thomson optical depth tau", 0.0544, 0.0073, "1"),
        ("A_s", "Primordial scalar amplitude A_s at k=0.05 Mpc^-1", 2.100e-9, 0.030e-9, "1"),
        ("n_s", "Primordial scalar spectral index at k=0.05 Mpc^-1", 0.9649, 0.0042, "1"),
        ("H0_planck", "Hubble constant inferred from Planck base-LambdaCDM", 67.36, 0.54, "km/s/Mpc"),
        ("omega_lambda", "Dark energy density parameter Omega_Lambda", 0.6847, 0.0073, "1"),
        ("lambda", "Cosmological constant Lambda in natural units", 4.24e-66, 0.11e-66, "eV^2"),
    ]:
        source = dict(PLANCK_SOURCE)
        note = planck_note
        if key == "lambda":
            source["locator"] = "Section 3.2 (PDF page 17), paragraph following Eq. (15)"
            note += " Source unit retained: natural units with hbar=c=1."
        if key == "theta_mc_100":
            note += " theta_MC is the CosmoMC approximation, not the exact theta_star."
        if key == "A_s":
            note += " Source tabulates 10^9 A_s = 2.100 +/- 0.030; converted by 10^-9."
        id_ = "cosmology." + key
        inputs = [id_] if id_ in planck_ids else planck_ids
        rows.append(entry(id_, quantity, value, uncertainty, units, "cosmology",
                          "planck2018_base_plik_ttteee_lowe_lensing", source, note, inputs))

    for row in rows:
        row["correlated_with"] = [other["id"] for other in rows
                                  if other["likelihood_group"] == row["likelihood_group"]
                                  and other["id"] != row["id"]]
    return {
        "schema_version": 1,
        "description": "Pinned Part A CKM, neutrino mixing and Planck parameter summaries.",
        "entries": rows,
        "covariance_groups": [],
    }


def main():
    data = build()
    target = ROOT / "catalogue" / "mixing_cosmology.json"
    target.write_text(json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False) + "\n")
    print("Wrote %d entries to %s" % (len(data["entries"]), target))


if __name__ == "__main__":
    main()
