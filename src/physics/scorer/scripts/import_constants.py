#!/usr/bin/env python3
"""Build the selected CODATA/PDG fundamental-number catalogue, without dependencies.

Default mode uses the checked-in source rows. --refresh downloads the CODATA 2022
table, verifies its edition and replaces only the selected source-row snapshot.
PDG review numbers below are deliberate transcriptions with table/equation locators.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from decimal import Decimal
from pathlib import Path
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
SNAPSHOT = ROOT / "catalogue" / "codata2022-selected.txt"
URL = "https://physics.nist.gov/cuu/Constants/Table/allascii.txt"

# id, CODATA row name, area, tests, reference status, input parameter IDs
SELECTION = [
    ("gravity.newton_constant", "Newtonian constant of gravitation", "gravity", "Absolute gravitational coupling", "input", ["gravity.newton_constant"]),
    ("em.alpha_zero", "fine-structure constant", "EM", "Electromagnetic coupling in the zero-momentum limit", "input", ["em.alpha_zero"]),
    ("weak.fermi_constant", "Fermi coupling constant", "weak", "Low-energy charged-current strength inferred from muon decay", "input", ["weak.fermi_constant"]),
    ("atomic.rydberg_constant", "Rydberg constant", "atomic", "The atomic energy scale in hydrogenic spectroscopy", "input", ["em.alpha_zero", "particle.electron.mass"]),
    ("particle.proton.charge_radius", "proton rms charge radius", "particles", "Proton charge distribution", "open", []),
    ("particle.deuteron.charge_radius", "deuteron rms charge radius", "nuclear", "Deuteron charge distribution", "open", []),
    ("particle.alpha.charge_radius", "alpha particle rms charge radius", "nuclear", "Helium-4 nucleus charge distribution", "open", []),
    ("particle.proton.magnetic_moment", "proton mag. mom. to nuclear magneton ratio", "particles", "Proton magnetic response and quark dynamics", "open", []),
    ("particle.neutron.magnetic_moment", "neutron mag. mom. to nuclear magneton ratio", "particles", "Neutron magnetic response and quark dynamics", "open", []),
    ("particle.deuteron.magnetic_moment", "deuteron mag. mom. to nuclear magneton ratio", "nuclear", "Nuclear spin and electromagnetic currents in deuterium", "open", []),
    ("particle.triton.magnetic_moment", "triton mag. mom. to nuclear magneton ratio", "nuclear", "Nuclear spin and electromagnetic currents in tritium", "open", []),
    ("particle.helion.magnetic_moment", "helion mag. mom. to nuclear magneton ratio", "nuclear", "Nuclear spin and electromagnetic currents in helium-3", "open", []),
]


def source(citation, year, url, locator):
    return {"citation": citation, "year": year, "url": url, "locator": locator}


def build(snapshot):
    rows = {line[:60].strip(): line for line in snapshot.splitlines() if len(line) > 85}
    entries = []
    codata = source("CODATA 2022 adjustment, NIST SRD 121 (released May 2024)", 2022, URL, "Selected complete-listing rows")
    for ident, name, area, tests, status, inputs in SELECTION:
        line = rows[name]
        value = float(line[60:85].replace(" ", ""))
        uncertainty = float(line[85:110].replace(" ", ""))
        units = line[110:].strip() or "1"
        if "rms charge radius" in name:
            value = float(Decimal(line[60:85].replace(" ", "")) * Decimal("1e15"))
            uncertainty = float(Decimal(line[85:110].replace(" ", "")) * Decimal("1e15"))
            units = "fm"
        if "mag. mom. to nuclear magneton ratio" in name:
            units = "mu_N"
        entry_source = dict(codata, locator=f"Row: {name}")
        note = "CODATA adjusted value, not an independent raw measurement. Published combined standard uncertainty; no stat/sys split supplied."
        if units == "fm":
            note += " Converted from metres using 1 fm = 10^-15 m."
        if ident == "atomic.rydberg_constant":
            note += " R_inf = alpha^2 m_e c/(2h); the same CODATA adjustment is not an independent test of this identity."
        if ident == "weak.fermi_constant":
            note += " Inferred from the muon lifetime within the electroweak/QED decay calculation."
        reference_note = (
            "Measured calibration input (or a re-expression of the same fitted inputs); matching it is not a predictive test."
            if status == "input" else
            "No uncertainty-qualified SM/nuclear calculation is implemented here; the measurement is not used as its own prediction."
        )
        quantity = name.replace("mag. mom. to nuclear magneton ratio", "magnetic moment")
        entry = {
            "id": ident, "area": area, "part": "A", "quantity": quantity,
            "value": value, "uncertainty": uncertainty, "units": units,
            "source": entry_source, "tests": tests, "kind": "measurement",
            "note": note, "correlated_with": [],
            "reference": {"value": value if status == "input" else None,
                          "uncertainty": uncertainty if status == "input" else None,
                          "status": status, "note": reference_note,
                          "source": entry_source, "input_ids": inputs},
        }
        if ident not in ("gravity.newton_constant", "weak.fermi_constant"):
            entry["likelihood_group"] = "codata_2022_adjustment"
        entries.append(entry)

    by_id = {row["id"]: row for row in entries}
    codata_ids = [e["id"] for e in entries if e.get("likelihood_group") == "codata_2022_adjustment"]
    codata_mass_ids = ["particle.electron.mass", "particle.muon.mass", "particle.proton.mass", "particle.neutron.mass"]
    for entry in entries:
        if entry.get("likelihood_group") == "codata_2022_adjustment":
            entry["correlated_with"] = [i for i in codata_ids + codata_mass_ids if i != entry["id"]]
            entry["note"] += " Shared adjustment/input data may correlate these rows; the joint CODATA covariance is not yet ingested."

    gf = by_id["weak.fermi_constant"]
    v = (math.sqrt(2) * gf["value"]) ** -0.5
    uv = v * gf["uncertainty"] / (2 * gf["value"])
    vev_source = source("PDG 2025, Axions and Other Similar Particles; CODATA 2022 G_F", 2025,
                        "https://pdg.lbl.gov/2025/reviews/rpp2025-rev-axions.pdf", "p. 1, v_EW = (sqrt(2) G_F)^(-1/2)")
    gf["likelihood_group"] = "fermi_muon_decay"
    gf["correlated_with"] = ["higgs.vev_fermi", "particle.muon.lifetime", "particle.muon.mass", "particle.electron.mass"]
    entries.append({
        "id": "higgs.vev_fermi", "area": "weak", "part": "A",
        "quantity": "Fermi-definition electroweak vacuum value v", "value": v,
        "uncertainty": uv, "units": "GeV", "source": vev_source,
        "tests": "Electroweak symmetry-breaking scale expressed through G_F",
        "kind": "measurement", "likelihood_group": "fermi_muon_decay",
        "correlated_with": ["weak.fermi_constant", "particle.muon.lifetime", "particle.muon.mass", "particle.electron.mass"],
        "note": "Re-expression of CODATA G_F, not an additional measured parameter. v=(sqrt(2)G_F)^(-1/2); first-order uncertainty u(v)=v*u(G_F)/(2G_F). This Fermi convention is not a separate gauge-dependent loop-level Higgs-field expectation value.",
        "reference": {"value": v, "uncertainty": uv, "status": "input", "input_ids": ["weak.fermi_constant"],
                      "source": vev_source, "note": "Uses the same G_F input and cannot be scored independently from it."},
    })

    qcd_source = source("PDG 2025, Quantum Chromodynamics, revised August 2025", 2025,
                        "https://pdg.lbl.gov/2025/reviews/rpp2025-rev-qcd.pdf", "Eq. (9.25), p. 42")
    entries.append({
        "id": "strong.alpha_s_mz", "area": "strong", "part": "A",
        "quantity": "Strong coupling alpha_s(m_Z^2), MSbar world average", "value": 0.1180,
        "uncertainty": 0.0009, "units": "1", "kind": "measurement", "source": qcd_source,
        "tests": "Strength of QCD at the Z mass", "correlated_with": ["weak.sin2theta_msbar_mz", "em.delta_alpha_had5_mz"],
        "likelihood_group": "pdg_alpha_s_world_average",
        "note": "PDG average includes lattice (FLAG) and non-lattice inputs, including electroweak data. The published error includes theory and averaging choices; a Gaussian marginal is diagnostic only.",
        "reference": {"value": 0.1180, "uncertainty": 0.0009, "status": "input", "input_ids": ["strong.alpha_s_mz"],
                      "source": qcd_source, "note": "The running coupling needs a measured boundary condition; this number is fitted."},
    })
    ew_source = source("PDG 2025, Electroweak Model and Constraints on New Physics (PDF updated 15 April 2026)", 2025,
                       "https://pdg.lbl.gov/2025/reviews/rpp2025-rev-standard-model.pdf", "Table 10.2, p. 23; MS scheme, s_hat_Z^2")
    entries.append({
        "id": "weak.sin2theta_msbar_mz", "area": "weak", "part": "A",
        "quantity": "Weak mixing sin^2(theta_hat_W) at m_Z in the PDG MSbar convention",
        "value": 0.23122, "uncertainty": 0.00006, "units": "1", "kind": "measurement", "source": ew_source,
        "tests": "Relative electroweak gauge couplings at the Z mass",
        "likelihood_group": "pdg_electroweak_fit",
        "correlated_with": ["weak.z.mass", "weak.w.mass", "higgs.mass", "particle.top.mass_direct", "strong.alpha_s_mz", "weak.fermi_constant", "em.alpha_zero", "em.delta_alpha_had5_mz"],
        "note": "Two-loop SM inference from the measured inputs specified in Table 10.2's caption and Table 10.5; not a direct effective-angle measurement or the global-fit result column. The quoted value is preserved from that source's inputs, not recomputed using later PDG catalogue values. The top-mass input includes an MC-to-pole interpretation uncertainty; the canonical direct-mass dependency ID does not assert exact scheme equivalence. Its joint input covariance is not ingested.",
        "reference": {"value": 0.23122, "uncertainty": 0.00006, "status": "input",
                      "input_ids": ["weak.z.mass", "em.alpha_zero", "weak.fermi_constant", "higgs.mass", "particle.top.mass_direct", "strong.alpha_s_mz", "em.delta_alpha_had5_mz"],
                      "source": ew_source, "note": "Same input-based parameter inference as the catalogue value; not an independent prediction."},
    })
    had_source = dict(ew_source, locator="Table 10.5, p. 33, experimental-input column; footnote (4)")
    entries.append({
        "id": "em.delta_alpha_had5_mz", "area": "EM", "part": "A",
        "quantity": "Five-flavour hadronic contribution Delta_alpha_had^(5)(m_Z^2)",
        "value": 0.02758, "uncertainty": 0.00010, "units": "1", "kind": "measurement",
        "source": had_source, "tests": "Hadronic vacuum polarization in the running electromagnetic coupling",
        "likelihood_group": "pdg_electroweak_fit",
        "correlated_with": ["weak.sin2theta_msbar_mz", "strong.alpha_s_mz"],
        "note": "Empirical hadronic input to the electroweak calculation, rescaled for alpha_s dependence as noted by PDG. This is distinct from alpha(0) and is not a new fundamental SM Lagrangian parameter. The same hadronic data can also enter magnetic-moment reference calculations; their joint correlations require a likelihood adapter.",
        "reference": {"value": 0.02758, "uncertainty": 0.00010, "status": "input",
                      "input_ids": ["em.delta_alpha_had5_mz"], "source": had_source,
                      "note": "Empirical hadronic calibration used by the reference's precision electroweak calculation."},
    })
    theta_source = source("PDG 2025, Axions and Other Similar Particles", 2025,
                          "https://pdg.lbl.gov/2025/reviews/rpp2025-rev-axions.pdf", "Sec. 89.2.1, p. 1")
    entries.append({
        "id": "strong.theta_qcd_abs", "area": "strong", "part": "A",
        "quantity": "Magnitude of the physical strong-CP angle theta_bar", "value": 1e-10,
        "uncertainty": None, "units": "rad", "kind": "upper_limit", "source": theta_source,
        "physical_domain": {"minimum": 0},
        "tests": "Suppression of CP violation in strong interactions",
        "correlated_with": [], "likelihood_group": "neutron_edm_to_strong_theta",
        "note": "Order-of-magnitude model-dependent bound inferred from neutron EDM, not a Gaussian measurement or a precise confidence boundary. PDG quotes |theta_bar| less than approximately 10^-10 using hadronic matrix elements. No confidence level is assigned to this rounded inferred bound. Any neutron-EDM row added later must be correlated with this entry.",
        "reference": {"value": 0.0, "uncertainty": 0.0, "status": "input", "input_ids": ["strong.theta_qcd_abs"],
                      "source": theta_source, "note": "The SM permits theta_bar as a free parameter; choosing zero is an input, not an explanation of the bound."},
    })
    return {"schema_version": 1, "description": "Selected Part A fundamental constants, structure observables and couplings; correlated fit summaries are not independent tests.",
            "source_snapshot_sha256": hashlib.sha256(snapshot.encode()).hexdigest(), "entries": entries}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true", help="Refresh selected source rows from NIST CODATA 2022")
    args = parser.parse_args()
    if args.refresh:
        request = Request(URL, headers={"User-Agent": "Mozilla/5.0 (N-checker catalogue refresh)"})
        with urlopen(request, timeout=30) as response:
            raw = response.read().decode("ascii")
        if "2022 CODATA adjustment" not in raw:
            raise SystemExit("NIST edition changed; review selection before refreshing")
        rows = {line[:60].strip(): line for line in raw.splitlines() if len(line) > 85}
        selected = [rows[name].rstrip() for _, name, *_ in SELECTION]
        SNAPSHOT.write_text("# Selected rows from CODATA 2022 allascii.txt; columns preserved.\n" + "\n".join(selected) + "\n")
    snapshot = SNAPSHOT.read_text()
    data = build(snapshot)
    target = ROOT / "catalogue" / "fundamentals.json"
    target.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    print(f"Wrote {len(data['entries'])} entries to {target}")


if __name__ == "__main__":
    main()
