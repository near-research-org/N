#!/usr/bin/env python3
"""Rebuild four QCD+QED spectrum checks from the pinned PDG API and a paper.

uv run --python 3.12 --with pdg==2026.0 python n/experiments/physics/scorer/scripts/import_layer_recovery.py
Use --check to compare the committed catalogue without writing it. This imports
published lattice calculations; it does not rerun the lattice simulation.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import re

import pdg

ROOT = Path(__file__).resolve().parents[1]
DESTINATION = ROOT / "catalogue" / "layer_recovery.json"
PAPER = {
    "citation": "Borsanyi et al., Ab initio calculation of the neutron-proton mass difference, Science 347, 1452-1455 (2015)",
    "year": 2015,
    "url": "https://arxiv.org/html/1406.4088v2",
    "doi": "10.1126/science.1257050",
    "locator": "Table 1 (total mass splitting); Figure 2 error convention; supplementary sections 10 and 12",
}
# The paper's total splittings, not its convention-dependent QCD/QED separation.
# id, PDG property, quantity, prediction, statistical error, systematic error,
# catalogue observations contributing to the measured mass difference.
ROWS = [
    ("strong.isospin.neutron_proton.borsanyi2015", "S017D", "Neutron minus proton mass", 1.51, 0.16, 0.23,
     ["particle.neutron.mass", "particle.proton.mass"]),
    ("strong.isospin.sigma.borsanyi2015", "S020D", "Sigma-minus minus Sigma-plus mass", 8.09, 0.16, 0.11,
     ["pdg.s020m", "pdg.s019m"]),
    ("strong.isospin.xi.borsanyi2015", "S023D", "Xi-minus minus Xi-zero mass", 6.66, 0.11, 0.09,
     ["pdg.s022m", "pdg.s023m"]),
    ("strong.isospin.d.borsanyi2015", "S032DM", "Charged D minus neutral D mass", 4.68, 0.10, 0.13,
     ["pdg.s031m", "pdg.s032m"]),
]
# Canonical parameter roles, not a claim that the calculation used the current
# MSbar quark masses or the current PDG alpha_s average as numerical inputs.
PARAMETERS = ["particle.up.mass", "particle.down.mass", "particle.strange.mass",
              "particle.charm.mass", "strong.alpha_s_mz", "em.alpha_zero"]
CALIBRATION_IDS = ["pdg.s008m", "pdg.s010m", "pdg.s011m", "pdg.s032m", "pdg.s024m", "em.alpha_zero"]


def build():
    if pdg.__version__ != "2026.0":
        raise RuntimeError("This import is pinned to pdg==2026.0")
    api = pdg.connect(pedantic=True)
    if api.edition != "2026":
        raise RuntimeError("This import is pinned to the 2026 PDG edition")
    entries = []
    for ident, baseid, quantity, prediction, statistical, systematic, mass_ids in ROWS:
        prop = api.get(baseid)
        summaries = prop.summary_values(summary_table_only=True)
        if len(summaries) != 1:
            raise RuntimeError(f"{baseid}: require exactly one PDG summary")
        observed = summaries[0]
        if (observed.units != "MeV" or observed.get("limit_type") is not None
                or observed.error_positive != observed.error_negative
                or observed.error_positive is None or observed.error_positive <= 0):
            raise RuntimeError(f"{baseid}: incompatible units or uncertainty convention")
        source = {
            "citation": re.sub(r"<[^>]+>", "", api.citation), "year": 2026,
            "url": f"https://pdglive.lbl.gov/DataBlock.action?node={baseid}",
            "locator": f"{baseid}/2026, summary {observed['id']}; {observed.value_text} MeV",
            "edition_url": "https://pdg.lbl.gov/2026/api/index.html",
        }
        note = (
            "PDG's dedicated mass-difference summary is imported directly, including its fitted covariance; "
            "this is not subtraction of two independently treated mass errors. The difference shares data "
            "with the linked Part A masses and adds no independent observation to their joint likelihood. "
            "All four lattice predictions share gauge ensembles and calibration inputs. No cross-observable "
            "experimental/theory covariance is imported; marginal pulls are diagnostic only."
        )
        if observed.scale_factor is not None and observed.scale_factor != 1:
            note += f" PDG scale factor {observed.scale_factor:g} is already included in the uncertainty."
        if baseid == "S017D":
            note += " This PDG row is the CODATA 2022 adjusted neutron-proton difference."
        entries.append({
            "id": ident, "area": "strong", "part": "C", "quantity": quantity,
            "kind": "measurement", "value": observed.value,
            "uncertainty": observed.error_positive, "units": "MeV", "source": source,
            "tests": "Nonperturbative QCD+QED hadron-spectrum isospin breaking after independent mass/charge calibration.",
            "reference": {
                "value": prediction, "uncertainty": math.hypot(statistical, systematic),
                "statistical": statistical, "systematic": systematic,
                "status": "derived", "source": PAPER, "input_ids": PARAMETERS,
                "note": (
                    "Published 2015 four-flavour dynamical QCD+QED calculation, not a rerun or a claim of the latest determination. "
                    "Table 1 stat/sys errors combine in quadrature as in Figure 2. The target splitting was not a tuning input "
                    "in the quoted main analysis. The physical point uses pi+, K+, K0, D0 and Omega masses and alpha; "
                    "these calibrate four quark masses, the QCD scale and charge. input_ids label those six canonical free-parameter "
                    "roles, not the modern numerical MSbar mass or alpha_s boundary values. The optional Sigma-based tuning "
                    "cross-check is not the main result imported here."
                ),
            },
            "correlated_with": sorted(set(
                [row[0] for row in ROWS if row[0] != ident] + mass_ids + CALIBRATION_IDS
            )),
            "likelihood_group": "qcd_qed_borsanyi2015_isospin",
            "note": note,
            "pdg_id": f"{baseid}/2026", "pdg_value_type": observed.get("value_type"),
            "source_value_text": observed.value_text,
        })
    return {
        "schema_version": 1,
        "provenance": {
            "importer": "n/experiments/physics/scorer/scripts/import_layer_recovery.py",
            "observation_package": "pdg==2026.0",
            "reference_snapshot": "arXiv:1406.4088v2, Table 1, 7 April 2015",
            "selection": "Four measured total splittings; omit unmeasured doubly-charmed prediction and redundant Coleman-Glashow combination.",
            "calibration_source": PAPER,
            "calibration_values_used_in_paper": {
                "pi_plus_MeV": 139.570, "K_plus_MeV": 493.68, "K_zero_MeV": 497.61,
                "D_zero_MeV": 1864.9, "Omega_MeV": 1672.4, "inverse_alpha": 137.036,
            },
            "coverage_limit": "A narrow hadron-spectrum recovery benchmark; no Regge trajectory or alpha_s-running test is supplied.",
        },
        "entries": entries,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = json.dumps(build(), indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    if args.check:
        if not DESTINATION.exists() or DESTINATION.read_text() != data:
            raise SystemExit(f"out of date: {DESTINATION}")
        print("QCD+QED layer-recovery catalogue matches pinned sources")
    else:
        DESTINATION.write_text(data)
        print(f"Wrote {DESTINATION}")


if __name__ == "__main__":
    main()
