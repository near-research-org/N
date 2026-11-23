"""Evaluate the existing spin-force candidate against the physics catalogue."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

from deduced import prediction_for, quantum
from run import Backend, HERE, REPO, SCORER, SetupError, checked_output, load_scorer, write_outputs
from rule_atomic import HYDROGEN_LINE, audit as atomic
from rule_cosmology import audit as cosmology
from rule_comparisons import compare_relations
from rule_electroweak import audit as electroweak
from rule_gravity import audit as gravity
from rule_hadrons import audit as hadrons


APPARATUS_READOUTS = {
    "quantum.photon_splitter_coincidences.grangier1986": (
        "Detector coincidences for a triggered photon",
        "Sum the joint click probabilities over the reported trigger gates.",
        "The reported count depends on the carrier's response at the splitter, uncorrelated "
        "emissions and detector dark clicks within the gate. The full apparatus coincidence "
        "probability has not been calculated.",
    ),
    "particle.electron.trap_axial_frequency.fan2023": (
        "Axial oscillation of a trapped electron",
        "Locate the dip in the predicted electrode noise spectrum.",
        "Evolve the electron under the trap electrodes and magnetic field, then calculate "
        "its axial motion and the detector circuit response.",
    ),
    "particle.proton.trap_axial_frequency.mooser2013": (
        "Axial oscillation of a trapped proton",
        "Locate the dip in the predicted electrode noise spectrum.",
        "Evolve the proton under the precision trap fields and calculate the induced "
        "electrode current to obtain its axial frequency.",
    ),
}


def apparatus_observations(entries):
    return {
        ident: [{"source": "n/experiments/physics/ToE/src/MODEL.md", "basis": "candidate",
                 "model": model, "formula": formula, "reason": reason, "value": None}]
        for ident, (model, formula, reason) in APPARATUS_READOUTS.items()
        if ident in entries
    }


def polarization(backend, entries):
    sp = backend.sympy
    results = quantum(backend, entries)
    a, a2, b, b2 = 0, sp.pi / 2, sp.pi / 4, 3 * sp.pi / 4

    def correlation(x, y):
        return sp.simplify(sum(
            sp.Rational(1, 2) * first * (2 * sp.cos((x + shift - y) / 2)**2 - 1)
            for first, shift in ((1, sp.pi), (-1, 0))
        ))

    ideal = sp.simplify(abs(correlation(a, b) - correlation(a, b2)
                            + correlation(a2, b) + correlation(a2, b2)))
    for records in results.values():
        records[0].update(
            basis="conditional",
            value=ideal,
            reason=None,
            assumptions=[
                "The first measurement sets the shared spin frame in one universal now (SharedFrame.lean, chsh.py).",
                "The second detector follows the opposite-axis half-angle probability cos^2(theta/2).",
                "Evaluate the ideal optimal CHSH settings (0, pi/2, pi/4, 3pi/4) with lossless polarizers, omitting Aspect's finite apparatus efficiencies.",
            ],
            gap_kinds=[],
        )
        records.insert(0, {
            "model": "Spin projection and the two registered photon outcomes",
            "source": "n/experiments/physics/ToE/src/MODEL.md", "basis": "candidate",
            "formula": "E(a,b) = P(++) + P(--) - P(+-) - P(-+)", "value": None,
            "reason": "The spin projection gives an angular overlap. This correlation requires the "
                      "joint probabilities of the two registered polarizer outcomes.",
        })
    return results


GAP_DESCRIPTIONS = {
    "bound_state_energies_and_sizes": (
        "No multi-spin bound-state energy/size solver (F3 / R-rules open: hadron/nuclear/atomic "
        "stationary states, quark holding strength sigma, nucleon overlap slowing, plus SI energy scale)"
    ),
    "decay_rates_and_widths": (
        "No transition-rate / decay-amplitude rule (time-symmetric force gives no widths or lifetimes)"
    ),
    "elementary_mass_spectrum": (
        "No elementary particle mass-spectrum rule (shared bare unit does not set lepton, quark, neutrino, W, Z, or Higgs masses)"
    ),
    "force_strengths_running_and_scale": (
        "No absolute force-strength / running / SI unit-scale law (spatial spin force is scale-invariant; "
        "strong running alpha_s(Q), sin^2(theta_W), G_F, Delta_alpha_had, and SI G/scale are open)"
    ),
    "flavour_mixing_and_cp_phases": (
        "No flavour-mixing / CP-phase selection rule (CKM angles, PMNS angles/phase, strong-CP angle)"
    ),
    "cosmological_initial_conditions_and_growth": (
        "No cosmological initial-conditions, abundances, BBN, or perturbation-growth rule "
        "(Omega_b, Omega_c, Omega_Lambda, Lambda, H_0, T_CMB, A_s, S_8, A_2pt, BBN, theta_MC, tau)"
    ),
    "observational_setup_inputs": (
        "Not a missing law: requires specific Earth/GP-B, pulsar, CERN storage-ring, galaxy, or cluster setup inputs"
    ),
    "undefined_conditional_branch": (
        "Not a missing law: range of a nonexistent |alpha|=1 fifth force is mathematically undefined when alpha=0"
    ),
}


def classify_structural_gap(row):
    """Map every blank row to its single minimal structural gap category."""
    ident, area = row["id"], row["area"]
    if ident == "mechanics.yukawa_range_alpha1.eotwash2020":
        return "undefined_conditional_branch"
    if ident in APPARATUS_READOUTS or ident in {
        HYDROGEN_LINE,
        "gravity.gpb.geodetic", "gravity.gpb.frame_dragging",
        "gravity.double_pulsar.spin_precession",
        "relativity.muon_plus_storage_lifetime.bailey1977",
        "relativity.muon_minus_storage_lifetime.bailey1977",
        "structure.sparc.ngc2403_vrot_r1p06",
        "structure.sparc.ngc2403_vrot_r9p94",
        "structure.sparc.ngc2403_vrot_r20p87",
        "structure.bullet.subcluster_aperture_mass_jwst2025",
        "structure.bullet.subcluster_mass_bcg_offset_jwst2025",
        "structure.cluster_mass_ratio_wtg_planck2014",
    }:
        return "observational_setup_inputs"
    if ident in {
        "gravity.newton_constant", "em.delta_alpha_had5_mz",
        "weak.fermi_constant", "higgs.vev_fermi", "weak.sin2theta_msbar_mz",
        "strong.alpha_s_mz",
    } or ident.startswith("qcd.alpha_s."):
        return "force_strengths_running_and_scale"
    if ident in {
        "particle.electron.mass", "particle.muon.mass", "particle.tau.mass",
        "particle.up.mass", "particle.down.mass", "particle.strange.mass",
        "particle.charm.mass", "particle.bottom.mass", "particle.top.mass_direct",
        "pmns.no.delta_m21_squared", "pmns.no.delta_m31_squared",
        "weak.w.mass", "weak.z.mass", "higgs.mass",
    }:
        return "elementary_mass_spectrum"
    if area == "flavour" or ident in {
        "pmns.no.theta12", "pmns.no.theta13", "pmns.no.theta23", "pmns.no.delta_cp",
        "strong.theta_qcd_abs",
    }:
        return "flavour_mixing_and_cp_phases"
    if (ident.endswith(".width") or ident.endswith(".lifetime")
            or ident in {
                "weak.z.hadronic_width_lep2006", "weak.z.invisible_width_lep2006",
                "weak.z.leptonic_width_lep2006", "qed.orthopositronium_decay_rate.kataoka2009",
            }
            or (ident.startswith("pdg.") and (ident.endswith("t") or ident.endswith("t0")
                                              or ident.endswith("t_minus")
                                              or ident.endswith("w") or ident.endswith("w0")
                                              or ident.endswith("w5") or ident.endswith("w1")
                                              or ident.endswith("w2") or ident.endswith("w4")
                                              or ident.endswith("wx") or ident.endswith("w_plus")
                                              or ident.endswith("w_plus_plus")
                                              or ident.endswith("w_minus")))):
        return "decay_rates_and_widths"
    if area in {"atomic", "atomic_structure", "nuclear"} or ident in {
        "atomic.hydrogen_lamb_shift_2019", "atomic.hydrogen_ground_hyperfine_1970",
        "particle.proton.mass", "particle.neutron.mass", "particle.proton.charge_radius",
    } or (ident.startswith("pdg.") and ("m" in ident.split(".")[1])):
        return "bound_state_energies_and_sizes"
    if area == "cosmology":
        return "cosmological_initial_conditions_and_growth"
    raise SetupError(f"Unclassified blank row: {ident} ({area})")


def evaluate(catalogue, backend, scorer, *, legacy=False):
    # Solvers receive observable definitions and state labels. Measured and
    # reference values are only accessible to the subsequent comparison.
    entries = {entry["id"]: entry for entry in catalogue["entries"]}
    fields = ("id", "area", "quantity", "units", "kind", "nuclide", "atomic_number")
    metadata = {ident: {k: entry[k] for k in fields if k in entry} for ident, entry in entries.items()}
    evaluations = {}
    apparatus = apparatus_observations(metadata)
    other_metadata = {ident: entry for ident, entry in metadata.items() if ident not in apparatus}
    for audit in (atomic, cosmology, electroweak, gravity, hadrons, polarization):
        for ident, records in audit(backend, other_metadata).items():
            if ident not in entries or ident in evaluations or not records:
                raise SetupError(f"{audit.__module__}: unexpected, duplicate, or empty record for {ident}")
            for record in records:
                if record["basis"] not in ("candidate", "conditional"):
                    raise SetupError(f"{ident}: unknown basis")
                if not (REPO / record["source"].split(":")[0]).is_file():
                    raise SetupError(f"{ident}: missing equation source {record['source']}")
                if record["value"] is not None and not record.get("formula"):
                    raise SetupError(f"{ident}: numerical output requires its deduction")
                if record["value"] is None and not record.get("reason"):
                    raise SetupError(f"{ident}: open output requires its unresolved step")
                if record["basis"] == "conditional" and record["value"] is not None and not record.get("assumptions"):
                    raise SetupError(f"{ident}: conditional number requires named assumptions")
            evaluations[ident] = records
    evaluations.update(apparatus)
    missing = entries.keys() - evaluations.keys()
    if missing:
        raise SetupError("No calculation or source assessment for " + ", ".join(sorted(missing)))

    predictions, rows = {}, []
    ordered = sorted(entries.items(), key=lambda item: (item[1]["area"], item[0])) if legacy else entries.items()
    for ident, entry in ordered:
        records = evaluations[ident]
        numeric = [record for record in records if record["value"] is not None]
        prediction, outcome = prediction_for(backend, ident, entry, records)
        extended = [record for record in records if record.get("extended_result") is not None]
        displayed = prediction["value"] if prediction else None
        if outcome == "conflicting models" or (extended and numeric):
            status, displayed = "conflicting readings", None
        elif prediction:
            status = "candidate" if any(r["basis"] == "candidate" for r in numeric) else "conditional"
            if status == "conditional":
                prediction["note"] = "Conditional on the recorded physical assumptions. " + prediction["note"]
            predictions[ident] = prediction
        elif extended:
            if (entry.get("kind") != "lower_limit" or
                    any(record["extended_result"] != "oo" or record["basis"] != "conditional"
                        or not record.get("assumptions") for record in extended)):
                raise SetupError(f"{ident}: unhandled extended prediction")
            status, displayed = "conditional bound", "+infinity"
        else:
            status = "unresolved"
        reasons = list(dict.fromkeys(record["reason"] for record in records if record.get("reason")))
        direct_steps = list(dict.fromkeys(record["reason"] for record in records
                                          if record["basis"] == "candidate" and record.get("reason")))
        if status == "conflicting readings":
            reasons.insert(0, "The recorded readings give different exact values for this observable.")
        rows.append({
            "row": len(rows) + 1,
            "id": ident, "area": entry["area"], "quantity": entry["quantity"], "units": entry["units"],
            "status": status, "prediction": displayed,
            "why_blank": " ".join(reasons) if displayed is None else None,
            "candidate_remaining_step": " ".join(direct_steps) if status != "candidate" else None,
            "derivations": [dict(record, value=str(record["value"]) if record["value"] is not None else None)
                            for record in records],
        })
        if "setup" in entry:
            rows[-1].update(setup=entry["setup"], observation_source=entry["source"],
                            prerequisites=entry.get("prerequisites", []),
                            observation_note=entry["note"], reported_value=entry.get("reported_value"),
                            observation_uncertainty=entry["uncertainty"],
                            observation_statistical_uncertainty=entry.get("statistical"))
    scored = {row["id"]: row for row in scorer.score(catalogue, predictions)["rows"]}
    for row in rows:
        comparison = scored[row["id"]]
        row.update(verdict=comparison["verdict"], pull=comparison["pull"],
                   observed=entries[row["id"]].get("value"))
        if comparison.get("bound_compatible") is not None:
            row["bound_compatible"] = comparison["bound_compatible"]
        if row["status"] == "conditional bound":
            row.update(verdict="bound compatible", bound_compatible=True, pull=None)
    gap_counts = Counter()
    for row in rows:
        if row["prediction"] is None:
            category = classify_structural_gap(row)
            row["gap_category"] = category
            gap_counts[category] += 1
        else:
            row["gap_category"] = None
    coverage = {
        "catalogue_rows": len(rows), "assessed": len(evaluations),
        "finite_numerical_predictions": len(predictions),
        "filled": sum(r["prediction"] is not None for r in rows),
        "blank": sum(r["prediction"] is None for r in rows),
        "by_status": dict(Counter(r["status"] for r in rows)),
        "scored_by_status": {status: dict(Counter(r["verdict"] for r in rows if r["status"] == status))
                             for status in ("candidate", "conditional", "conditional bound")},
        "gaps_by_category": dict(gap_counts.most_common()),
    }
    report = {
        "scope": ("Historical physics catalogue" if legacy else "Direct experimental observations")
                 + ", assessed against the full-reach spin-force candidate with one common constituent rest-energy unit.",
        "source": "n/experiments/physics/ToE/src/MODEL.md §3",
        "conditional": "The number follows under the additional source assumptions listed for that row.",
        "comparison": "Finite values are exact evaluations of the stated equations. Pulls use the "
                      "catalogue uncertainties and omit unknown model error.",
        "unresolved": "This calculation has not produced the measured quantity. Each record identifies "
                      "its remaining expression, experimental inputs, or physical interpretation.",
        "coverage": coverage, "rows": rows,
    }
    comparisons = compare_relations(entries, rows)
    return {"report.json": report, "coverage.json": coverage, "predictions.json": predictions,
            "comparisons.json": comparisons}


def gap_index(rows):
    groups = defaultdict(list)
    conditional = []
    families = defaultdict(list)
    for row in rows:
        if row["prediction"] is None:
            groups[(row["area"], row["candidate_remaining_step"] or row["why_blank"])].append(row["id"])
            for record in row["derivations"]:
                if record["basis"] == "candidate":
                    families[record["model"]].append((row, record))
        elif row["status"].startswith("conditional"):
            conditions = list(dict.fromkeys(assumption for record in row["derivations"]
                                            if record["value"] is not None or record.get("extended_result")
                                            for assumption in record.get("assumptions", ())))
            conditional.extend([row["id"], " ".join(conditions), ""])
    lines = ["Unresolved measured quantities in the spin-force run", ""]
    by_category = defaultdict(list)
    for row in rows:
        if row["prediction"] is None:
            by_category[row["gap_category"]].append(row["id"])
    lines.append(f"Filled: {sum(r['prediction'] is not None for r in rows)}/{len(rows)} | "
                 f"Blank: {sum(r['prediction'] is None for r in rows)}/{len(rows)}")
    lines.append("")
    lines.append("Minimal structural gap summary")
    for category, ids in sorted(by_category.items(), key=lambda item: (-len(item[1]), item[0])):
        lines.append(f"- {category} ({len(ids)}): {GAP_DESCRIPTIONS[category]}")
    lines.append("")
    by_id = {row["id"]: row for row in rows}
    alpha = by_id.get("em.alpha_zero")
    if alpha:
        record = alpha["derivations"][0]
        lines.extend(["Row one — electromagnetic strength at zero momentum",
                      f"Status: {alpha['status']}, prediction: {alpha['prediction']}, observed: {alpha['observed']}, verdict: {alpha['verdict']}",
                      f"Combination of full radial forces: {record['calculation']['electric_force_from_full_states']}",
                      "Here p and m designate positive and negative elementary charge.", ""])
        for check in alpha["derivations"][1:]:
            lines.extend([check["model"], check["formula"], check["reason"] or f"Evaluated: {check['value']}", ""])
    # These two measurement definitions have exact mass cancellations. Show
    # the surviving terms before listing the detailed row-by-row dependencies.
    for family in ("Ionization with the emitted electron included",
                   "AME binding per nucleon with a shared bare unit"):
        if families[family]:
            sample, record = families[family][0]
            lines.extend([f"{family} ({len(families[family])} rows)",
                          f"{sample['id']}: {record['formula']}", record["reason"], ""])
    hadrons_with_spin = [(row, record) for records in families.values() for row, record in records
                         if "unweighted_pair_dot_sum_in_hbar_squared" in record]
    if hadrons_with_spin:
        proton = next((record for row, record in hadrons_with_spin if row["id"] == "particle.proton.mass"), None)
        lines.append(f"Absolute hadron energies with assigned spins ({len(hadrons_with_spin)} rows)")
        if proton:
            lines.append(f"Proton bare sum = {proton['bare_sum_internal']} units. Its assigned unweighted spin "
                         f"dot-product sum = {proton['unweighted_pair_dot_sum_in_hbar_squared']} in units of hbar².")
        lines.extend(["The full force weights the projections by the spatial configuration. "
                      "Evaluating the bound-state energy requires that weighted sum.", ""])
    lines.extend(["Dependencies by measured quantity", ""])
    for (area, reason), ids in sorted(groups.items(), key=lambda item: (-len(item[1]), item[0])):
        lines.extend([f"{area} ({len(ids)})", reason, ", ".join(ids), ""])
    lines.extend(["Conditions behind filled conditional rows", "", *conditional])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--bend")
    parser.add_argument("--legacy-catalogue", action="store_true",
                        help="Reproduce the historical catalogue report.")
    options = parser.parse_args()
    name = "physics-rule-legacy" if options.legacy_catalogue else "physics-rule"
    folder = checked_output(options.output or REPO / ".build" / name, HERE)
    scorer = load_scorer()
    path = SCORER / ("catalogue" if options.legacy_catalogue else "observations.json")
    documents = evaluate(scorer.load_catalogue(path), Backend(options.bend), scorer,
                         legacy=options.legacy_catalogue)
    write_outputs(folder, documents)
    (folder / "gaps.txt").write_text(gap_index(documents["report.json"]["rows"]))
    print(json.dumps(documents["coverage.json"], indent=2))


if __name__ == "__main__":
    main()
