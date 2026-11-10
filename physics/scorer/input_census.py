"""Inventory disclosed inputs without claiming an independent parameter count.

Classification is an explicit conventional role map, never a prefix heuristic.
See INPUT-CENSUS.md for the distinction between labels and model complexity.
"""
from collections import Counter
from copy import deepcopy
import math

from scoring import source as validate_source


CATEGORIES = ("fundamental", "calibration", "nuisance", "unclassified")

# These are parameter coordinates used by the reference, not a claim that all
# coordinates are independent, or fundamental in every candidate theory.
_FUNDAMENTAL_IDS = (
    "gravity.newton_constant", "em.alpha_zero", "weak.fermi_constant",
    "weak.z.mass", "higgs.mass", "strong.alpha_s_mz", "strong.theta_qcd_abs",
    "particle.electron.mass", "particle.muon.mass", "particle.tau.mass",
    "particle.up.mass", "particle.down.mass", "particle.strange.mass",
    "particle.charm.mass", "particle.bottom.mass", "particle.top.mass_direct",
    "ckm.lambda", "ckm.A", "ckm.rho_bar", "ckm.eta_bar",
    "pmns.no.theta12", "pmns.no.theta23", "pmns.no.theta13",
    "pmns.no.delta_cp", "pmns.no.delta_m21_squared", "pmns.no.delta_m31_squared",
    "cosmology.omega_b_h2", "cosmology.omega_c_h2", "cosmology.theta_mc_100",
    "cosmology.H0", "cosmology.tau", "cosmology.A_s", "cosmology.n_s",
    "cosmology.neutrino_mass_sum", "cosmology.omega_k",
)
CANONICAL_CLASSIFICATIONS = {
    ident: {"category": "fundamental", "note": "Conventional reference-model parameter coordinate; independence is not asserted."}
    for ident in _FUNDAMENTAL_IDS
}
CANONICAL_CLASSIFICATIONS.update({
    "em.delta_alpha_had5_mz": {"category": "calibration", "note": "Empirical hadronic correction, not an additional SM Lagrangian parameter."},
    "particle.muon.lifetime": {"category": "calibration", "note": "Measured rest-lifetime calibration for the storage-ring tests; related to the extraction of G_F."},
    "atomic.rydberg_constant": {"category": "calibration", "note": "Spectroscopic/CODATA normalization; related to alpha and electron mass."},
    "particle.alpha.mass": {"category": "calibration", "note": "Supplied helium-4 nuclear mass in the atomic calculation, not derived there from QCD."},
    "particle.alpha.charge_radius": {"category": "calibration", "note": "Supplied helium-4 nuclear charge radius in the atomic calculation."},
    "particle.proton.mass": {"category": "calibration", "note": "Supplied proton mass in the hydrogen calculation, not derived there from QCD."},
    "particle.proton.charge_radius": {"category": "calibration", "note": "Muonic-hydrogen proton-radius calibration for the hydrogen Lamb-shift calculation."},
    "particle.proton.magnetic_moment": {"category": "calibration", "note": "Supplied proton magnetic moment in the hydrogen hyperfine-level calculation."},
    "atomic.hydrogen_ground_hyperfine_1970": {"category": "calibration", "note": "Measured ground-state hyperfine interval used in the hydrogen level calculation."},
    "cosmology.cmb_temperature": {"category": "calibration", "note": "Measured photon-temperature normalization beyond the six base-LambdaCDM coordinates."},
    "likelihood.A_planck": {"category": "nuisance", "note": "Planck likelihood calibration amplitude."},
})
# Every explicitly mapped physical quantity is one scalar coordinate. This is
# not its independent dimension, nor the size of an unenumerated calibration fit.
for _classification in CANONICAL_CLASSIFICATIONS.values():
    _classification["source_parameter_count"] = 1
CANONICAL_CLASSIFICATIONS["cosmology.neutrino_mass_sum"]["note"] = "Supplied cosmological neutrino-mass sum; a fixed receipt value is an assumption, not a fitted parameter."
CANONICAL_CLASSIFICATIONS["cosmology.omega_k"]["note"] = "Cosmological curvature coordinate; fixing it to zero declares spatial flatness, not an additional free fit parameter."

# Exact Cobaya/CAMB parameter names. H0 is deliberately not identified with
# theta_MC: their relation is model dependent, so it produces an overlap warning.
COBAYA_PARAMETER_IDS = {
    "H0": "cosmology.H0", "ombh2": "cosmology.omega_b_h2",
    "omch2": "cosmology.omega_c_h2", "tau": "cosmology.tau",
    "As": "cosmology.A_s", "ns": "cosmology.n_s",
    "A_planck": "likelihood.A_planck",
    "mnu": "cosmology.neutrino_mass_sum", "omk": "cosmology.omega_k",
}


def _strings(value, label):
    if not isinstance(value, list) or any(not isinstance(x, str) or not x for x in value):
        raise ValueError(f"{label} must be a list of nonempty strings")
    return value


def build_input_census(catalogue, predictions=None, likelihood_evaluation=None):
    """Return a JSON-ready declared-input inventory.

    ``catalogue`` is an entries list or catalogue object. ``predictions=None``
    uses each entry's reference; otherwise pass the plain predictions mapping or
    its envelope. An envelope or individual prediction/reference may explicitly
    classify IDs with ``input_metadata`` mapping each ID to ``{category, note}``.
    Conflicting explicit categories are rejected; differing notes are retained.
    The scorer remains responsible for numerical/schema validation.
    """
    entries = catalogue.get("entries") if isinstance(catalogue, dict) else catalogue
    if not isinstance(entries, list) or any(not isinstance(e, dict) or not isinstance(e.get("id"), str) for e in entries):
        raise ValueError("catalogue must contain a list of entries with IDs")
    entry_ids = {e["id"] for e in entries}
    if len(entry_ids) != len(entries):
        raise ValueError("catalogue IDs must be unique")
    if predictions is None:
        records = {e["id"]: e["reference"] for e in entries}
        envelope_metadata = {}
    elif isinstance(predictions, dict):
        records = predictions.get("predictions", predictions)
        envelope_metadata = predictions.get("input_metadata", {}) if "predictions" in predictions else {}
    else:
        raise ValueError("predictions must be an ID mapping or envelope")
    if not isinstance(records, dict) or set(records) - entry_ids:
        raise ValueError("prediction IDs must belong to the catalogue")
    metadata, metadata_origins, declared_counts = {}, {}, {}

    def merge_metadata(declarations, origin, fallback_source=None):
        if not isinstance(declarations, dict):
            raise ValueError("input_metadata must be an ID mapping")
        for ident, info in declarations.items():
            if (not isinstance(ident, str) or not ident or not isinstance(info, dict)
                    or info.get("category") not in CATEGORIES
                    or not isinstance(info.get("note"), str) or not info["note"].strip()):
                raise ValueError("input_metadata requires a valid category and nonempty note per ID")
            if ident in metadata and metadata[ident]["category"] != info["category"]:
                raise ValueError(f"input_metadata has conflicting categories for {ident}")
            metadata.setdefault(ident, info)
            evidence = {**origin, "category": info["category"], "note": info["note"]}
            if "source_parameter_count" in info:
                count = info["source_parameter_count"]
                if isinstance(count, bool) or not isinstance(count, int) or count < 1:
                    raise ValueError(f"{ident}.source_parameter_count must be a positive integer")
                if ident in declared_counts and declared_counts[ident] != count:
                    raise ValueError(f"input_metadata has conflicting source_parameter_count for {ident}")
                declared_counts[ident] = count
                evidence["source_parameter_count"] = count
            citation = info.get("source", fallback_source)
            if citation is not None:
                validate_source(citation, f"{ident}.input_metadata.source")
                evidence["source"] = deepcopy(citation)
                evidence["source_basis"] = "input_metadata" if "source" in info else "prediction_source"
            metadata_origins.setdefault(ident, []).append(evidence)

    merge_metadata(envelope_metadata, {"kind": "prediction_envelope"})

    uses, scalar_ids, nuisance_labels = {}, set(), {}
    input_rows, active_rows, undeclared_rows, inventory_disclosures = [], [], [], []

    def add(ident, origin):
        uses.setdefault(ident, []).append(origin)

    for ident, pred in records.items():
        if not isinstance(pred, dict) or pred.get("status") not in ("input", "derived", "open"):
            raise ValueError(f"{ident}: invalid prediction status")
        if pred["status"] == "open":
            continue
        active_rows.append(ident)
        merge_metadata(pred.get("input_metadata", {}), {"kind": "catalogue_prediction", "entry_id": ident}, pred.get("source"))
        if "input_inventory_complete" in pred or "input_inventory_omissions" in pred:
            complete = pred.get("input_inventory_complete")
            if complete is not None and not isinstance(complete, bool):
                raise ValueError(f"{ident}.input_inventory_complete must be boolean")
            omissions = _strings(pred.get("input_inventory_omissions", []), f"{ident}.input_inventory_omissions")
            inventory_disclosures.append({"entry_id": ident, "declared_complete": complete,
                                          "omissions": list(omissions), "independently_verified": False})
        declared = _strings(pred.get("input_ids", []), f"{ident}.input_ids")
        if pred["status"] == "input":
            input_rows.append(ident)
            declared = declared or [ident]
        elif "input_ids" not in pred:
            undeclared_rows.append(ident)
        for parameter in sorted(set(declared)):
            scalar_ids.add(parameter)
            add(parameter, {"kind": "catalogue_prediction", "entry_id": ident,
                            "declaration": "input_ids" if pred.get("input_ids") else "input_status_fallback"})
        for label in _strings(pred.get("nuisance_inputs", []), f"{ident}.nuisance_inputs"):
            nuisance_labels.setdefault(label, set()).add(ident)

    likelihood_parameters, scalar_likelihood_ids = [], set()
    has_likelihood_inventory = False
    if likelihood_evaluation is not None:
        if (not isinstance(likelihood_evaluation, dict)
                or not isinstance(likelihood_evaluation.get("point", {}), dict)
                or not isinstance(likelihood_evaluation.get("versions", {}), dict)):
            raise ValueError("likelihood evaluation point must be an object")
        # Aliases are only interpreted for a declared Cobaya evaluation. Other
        # engines' coincidentally similar names remain unclassified.
        cobaya = "cobaya" in likelihood_evaluation.get("versions", {})
        point = likelihood_evaluation.get("point", {})
        if any(not isinstance(name, str) or not name for name in point):
            raise ValueError("likelihood parameter names must be nonempty strings")
        parameter_inventory = likelihood_evaluation.get("parameter_inventory", {})
        if not isinstance(parameter_inventory, dict):
            raise ValueError("likelihood parameter_inventory must be an object")
        has_likelihood_inventory = "parameter_inventory" in likelihood_evaluation
        fixed = parameter_inventory.get("fixed", {})
        if not isinstance(fixed, dict) or any(not isinstance(name, str) or not name for name in fixed):
            raise ValueError("likelihood fixed parameters must be an ID mapping")
        if set(point) & set(fixed):
            raise ValueError("likelihood parameter cannot be both sampled point and fixed")
        coordinates = [(name, value, "sampled_point") for name, value in point.items()]
        for name, record in fixed.items():
            if not isinstance(record, dict) or "value" not in record:
                raise ValueError("likelihood fixed parameter records require a value")
            coordinates.append((name, record["value"], "fixed"))
        for name, value, kind in sorted(coordinates):
            parameter = COBAYA_PARAMETER_IDS.get(name) if cobaya else None
            parameter = parameter or "likelihood.point." + name
            likelihood_parameters.append({"name": name, "id": parameter, "kind": kind, "value": deepcopy(value)})
            if isinstance(value, (int, float)) and not isinstance(value, bool):
                try:
                    scalar = math.isfinite(value)
                except OverflowError:
                    scalar = False
                if scalar:
                    scalar_likelihood_ids.add(parameter)
            add(parameter, {"kind": "likelihood_point" if kind == "sampled_point" else "likelihood_fixed",
                            "parameter_name": name,
                            "declaration": "exact_cobaya_alias" if cobaya and name in COBAYA_PARAMETER_IDS else "unclassified_point_name"})

    inventory = []
    for ident in sorted(uses):
        info = metadata.get(ident, CANONICAL_CLASSIFICATIONS.get(ident))
        canonical_count = CANONICAL_CLASSIFICATIONS.get(ident, {}).get("source_parameter_count")
        count = declared_counts.get(ident, canonical_count if canonical_count is not None else 1 if ident in scalar_likelihood_ids else None)
        count_basis = ("prediction_metadata" if ident in declared_counts else "explicit_canonical_map" if canonical_count is not None
                       else "reported_scalar_coordinate" if ident in scalar_likelihood_ids else "unknown")
        inventory.append({"id": ident,
                          "category": info["category"] if info else "unclassified",
                          "classification_basis": "prediction_metadata" if ident in metadata else "explicit_canonical_map" if info else "none",
                          "classification_declarations": metadata_origins.get(ident, []),
                          "source_parameter_count": count, "parameter_count_basis": count_basis,
                          "note": info["note"] if info else "No explicit classification supplied; the name alone is not evidence of parameter role.",
                          "uses": uses[ident]})
    counts = Counter(item["category"] for item in inventory)
    warnings = [{"code": "independence_unverified", "ids": [], "message": "Declared labels are not a complete or independent free-parameter census. No model-complexity ordering follows from these counts."}]
    overlaps = [
        ("fermi_constant_muon_lifetime", {"weak.fermi_constant", "particle.muon.lifetime"},
         "G_F is extracted from muon lifetime with electroweak/QED inputs. Counting both labels as independent parameters may double count shared calibration information."),
        ("hubble_acoustic_parameterization", {"cosmology.H0", "cosmology.theta_mc_100"},
         "The likelihood uses H0 while catalogue summaries use theta_MC. They are alternative coordinates in the reference cosmology; their model-dependent relation has not been resolved in this inventory."),
        ("rydberg_alpha_electron_mass", {"atomic.rydberg_constant", "em.alpha_zero", "particle.electron.mass"},
         "R_infinity = alpha^2 m_e c/(2h) in the reference. These calibration labels must not automatically be counted as independent parameters."),
    ]
    for code, ids, message in overlaps:
        if ids <= uses.keys():
            warnings.append({"code": code, "ids": sorted(ids), "message": message})
    unknown = [item["id"] for item in inventory if item["category"] == "unclassified"]
    if unknown:
        warnings.append({"code": "unclassified_inputs", "ids": unknown, "message": "Some declared inputs have no explicit category."})
    if undeclared_rows:
        warnings.append({"code": "missing_dependency_declarations", "ids": sorted(undeclared_rows), "message": "These derived records omit input_ids; this does not establish that they use zero inputs."})
    if nuisance_labels:
        warnings.append({"code": "unresolved_nuisance_labels", "ids": [], "message": "Free-text nuisance declarations may each bundle several quantities or describe the same quantity differently. Label count is not parameter dimension."})
    if likelihood_evaluation is not None:
        warnings.append({"code": "likelihood_inventory_incomplete" if has_likelihood_inventory else "likelihood_point_only", "ids": [],
                         "message": "The likelihood inventory includes its reported evaluation point and available fixed coordinates. Fixed values are model assumptions, not free or fitted dimensions. Marginalized nuisances and hidden calibrations may still be absent." if has_likelihood_inventory
                         else "The likelihood inventory covers its reported evaluation point only. Fixed parameters, marginalized nuisances, priors and hidden calibrations may be absent; point coordinates are not necessarily fitted parameters."})
    unknown_counts = [item["id"] for item in inventory if item["source_parameter_count"] is None]
    known_counts = [item for item in inventory if item["source_parameter_count"] is not None]
    warnings.append({"code": "coefficient_counts_not_independent", "ids": unknown_counts,
                     "message": "The coefficient subtotal sums only stated bundle multiplicities or explicit scalar coordinates. Unknown multiplicities are not assumed to be one; shared calibrations and alternative coordinates can still overlap. It is not an independent-parameter count or a lower bound on model dimension."})
    unused_metadata = sorted(set(metadata) - uses.keys())
    if unused_metadata:
        warnings.append({"code": "unused_classification_metadata", "ids": unused_metadata, "message": "Classification metadata without a declared input is not counted."})
    return {"schema_version": 1, "scope": "Declared input labels and conventional roles; not independent model complexity.",
            "complete": False, "independent_parameter_count": None,
            "catalogue_declared_input_count": len(scalar_ids), "catalogue_input_ids": sorted(scalar_ids),
            "input_row_count": len(input_rows), "active_prediction_count": len(active_rows),
            "open_or_missing_prediction_count": len(entries) - len(active_rows),
            "declared_inventory_count": len(inventory), "category_counts": {c: counts[c] for c in CATEGORIES},
            "inputs": inventory, "likelihood_parameters": likelihood_parameters,
            "source_parameter_tally": {"known_declared_coefficients": sum(item["source_parameter_count"] for item in known_counts),
                                       "known_count_input_ids": [item["id"] for item in known_counts],
                                       "unknown_count_input_ids": unknown_counts,
                                       "all_listed_ids_have_counts": not unknown_counts,
                                       "complete": False, "independent_parameter_count": None},
            "inventory_disclosures": inventory_disclosures,
            "nuisance_label_count": len(nuisance_labels),
            "nuisance_declarations": [{"label": label, "category": "nuisance", "entry_ids": sorted(ids)} for label, ids in sorted(nuisance_labels.items())],
            "warnings": warnings}
