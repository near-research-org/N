"""Audit and score the existing physics models across the full observation catalogue."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

from run import Backend, HERE, REPO, SCORER, SetupError, checked_output, load_scorer, write_outputs
import deduced_replay


FORCE = REPO / "n/experiments/physics/spin-force"


def fixed_value(formulas):
    """Return a number only when every reading gives the same parameter-free value."""
    value = formulas[0]
    if value.is_real and value.is_finite and not value.free_symbols and all(
            formula == value for formula in formulas):
        return value
    return None


def spin_force(backend):
    sp = backend.sympy
    document = json.loads((FORCE / "hadrons.json").read_text())
    rest_energy_unit = sp.Symbol("E_0", positive=True)
    forms, models = {}, {}
    for kind, slots, spins in (("meson", "mn", "s"), ("baryon", "mno", "xyz")):
        source = FORCE / f"{kind}.n"
        forms[kind] = []
        for scope in backend.compile(source)["scopes"]:
            result = backend.mathematics.solve_scope(scope, inputs="a" + slots + spins)
            if (result.status != "solved" or len(result.solutions) != 1
                    or result.conditions != ((),)
                    or any(residual != 0 for residual in result.residuals[0])
                    or "M" not in result.solutions[0]):
                raise SetupError(f"could not deduce an exact symbolic mass from {source}")
            forms[kind].append((result.solutions[0]["M"], result.model.symbols))
        if not forms[kind]:
            raise SetupError(f"no mass equations in {source}")

    evidence, results = {}, {}
    mixtures = document["problem_cases"]["hadrons"]
    for hadron in [*document["hadrons"], *mixtures]:
        ident = hadron["id"]
        if ident is None:
            continue
        # For the two listed mixtures the approximation uses a weighted sum
        # of light and strange pairs. With equal constituents both terms are
        # identical for each scope, so the weights cancel.
        mixture = "assumed_mixture" in hadron
        if mixture and sum(map(sp.Rational, hadron["assumed_mixture"].values())) != 1:
            raise SetupError(f"{ident}: mixture weights must sum to one")
        kind = "meson" if mixture else hadron["kind"]
        spin = sp.Rational(hadron["spin"])
        if kind == "meson":
            bindings = {"s": (spin * (spin + 1) - sp.Rational(3, 2)) / 2}
        else:
            pair = sp.Rational(hadron["pair_spin"])
            neighbour = (spin * (spin + 1) - pair * (pair + 1) - sp.Rational(3, 4)) / 4
            bindings = {"x": (pair * (pair + 1) - sp.Rational(3, 2)) / 2,
                        "y": neighbour, "z": neighbour}
        if not mixture and list(bindings.values()) != list(map(sp.Rational, hadron["alignment"])):
            raise SetupError(f"{ident}: spin algebra disagrees with the hadron catalogue")
        slots = "mn" if kind == "meson" else "mno"
        bindings.update(dict.fromkeys(slots, sp.Integer(1)))
        internal = [sp.expand(expr.xreplace({symbols[key]: value for key, value in bindings.items()}))
                    for expr, symbols in forms[kind]]
        formulas = [rest_energy_unit * expr for expr in internal]
        value = fixed_value(formulas)
        if value is not None:
            results[ident] = value
        models[ident] = kind, formulas
        evidence[ident] = {"source": f"n/experiments/physics/spin-force/{kind}.n",
                           "mass_formulas": list(map(str, formulas)),
                           "internal_energy_formulas": list(map(str, internal)),
                           "mixture_assumption": hadron["assumption"] if mixture else None,
                           "free_parameters": sorted({str(symbol) for expression in formulas
                                                      for symbol in expression.free_symbols}),
                           "historical_role": hadron.get("role", "assumed mixture")}

    frontiers = {ident: (topic, group["why"]) for topic, group in document["not_reached"].items()
                 for ident in group["ids"] if ident not in evidence}
    for ident, (left, right) in document["mass_differences"].items():
        kind, left_forms = models[left]
        right_kind, right_forms = models[right]
        if kind != right_kind:
            raise SetupError(f"{ident}: different models on the two sides of the mass difference")
        differences = [sp.simplify(a - b) for a, b in zip(left_forms, right_forms)]
        value = fixed_value(differences)
        if value is not None:
            results[ident] = value
        else:
            frontiers[ident] = ("charge-state splittings", "The pair-energy equations leave the splitting unresolved.")
        evidence[ident] = {"source": f"n/experiments/physics/spin-force/{kind}.n", "mass_rows": [left, right],
                           "left_mass_formulas": list(map(str, left_forms)),
                           "right_mass_formulas": list(map(str, right_forms)),
                           "difference_formulas": list(dict.fromkeys(map(str, differences))),
                           "internal_energy_formulas": list(dict.fromkeys(
                               str(sp.simplify(expr / rest_energy_unit)) for expr in differences)),
                           "free_parameters": sorted({str(symbol) for expr in differences
                                                      for symbol in expr.free_symbols})}
    return results, evidence, frontiers


def quantum(backend, entries):
    sp = backend.sympy
    a, a2, b, b2 = 0, sp.pi / 2, sp.pi / 4, 3 * sp.pi / 4

    def correlation(x, y):
        # Conditional weights in the old shared-frame rule.
        return sp.simplify(sum(
            sp.Rational(1, 2) * first * (2 * sp.cos((x + shift - y) / 2)**2 - 1)
            for first, shift in ((1, sp.pi), (-1, 0))
        ))

    ideal = abs(correlation(a, b) - correlation(a, b2) + correlation(a2, b) + correlation(a2, b2))
    return {
        ident: [{
            "model": "Shared-frame photon correlation",
            "source": "n/experiments/physics/Lean/SharedFrame.lean",
            "engine": "symbolic algebra",
            "formula": f"Ideal angular settings give S = {ideal}",
            "value": None,
            "reason": "The measured correlation uses finite collection angles and measured polarizer transmissions and efficiencies. The ideal-angle identity leaves the apparatus-specific S undetermined.",
        }]
        for ident, entry in entries.items() if entry["area"] == "quantum"
        and ident == "quantum.chsh.aspect1982"
    }


def collect_models(backend, entries):
    from deduced_atomic import audit as atomic
    from deduced_cosmology import audit as cosmology
    from deduced_electroweak import audit as electroweak
    from deduced_gravity import audit as gravity
    from deduced_hadrons import audit as hadrons

    # Pass measurement definitions and units to the solvers. Only the scorer
    # sees values, uncertainties, calibrations and reference predictions.
    metadata = {
        ident: {key: entry[key] for key in ("id", "area", "quantity", "units", "kind", "nuclide",
                                            "atomic_number") if key in entry}
        for ident, entry in entries.items()
    }
    candidates = {ident: [] for ident in entries}
    for audit in (atomic, cosmology, electroweak, gravity, hadrons, quantum):
        for ident, records in audit(backend, metadata).items():
            if ident not in candidates:
                raise SetupError(f"{audit.__module__}: unknown observation {ident}")
            if not records:
                raise SetupError(f"{audit.__module__}: empty audit record for {ident}")
            candidates[ident].extend(records)

    results, evidence, frontiers = spin_force(backend)
    for ident in (evidence.keys() | frontiers.keys()) & entries.keys():
        detail = evidence.get(ident, {})
        formulas = detail.get("difference_formulas", detail.get("mass_formulas", ()))
        if ident in results:
            reason = None
        elif ident in frontiers:
            reason = frontiers[ident][1]
        else:
            reason = ("This pair-energy approximation takes a as an input. "
                      "Converting its internal energy to MeV also requires the constituent rest energy in MeV.")
        assumptions = []
        if formulas:
            assumptions.append("Every constituent has rest energy one in internal units. E_0 is that unit in MeV.")
        if detail.get("mixture_assumption"):
            assumptions.append("This calculation weights component energies using the catalogue's mixture ("
                               + detail["mixture_assumption"] + ").")
        candidates[ident].append({
            "model": "Hadron pair-energy approximation",
            "source": detail.get("source", "n/experiments/physics/spin-force/hadrons.json"),
            "engine": "canonical N" if formulas else "model scope",
            "formula": " or ".join(formulas) if formulas else None,
            "value": results.get(ident),
            "reason": reason,
            "parameters": detail.get("free_parameters", []),
            "assumptions": assumptions,
            "internal_energy_formulas": detail.get("internal_energy_formulas", []),
        })
        if "mass_formulas" in detail:
            candidates[ident].insert(0, {
                "model": "Spin force integrated over all spins within reach",
                "source": "n/experiments/physics/ToE/src/force/README.md",
                "engine": "source audit", "formula": None, "value": None,
                "reason": "The force model leaves the bound-state calculation open. "
                          "It has yet to derive the energy of this hadron from the integral over spins.",
            })
    uncovered = [ident for ident, records in candidates.items() if not records]
    if uncovered:
        raise SetupError("missing equation audit for: " + ", ".join(sorted(uncovered)))
    return candidates


def prediction_for(backend, ident, entry, candidates):
    sp = backend.sympy
    numeric = []
    for candidate in candidates:
        value = candidate["value"]
        if value is None:
            if not candidate.get("reason"):
                raise SetupError(f"{ident}: a blank model result needs a reason")
            continue
        if candidate.get("units", entry["units"]) != entry["units"]:
            raise SetupError(f"{ident}: model and catalogue units disagree")
        if type(value) is int:
            value = sp.Integer(value)
        if (not isinstance(value, sp.Expr) or value.has(sp.Float) or value.free_symbols
                or value.is_real is not True or value.is_finite is not True):
            raise SetupError(f"{ident}: the model result must be an exact real number")
        numeric.append((value, candidate["model"]))
    if not numeric:
        return None, "undetermined"
    first = numeric[0][0]
    if any(sp.simplify(value - first) != 0 for value, _ in numeric):
        return None, "conflicting models"
    note = "Exact consequence of " + ", ".join(dict.fromkeys(model for _, model in numeric)) + "."
    return {"status": "derived", "value": float(first), "uncertainty": 0.0,
            "units": entry["units"], "input_ids": [], "note": note}, "computed"


def run(options):
    scoring = load_scorer()
    catalogue = scoring.load_catalogue(options.catalogue)
    entries = {entry["id"]: entry for entry in catalogue["entries"]}
    backend = Backend(options.bend)
    candidates = collect_models(backend, entries)
    replay = deduced_replay.audit(backend, entries)
    predictions, outcomes = {}, {}
    for ident, entry in entries.items():
        prediction, outcome = prediction_for(backend, ident, entry, candidates[ident])
        if prediction:
            predictions[ident] = prediction
        outcomes[ident] = outcome
    scored = {row["id"]: row for row in scoring.score(catalogue, predictions)["rows"]}
    rows = []
    for ident, entry in entries.items():
        records = candidates[ident]
        reasons = list(dict.fromkeys(
            f"{record['model']} — {record['reason']}" if len(records) > 1 else record["reason"]
            for record in records if record.get("reason")))
        outcome = outcomes[ident]
        if outcome == "conflicting models":
            reasons.insert(0, "Existing equations give different exact values. Selecting between them requires a physical derivation.")
        row = {"id": ident, "area": entry["area"], "quantity": entry["quantity"],
               "units": entry["units"], "observed": entry.get("value"),
               "observation_uncertainty": entry.get("uncertainty"),
               "prediction": predictions.get(ident, {}).get("value"),
               "verdict": scored[ident]["verdict"], "pull": scored[ident]["pull"],
               "status": outcome, "why_blank": " ".join(reasons) if ident not in predictions else None,
               "models": [dict(record, value=str(record["value"]) if record["value"] is not None else None)
                          for record in records]}
        if ident in replay:
            row["symbolic_n_replay"] = replay[ident]
        rows.append(row)
    rows.sort(key=lambda row: (row["prediction"] is not None, row["area"], row["id"]))
    blanks = [row for row in rows if row["prediction"] is None]
    coverage = {"catalogue_rows": len(rows), "audited": len(candidates), "predicted": len(predictions),
                "blank": len(blanks), "symbolic_n_replays": len(replay),
                "verdicts": dict(Counter(row["verdict"] for row in rows)),
                "by_area": {area: dict(Counter(row["status"] for row in rows if row["area"] == area))
                            for area in sorted({row["area"] for row in rows})}}
    paths = {record["source"].split(":")[0] for records in candidates.values() for record in records}
    paths |= {step["source"] for record in replay.values() for step in record["steps"]}
    paths |= {record["manifest"] for record in replay.values()}
    paths.add("n/experiments/physics/spin-force/hadrons.json")
    sources = {path: hashlib.sha256((REPO / path).read_bytes()).hexdigest() for path in sorted(paths)}
    report = {"scope": "full physics catalogue",
              "status": "existing model consequences",
              "source_sha256": sources, "coverage": coverage, "rows": rows}
    return {"predictions.json": predictions, "report.json": report, "coverage.json": coverage}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue", type=Path, default=SCORER / "catalogue")
    parser.add_argument("--output", type=Path, default=REPO / ".build" / "physics-deduced")
    parser.add_argument("--bend", help="Bend 2 executable (or set FTN_BEND)")
    options = parser.parse_args()
    try:
        output = checked_output(options.output, HERE)
        documents = run(options)
        write_outputs(output, documents)
    except (SetupError, OSError, ValueError) as error:
        print(f"deduced physics: {error}", file=sys.stderr)
        return 2
    print(json.dumps(documents["coverage.json"], indent=2))
    print(f"Report: {output / 'report.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
