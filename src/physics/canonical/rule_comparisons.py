"""Compare derived relations among catalogue rows after the force calculation has finished."""

import math
from fractions import Fraction


def compare_relations(entries, rows):
    checks = []
    seen = set()

    def linear(name, weights, units, assumptions, expected=0):
        if any(entries[i]["units"] != units for i in weights):
            raise ValueError(f"Mixed units in {name}")
        key = tuple(sorted(weights.items()))
        if key in seen:
            return
        seen.add(key)
        value = math.fsum(w * entries[i]["value"] for i, w in weights.items())
        check = {"model": name, "basis": "conditional", "weights": weights, "units": units,
                 "expected": expected, "observed": value, "residual": value - expected,
                 "assumptions": assumptions}
        # A descriptive envelope from quoted marginal error bars, also usable
        # for asymmetric errors. This is not a joint confidence interval.
        errors = [entries[i].get("uncertainty") for i in weights]
        if all(e is not None for e in errors):
            check["sum_of_absolute_weighted_marginal_errors"] = math.fsum(
                abs(w) * (max(e["plus"], e["minus"]) if isinstance(e, dict) else e)
                for w, e in zip(weights.values(), errors))
        checks.append(check)

    # h, c and e below are exact SI definitions for converting J to eV and
    # inverse metres to eV. R_infinity enters only on the observation side.
    hc_ev_m = 6.62607015e-34 * 299792458 / 1.602176634e-19
    for row in rows:
        for record in row["derivations"]:
            for rel in record.get("cross_row_relations", []):
                linear("Equal-constituent hadron pair energy", rel["weights_on_catalogue_energies"],
                       "MeV", [*record["assumptions"], rel["strength_assumption"]])
            rel = record.get("cross_row_constraint", {})
            if "weights_approx" in rel:
                weights = {row["id"]: 1, **{i: -w for i, w in zip(rel["basis_rows"], rel["weights_approx"])}}
                linear("Shared liquid-drop coefficients", weights, rel["units"], rel["assumptions"])
            elif row["id"] == "atomic.ionization.he.neutral" and "expected_ratio" in rel:
                he, rydberg = rel["rows"]
                if entries[he]["units"] != "eV" or entries[rydberg]["units"] != "m^-1":
                    raise ValueError("Unexpected helium ionization or Rydberg unit")
                observed = entries[he]["value"] / (hc_ev_m * entries[rydberg]["value"])
                estimate = float(Fraction(rel["expected_ratio"]))
                checks.append({"model": "Single-orbital helium energy", "basis": "conditional",
                               "rows": rel["rows"], "units": "Rydbergs", "expected": estimate,
                               "observed": observed, "residual": observed-estimate,
                               "assumptions": rel["assumptions"],
                               "interpretation": "In the specified nonrelativistic Hamiltonian the neutral "
                                                 "trial energy is an upper bound, hence its ionization energy "
                                                 "estimate is a lower bound when the ion energy is exact."})
                interval = record["variational_bound"]
                lo, hi = interval["lower_bound_approx"], interval["upper_bound_approx"]
                checks.append({"model": "Correlated helium ionization interval", "basis": "conditional",
                               "rows": interval["rows"], "units": "Rydbergs",
                               "lower": lo, "upper": hi, "observed": observed,
                               "measured_central_value_in_interval": lo <= observed <= hi,
                               "assumptions": interval["assumptions"]})
    return {"scope": "Relations among existing observations. No observed value enters their derivation.",
            "comparison": "Residuals compare measured central values without a joint likelihood or model-error fit.",
            "comparisons": checks}
