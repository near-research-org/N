#!/usr/bin/env python3
"""Carry the prior model's four-strength fit through canonical N, and say how far that goes.

The prior model (experiments/physics/ToE/src/suite/nuclei.py:30) chooses the four strengths
a_V, a_S, a_A, a_P of its nuclear-binding formula by a numerical least-squares
fit on nine measured nuclei.  N has no way to say "the choice with the smallest
error".  This fit is linear in the four strengths, so its minimiser is the one
solution of four stationarity equations (the normal equations), and those are
a finite text.  They are written out in binding_fit.n:

  scope 1   the features of one nucleus (what multiplies each strength, and the
            charge term), in keV per nucleon;
  scope 2   for each of the nine training nuclei its residual (formula minus
            measurement), and the four equations "the residuals, weighted by
            each feature, sum to zero".

This script
  1. runs scope 1 nine times through N (Bend frontend, then solve_scope);
  2. solves scope 2 through N, binding the nine catalogue measurements and the
     features from step 1 (rounded to 50 digits: SymPy cannot carry nine
     different cube roots exactly through a linear solve);
  3. evaluates binding_per_nucleon.n with the strengths N found;
  4. compares with the prior model's fitted strengths and frozen predictions.

What this does not show.  Taking the derivative that turns "smallest" into
four equations was done outside N, by hand (experiments/physics/Lean/NuclearFitModel.lean
proves that a solution of these equations is a global minimiser, and the only
one when the nine nuclei pin all four strengths down).  It is not a derivation
from FTN, and no number here is a new prediction of FTN.  The
manifest keeps the prior model's own fitted strengths as labelled inputs; this
file is a side check and feeds nothing to the scorer.

Run from the repository root:
  uv run --quiet --with sympy==1.14.0 python experiments/physics/canonical/nuclear/binding_fit_check.py
Add --write to refresh binding_fit_check.json beside this file.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO))

DIGITS = 50  # chained values enter the next scope as exact decimals with this many digits
CATALOGUE = REPO / "experiments/physics" / "scorer" / "catalogue" / "nuclei.json"
PRIOR = REPO / "experiments/physics" / "ToE" / "inventions/n" / "predictions.json"
PREFIX = "nuclear.binding_per_nucleon."

# The prior model's own fitted strengths (the doubles its optimiser returned; see manifest.json).
PRIOR_FIT = {"v": "15.058911706016742", "s": "15.932176437993782", "x": "20.78271049003831", "p": "8.739836526602337"}
NAMES = {"v": "volume a_V", "s": "surface a_S", "x": "exclusion a_A", "p": "pairing a_P"}
CONSTANTS = {"q": "1.43996", "r": "1.29"}  # e^2/(4 pi eps0) in MeV fm; touching distance in fm

# Letters of binding_fit.n scope 2: one letter per training nucleus and role, in this order.
TRAIN = ("n14", "o16", "al27", "ca40", "fe56", "zr90", "sn120", "pb208", "u238")
ROLES = {
    "measured": "abcdefghi",          # bound: catalogue binding energy per nucleon, keV
    "charge": "jklmnoqru",            # bound: charge term, keV per nucleon (scope 1 output d)
    "surface": "ABCDEFGHI",           # bound: surface feature (scope 1 output a)
    "exclusion": "JKLMNOPQR",         # bound: exclusion feature (scope 1 output b); absent when N = Z
    "pairing": "αβγδζηθικ",           # bound: pairing feature (scope 1 output g); absent for odd mass
    "residual": "λμνξπρσφψ",          # solved: formula minus measurement, keV per nucleon
    "surface_base": "БГДЖЗИЛПФ",      # solved: e^(surface feature)
    "exclusion_base": "бгджзилпф",    # solved: e^(exclusion feature)
    "pairing_base": "ΓΔΘΛΞΠΣΦΨ",      # solved: e^(pairing feature)
}


def pairing_sign(A, Z):
    N = A - Z
    return 1 if (Z % 2 == 0 and N % 2 == 0) else -1 if (Z % 2 and N % 2) else 0


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    import sympy as sp
    from inventions.n.canonical.compiler import compile_file
    from inventions.n.canonical.math import solve_scope

    def rounded(value):
        return sp.Rational(str(sp.N(value, DIGITS)))

    def solved(scope, inputs, what):
        result = solve_scope(scope, inputs=inputs)
        if result.status != "solved" or len(result.solutions) != 1:
            raise SystemExit(f"{what}: the backend reports {result.status} {result.diagnostics}")
        if any(residual != 0 for residual in result.residuals[0]):
            raise SystemExit(f"{what}: an equation is not verified")
        return result.solutions[0]

    entries = {entry["id"]: entry for entry in json.loads(CATALOGUE.read_text(encoding="utf-8"))["entries"]}
    prior = json.loads(PRIOR.read_text(encoding="utf-8"))
    fit_scopes = compile_file(HERE / "binding_fit.n")["scopes"]
    formula_scopes = compile_file(HERE / "binding_per_nucleon.n")["scopes"]
    constants = {letter: sp.Rational(text) for letter, text in CONSTANTS.items()}
    started = time.time()

    # 1. Features of the nine training nuclei.
    bound, features = {}, []
    for index, name in enumerate(TRAIN):
        entry = entries[PREFIX + name]
        A, Z = entry["nuclide"]["A"], entry["nuclide"]["Z"]
        solution = solved(fit_scopes[0], {"A": sp.Integer(A), "Z": sp.Integer(Z), **constants}, f"features of {name}")
        letter = {role: letters[index] for role, letters in ROLES.items()}
        bound[letter["measured"]] = sp.Rational(entry["source_text"]["value"])
        bound[letter["charge"]] = rounded(solution["d"])
        bound[letter["surface"]] = rounded(solution["a"])
        if A != 2 * Z:
            bound[letter["exclusion"]] = rounded(solution["b"])
        if pairing_sign(A, Z):
            bound[letter["pairing"]] = rounded(solution["g"])
        features.append({"nucleus": name, "A": A, "Z": Z, "pairing_sign": pairing_sign(A, Z), "letters": letter,
                         "measured_keV_per_nucleon": entry["source_text"]["value"],
                         "surface_feature": float(solution["a"]), "exclusion_feature": float(solution["b"]),
                         "pairing_feature": float(solution["g"]), "charge_term_keV_per_nucleon": float(solution["d"])})

    # 2. The normal equations.
    solution = solved(fit_scopes[1], bound, "normal equations")
    strengths = {letter: solution[letter] for letter in "vsxp"}
    for item in features:
        item["residual_keV_per_nucleon"] = float(solution[item["letters"]["residual"]])
    strength_rows = {}
    for letter in "vsxp":
        reference = float(PRIOR_FIT[letter])
        value = float(strengths[letter])
        strength_rows[letter] = {"strength": NAMES[letter], "through_N_MeV": str(sp.N(strengths[letter], 25)),
                                 "prior_fit_MeV": PRIOR_FIT[letter],
                                 "relative_difference": abs(value - reference) / abs(reference)}

    # 3. and 4. Evaluate the formula with the strengths N found; compare with the frozen predictions.
    rows, worst = [], 0.0
    chained = {letter: rounded(value) for letter, value in strengths.items()}
    for ident, prediction in prior.items():
        if not ident.startswith(PREFIX):
            continue
        entry = entries[ident]
        A, Z = entry["nuclide"]["A"], entry["nuclide"]["Z"]
        sign = pairing_sign(A, Z)
        scope = formula_scopes[{1: 0, 0: 1, -1: 2}[sign]]
        inputs = {"A": sp.Integer(A), "Z": sp.Integer(Z), **constants,
                  **{letter: chained[letter] for letter in ("vsxp" if sign else "vsx")}}
        value = float(sp.N(solved(scope, inputs, ident)["y"], 34))
        difference = abs(value - prediction["value"]) / abs(prediction["value"])
        worst = max(worst, difference)
        rows.append({"id": ident, "prior_status": prediction["status"], "through_N_from_the_nine_measurements": value,
                     "frozen_prior_value": prediction["value"], "relative_difference": difference})

    record = {
        "statement": ("Side check, not part of the manifest: the prior model's least-squares fit carried through canonical N "
                      "as its four hand-derived normal equations. Shows what N can hold of a linear fit; it is not a derivation "
                      "from FTN and no value here is a new prediction of FTN."),
        "sources": {"features": "binding_fit.n scope 1", "normal_equations": "binding_fit.n scope 2",
                    "formula": "binding_per_nucleon.n", "prior_fit": "experiments/physics/ToE/src/suite/nuclei.py:30"},
        "bound_numbers": {"catalogue_measurements": [PREFIX + name for name in TRAIN],
                          "measured_not_in_catalogue": {"q": CONSTANTS["q"] + " MeV fm, e^2/(4 pi eps0)"},
                          "prior_model_chosen": {"r": CONSTANTS["r"] + " fm, touching distance"},
                          "row_parameters": "A and Z of each nucleus",
                          "fitted_numbers_bound": 0},
        "chain": f"scope 1 (nine runs) -> scope 2 -> binding_per_nucleon.n; chained values rounded to {DIGITS} digits",
        "letters_of_scope_2": {"order_of_nuclei": list(TRAIN), "roles": ROLES,
                               "others": {"t": "ten", "T": "thousand", "Ω": "e^1000, the volume feature as a base",
                                          "v": "a_V", "s": "a_S", "x": "a_A", "p": "a_P"}},
        "training_nuclei": features,
        "strengths": strength_rows,
        "largest_strength_difference_from_the_prior_fit": max(item["relative_difference"] for item in strength_rows.values()),
        "predictions": rows,
        "largest_prediction_difference_from_the_frozen_prior_values": worst,
        "why_they_differ": ("The prior optimiser (scipy least_squares, default tolerances) stopped about 1e-8 short of the exact "
                            "minimum; the normal equations give the exact minimum. experiments/physics/Lean/NuclearFitData-validation.json "
                            "records the same gap for the Lean port."),
    }
    print(f"strengths through N from the nine catalogue measurements ({time.time() - started:.1f} s):")
    for letter, item in strength_rows.items():
        print(f"  {item['strength']:14s} {item['through_N_MeV']}  prior fit {item['prior_fit_MeV']}  "
              f"relative difference {item['relative_difference']:.2e}")
    print(f"{len(rows)} nuclei evaluated; largest relative difference from the frozen prior values: {worst:.2e}")
    if "--write" in argv:
        path = HERE / "binding_fit_check.json"
        path.write_text(json.dumps(record, indent=1, ensure_ascii=False, allow_nan=False) + "\n", encoding="utf-8")
        print(f"written: {path}")
    return 0 if worst < 1e-9 else 1


if __name__ == "__main__":
    raise SystemExit(main())
