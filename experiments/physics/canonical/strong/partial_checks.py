#!/usr/bin/env python3
"""Side checks for the strong domain: where the line falls on what N could not compute.

The manifest beside this file records 23 hadron masses of the prior model
(experiments/physics/ToE/src/suite/spectrum.py, quarks.py) as "resisted", and keeps the
prior model's fitted numbers as labelled inputs on the 10 baryon rows it does
compute.  This script backs the three statements the manifest makes about
those rows.  It is a side check: it feeds nothing to the scorer, and nothing
here is a derivation from FTN or a new prediction of FTN.

1. The baryon fit is an exact solve, and it is a scope.
   The prior model fits six numbers (four quark masses, a strength, an offset)
   on six training baryons, so its least-squares fit has a zero-residual
   solution.  baryon_fit.n states the six training equations as one scope
   (scope 1; scope 2 spells each product through an auxiliary base).  SymPy
   cannot solve either whole.  Chain used here: scope 3 (the three differences
   of training rows and one product, taken by hand from scope 1) gives
   u = K/m_n^2; scope 2 with that single number bound is then solved and
   certified by the backend for all six fitted numbers.  They are compared
   with the prior model's optimiser output, and the frozen baryon predictions
   are recomputed from them through baryon_masses.n.

2. Radial mesons (heavy pairs and heavy-light): everything but the wave.
   meson_assembly.n is the closed-form part, M = m1 + m2 + E + E_ss + E_ls +
   E_t + C.  The wave's energy E and three averages over its shape come from
   the prior model's 1500-point eigen-solver; they are supplied as numbers.

3. Light mesons (rotating pull): everything but the arcs and the root.
   rotating_pull_assembly.n is the whole formula with the turning rate and the
   two swept arcs (arcsin of each end's speed) supplied as numbers.

The supplied numbers are stored in partial_checks.json ("supplied").  They
were produced by --recompute, which executes copies of the prior model's own
scripts in a temporary folder (nothing in the repository is written) and
needs numpy and scipy.

Run from the repository root:
  uv run --quiet --with sympy==1.14.0 python experiments/physics/canonical/strong/partial_checks.py
  uv run --quiet --with sympy==1.14.0 --with numpy --with scipy \
      python experiments/physics/canonical/strong/partial_checks.py --recompute
Add --write to refresh partial_checks.json; --whole-fit SECONDS also asks the
backend for the whole fit in one scope and records what it answers.
"""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import math
from pathlib import Path
import shutil
import signal
import sys
import tempfile
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO))

SUITE = REPO / "experiments/physics" / "ToE" / "inventions/n" / "suite"
PRIOR = REPO / "experiments/physics" / "ToE" / "inventions/n" / "predictions.json"
STORE = HERE / "partial_checks.json"
DIGITS = 50  # chained values enter the next scope as exact decimals with this many digits

# Training masses of the baryon fit, as the prior model hard-codes them (spectrum.py:109-119), in MeV.
TRAINING = {"P": ("938.27", "proton", "particle.proton.mass"), "D": ("1383.7", "Sigma(1385)0", "pdg.b043m0"),
            "L": ("1115.68", "Lambda", "pdg.s018m"), "O": ("1672.45", "Omega-", "pdg.s024m"),
            "H": ("2286.46", "Lambda_c+", "pdg.s033m"), "B": ("5619.6", "Lambda_b0", "pdg.s040m")}
# Derived baryon rows of the strong area: (scope of baryon_masses.n, like quark, odd quark).
BARYONS = {"pdg.b043m_plus": (1, "n", "s"), "pdg.b043m_minus": (1, "n", "s"),
           "pdg.b049m0": (1, "s", "n"), "pdg.b049m_minus": (1, "s", "n"),
           "pdg.b104m_plus_plus": (2, "n", "c"), "pdg.b104m_plus": (2, "n", "c"), "pdg.b104m0": (2, "n", "c"),
           "pdg.b115m_plus_plus": (1, "n", "c"), "pdg.b115m_plus": (1, "n", "c"), "pdg.b115m0": (1, "n", "c")}
# Resisted rows of the strong area.
RADIAL = ("pdg.m056m", "pdg.m055m", "pdg.m144m", "pdg.m059m", "pdg.m071m", "pdg.m053m",
          "pdg.m171m", "pdg.m076m", "pdg.m077m", "pdg.m079m", "pdg.m080m", "pdg.m081m", "pdg.m048m", "pdg.m047m",
          "pdg.m061m", "pdg.m172m", "pdg.m173m", "pdg.m121m", "pdg.m148m")
LIGHT = ("pdg.m001m", "pdg.m005m", "pdg.m018m2", "pdg.m022m4")


class Timeout(BaseException):
    pass


def deadline(seconds, function):
    def expire(signum, frame):
        raise Timeout()
    previous = signal.signal(signal.SIGALRM, expire)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        return function()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


# ---------------------------------------------------------------------------
# The prior model's own numbers (only with --recompute; needs numpy and scipy)
# ---------------------------------------------------------------------------

def recompute():
    """Execute copies of spectrum.py and quarks.py in a temporary folder and read off what they pass through."""
    import numpy as np
    from scipy.optimize import brentq

    with tempfile.TemporaryDirectory(prefix="strong-prior-") as temp:
        for name in ("spectrum.py", "quarks.py"):
            shutil.copy(SUITE / name, Path(temp) / name)
        path = Path(temp) / "spectrum.py"
        space = {"__file__": str(path), "__name__": "prior_spectrum"}
        with contextlib.redirect_stdout(io.StringIO()):
            exec(compile(path.read_text(encoding="utf-8"), str(path), "exec"), space)  # writes only into temp
    frozen = json.loads((SUITE / "spectrum.json").read_text(encoding="utf-8"))
    for ident, item in space["out"].items():
        if item["value"] != frozen[ident]["value"]:
            raise SystemExit(f"the re-run does not reproduce spectrum.json at {ident}: {item['value']!r} vs {frozen[ident]['value']!r}")
    hc, levels, spin_weights, table = space["hc"], space["levels"], space["ST"], space["MES"]
    heavy, heavy_light, baryons = (list(map(float, space[name])) for name in ("PA", "PB_", "PB"))
    supplied = {
        "how": "python experiments/physics/canonical/strong/partial_checks.py --recompute --write "
               "(copies of the prior model's spectrum.py and quarks.py executed in a temporary folder; "
               "the re-run reproduces every value of spectrum.json exactly)",
        "fits": {
            "heavy_pairs": dict(zip(("m_c", "m_b", "a_s", "sigma", "smear", "C"), heavy[2:])),
            "heavy_light": {"m_n": heavy_light[0], "m_s": heavy_light[1], "C": heavy_light[7]},
            "rotating_light": {"sigma": float(space["qsig"]), "a": float(space["qa"]),
                               **{"m_" + key: float(value) for key, value in space["qm"].items()}},
            "baryons": dict(zip(("m_n", "m_s", "m_c", "m_b", "kappa", "C"), baryons)),
        },
        "radial": {}, "light": {},
    }
    for ident in RADIAL:
        q1, q2, n, L, S, J = table[ident][:6]
        p = heavy if q2 in "cb" else heavy_light
        mass = dict(n=p[0], s=p[1], c=p[2], b=p[3])
        a, sig, smear, offset = p[4], p[5], p[6], p[7]
        m1, m2 = mass[q1], mass[q2]
        mu = m1*m2/(m1 + m2)
        sg = sig*1000/hc
        r, w, v = levels(mu, L, lambda r: -4*a/3*hc/r + sg*r, n)
        u2 = v[:, n - 1]**2
        dr = r[1] - r[0]
        delta = (smear/math.sqrt(math.pi))**3*np.exp(-(smear*r)**2)
        contact = float(np.sum(u2/(4*math.pi*r**2)*delta*4*math.pi*r**2)*dr)
        ls, tensor = spin_weights(L, S, J)
        supplied["radial"][ident] = {
            "quarks": q1 + q2, "n": n, "L": L, "S": S, "J": J, "sector": "heavy_pairs" if q2 in "cb" else "heavy_light",
            "m1": float(m1), "m2": float(m2), "a_s": float(a), "sigma": float(sig), "C": float(offset),
            "spin_spin_weight": "1/4" if S == 1 else "-3/4",
            "spin_orbit_weight": str(as_fraction(ls)), "tensor_weight": str(as_fraction(tensor)),
            "E": float(w[n - 1]), "contact": contact,
            "inverse_cube": float(np.sum(u2/r**3)*dr), "inverse": float(np.sum(u2/r)*dr),
        }
    quark, sigma, offset, energy_spin = space["qm"], space["qsig"], space["qa"], space["qns"]["EJ"]
    for ident in LIGHT:
        q1, q2, J, _ = space["light"][ident]
        m1, m2, target = quark[q1], quark[q2], J - offset
        omega = brentq(lambda o: energy_spin(o, m1, m2, sigma)[1] - target, 1e-4, 1e4)
        arcs = []
        for m in (m1, m2):
            x = sigma/(m*omega)
            arcs.append(math.asin(x/math.sqrt(1 + x*x)))
        supplied["light"][ident] = {"quarks": q1 + q2, "J": J, "m1": float(m1), "m2": float(m2), "sigma": float(sigma),
                                    "spin_target": float(target), "omega": float(omega), "arc1": arcs[0], "arc2": arcs[1]}
    return supplied


def as_fraction(number):
    """The spin weights are small fractions (-2, -2/3, 1/3, -1/15, ...) held as doubles by the prior model."""
    from fractions import Fraction
    return Fraction(number).limit_denominator(1000)


# ---------------------------------------------------------------------------
# Through N
# ---------------------------------------------------------------------------

class N:
    def __init__(self):
        import sympy
        from inventions.n.canonical import compiler, math as mathematics
        self.sp, self.compiler, self.mathematics = sympy, compiler, mathematics
        self.compiled = {}

    def number(self, text):
        return self.sp.Rational(str(text))

    def rounded(self, value):
        return self.sp.Rational(str(self.sp.N(value, DIGITS)))

    def solve(self, source, scope, bindings, domains=None):
        if source not in self.compiled:
            self.compiled[source] = self.compiler.compile_file(HERE / source)
        inputs = {letter: (self.sp.pi if value == "pi" else value if isinstance(value, self.sp.Expr) else self.number(value))
                  for letter, value in bindings.items()}
        assumptions = {letter: dict.fromkeys(words, True) for letter, words in (domains or {}).items()}
        return self.mathematics.solve_scope(self.compiled[source]["scopes"][scope - 1], inputs=inputs, assumptions=assumptions)

    def one(self, source, scope, bindings, domains=None):
        result = self.solve(source, scope, bindings, domains)
        if result.status != "solved" or len(result.solutions) != 1:
            raise SystemExit(f"{source} scope {scope}: the backend reports {result.status} with {len(result.solutions)} assignment(s)")
        return result.solutions[0]


def relative(value, reference):
    return abs(value - reference)/abs(reference)


def baryon_fit(n, supplied, prior, whole_fit_seconds):
    sp = n.sp
    training = {letter: item[0] for letter, item in TRAINING.items()}
    report = {"training_masses_MeV": {letter: {"value": value, "baryon": name, "catalogue_row": row}
                                      for letter, (value, name, row) in TRAINING.items()}}
    whole = n.solve("baryon_fit.n", 1, training)
    report["scope_1_solved_whole"] = whole.status
    if whole_fit_seconds:
        started = time.time()
        try:
            answer = deadline(whole_fit_seconds, lambda: n.solve("baryon_fit.n", 2, training, {"v": ["positive"]}).status)
        except Timeout:
            answer = f"no answer within {whole_fit_seconds:g} s"
        except Exception as failure:  # SymPy can fail in ways it does not document
            answer = f"{type(failure).__name__}: {str(failure)[:120]}"
        report["scope_2_solved_whole"] = answer
        report["scope_2_solved_whole_seconds"] = round(time.time() - started, 1)
    core = n.one("baryon_fit.n", 3, {letter: training[letter] for letter in "PDLO"}, {"v": ["positive"]})
    fit = n.one("baryon_fit.n", 2, {**training, "u": core["u"]})
    kappa = n.one("baryon_fit.n", 4, {"K": fit["K"]})["k"]
    report["chain"] = "baryon_fit.n scope 3 (u, with v positive) -> scope 2 with u bound (backend status solved) -> scope 4 (kappa)"
    report["u"] = {"exact": str(core["u"]), "value": float(core["u"])}
    exact = {"m_n": fit["n"], "m_s": fit["s"], "m_c": fit["c"], "m_b": fit["b"], "kappa": kappa, "C": fit["C"]}
    report["exact_m_n"] = str(fit["n"])
    report["fitted_numbers"] = {}
    for name, value in exact.items():
        optimiser = supplied["fits"]["baryons"][name]
        report["fitted_numbers"][name] = {"through_N": float(value), "prior_optimiser": optimiser,
                                          "relative_difference": float(relative(sp.N(value, 30), sp.Float(repr(optimiser), 30)))}
    report["largest_difference_from_the_prior_optimiser"] = max(item["relative_difference"] for item in report["fitted_numbers"].values())
    masses = {"n": fit["n"], "s": fit["s"], "c": fit["c"]}
    report["predictions"] = {}
    for ident, (scope, like, odd) in BARYONS.items():
        solved = n.one("baryon_masses.n", scope, {"a": n.rounded(masses[like]), "b": n.rounded(masses[odd]),
                                                  "k": n.rounded(kappa), "C": n.rounded(fit["C"])})
        value = float(solved["M"])
        report["predictions"][ident] = {"from_the_exact_solve": value, "frozen_prior_value": prior[ident],
                                        "relative_difference": relative(value, prior[ident])}
    report["largest_prediction_difference"] = max(item["relative_difference"] for item in report["predictions"].values())
    report["why_they_differ"] = ("The prior model's optimiser stops a few parts in 1e8 short of the exact root of its own six "
                                 "equations; the manifest binds the optimiser's doubles, so its rows match the frozen values to 1e-15.")
    return report


def radial(n, supplied, prior):
    report = {}
    for ident in RADIAL:
        item = supplied["radial"][ident]
        solved = n.one("meson_assembly.n", 1, {
            "p": "pi", "h": "197.327", "a": repr(item["a_s"]), "s": repr(item["sigma"]), "x": repr(item["m1"]), "y": repr(item["m2"]),
            "C": repr(item["C"]), "E": repr(item["E"]), "I": repr(item["contact"]), "j": repr(item["inverse_cube"]),
            "i": repr(item["inverse"]), "S": item["spin_spin_weight"], "L": item["spin_orbit_weight"], "T": item["tensor_weight"]})
        value = float(solved["M"])
        report[ident] = {"through_N_with_the_supplied_wave_numbers": value, "frozen_prior_value": prior[ident],
                         "relative_difference": relative(value, prior[ident])}
    return report


def light(n, supplied, prior):
    report = {}
    for ident in LIGHT:
        item = supplied["light"][ident]
        solved = n.one("rotating_pull_assembly.n", 1, {
            "m": repr(item["m1"]), "n": repr(item["m2"]), "s": repr(item["sigma"]), "o": repr(item["omega"]),
            "θ": repr(item["arc1"]), "φ": repr(item["arc2"])})
        value, spin = float(solved["M"]), float(solved["J"])
        report[ident] = {"through_N_with_the_supplied_rate_and_arcs": value, "frozen_prior_value": prior[ident],
                         "relative_difference": relative(value, prior[ident]),
                         "spin_through_N": spin, "spin_target": item["spin_target"], "spin_difference": abs(spin - item["spin_target"])}
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--recompute", action="store_true", help="regenerate the supplied numbers from the prior model's scripts (numpy, scipy)")
    parser.add_argument("--whole-fit", type=float, default=0.0, metavar="SECONDS",
                        help="also ask the backend for the whole baryon fit in one scope, waiting this long")
    parser.add_argument("--write", action="store_true", help="refresh partial_checks.json")
    options = parser.parse_args(argv)

    stored = json.loads(STORE.read_text(encoding="utf-8")) if STORE.is_file() else {}
    if options.recompute:
        supplied = recompute()
        if stored.get("supplied") and {k: v for k, v in stored["supplied"].items() if k != "how"} != \
                {k: v for k, v in supplied.items() if k != "how"}:
            print("note: the recomputed numbers differ from the stored ones (another numpy/scipy build?)")
    elif stored.get("supplied"):
        supplied = stored["supplied"]
    else:
        raise SystemExit("partial_checks.json holds no supplied numbers; run with --recompute")
    prior = {ident: float(item["value"]) for ident, item in json.loads(PRIOR.read_text(encoding="utf-8")).items()
             if item.get("value") is not None}

    n = N()
    started = time.time()
    document = {
        "statement": "Side checks, not part of the manifest and not sent to the scorer: the closed-form parts of the prior "
                     "model's hadron formulas computed through canonical N with the parts N cannot state supplied as numbers. "
                     "Not a derivation from FTN; no value here is a new prediction of FTN.",
        "supplied": supplied,
        "baryon_fit": baryon_fit(n, supplied, prior, options.whole_fit),
        "radial_mesons": radial(n, supplied, prior),
        "light_mesons": light(n, supplied, prior),
    }
    if not options.whole_fit and "scope_2_solved_whole" in stored.get("baryon_fit", {}):
        for key in ("scope_2_solved_whole", "scope_2_solved_whole_seconds"):
            document["baryon_fit"][key] = stored["baryon_fit"][key]
    worst_radial = max(item["relative_difference"] for item in document["radial_mesons"].values())
    worst_light = max(item["relative_difference"] for item in document["light_mesons"].values())
    worst_spin = max(item["spin_difference"] for item in document["light_mesons"].values())
    fit = document["baryon_fit"]
    document["summary"] = {
        "baryon_fit_largest_difference_from_the_prior_optimiser": fit["largest_difference_from_the_prior_optimiser"],
        "baryon_predictions_from_the_exact_solve_largest_difference": fit["largest_prediction_difference"],
        "radial_rows": len(RADIAL), "radial_largest_difference": worst_radial,
        "light_rows": len(LIGHT), "light_largest_difference": worst_light, "light_largest_spin_difference": worst_spin,
    }
    print(f"baryon fit as a scope: whole scope 1 -> {fit['scope_1_solved_whole']}"
          + (f"; whole scope 2 -> {fit['scope_2_solved_whole']}" if "scope_2_solved_whole" in fit else ""))
    print(f"  chained: {fit['chain']}")
    for name, item in fit["fitted_numbers"].items():
        print(f"  {name:6s} through N {item['through_N']!r:22}  prior optimiser {item['prior_optimiser']!r:22}  differ by {item['relative_difference']:.2e}")
    print(f"  10 baryon rows recomputed from the exact solve: largest difference from the frozen values {fit['largest_prediction_difference']:.2e}")
    print(f"radial mesons: {len(RADIAL)} rows through meson_assembly.n with E and three averages supplied: largest difference {worst_radial:.2e}")
    print(f"light mesons: {len(LIGHT)} rows through rotating_pull_assembly.n with the rate and two arcs supplied: "
          f"largest difference {worst_light:.2e}; spin condition met to {worst_spin:.1e}")
    print(f"({time.time() - started:.0f} s)")
    passed = (fit["largest_difference_from_the_prior_optimiser"] < 1e-6 and fit["largest_prediction_difference"] < 2e-9
              and worst_radial < 1e-12 and worst_light < 1e-12 and worst_spin < 1e-9)
    if options.write:
        STORE.write_text(json.dumps(document, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"written: {STORE}")
    print("result: " + ("every side check holds" if passed else "a side check fails"))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
