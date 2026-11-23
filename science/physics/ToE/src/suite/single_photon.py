"""Read the existing photon mass comparison and review one-photon observations.

This is a reading companion to the historical model in THEORY.md §3.5.
Direct optical measurements below use one signal photon per heralded trial.
The source, optical elements, and detectors are part of the experiment.
"""

import cmath
import json
import math
from pathlib import Path


HERE = Path(__file__).resolve().parent
PDG = "https://pdg.lbl.gov/2025/listings/rpp2025-list-photon.pdf"
GRANGIER = "https://doi.org/10.1209/0295-5075/1/4/004"
POLARIZATION = "https://www.quantumlab.nat.fau.de/english/basis/index.html"
KINEMATICS = "https://openstax.org/books/university-physics-volume-3/pages/6-3-the-compton-effect"


def mass_comparison():
    catalogue = json.loads((HERE.parents[2] / "scorer/catalogue/particles.json").read_text())
    report = json.loads((HERE / "checker_report/report.json").read_text())
    observation = next(x for x in catalogue["entries"] if x["id"] == "particle.photon.mass")
    row = next(x for x in report["theory"]["rows"] if x["id"] == observation["id"])
    prediction = row["prediction"]
    if observation["kind"] != "upper_limit" or observation["units"] != prediction["units"]:
        raise ValueError("Photon mass comparison requires an upper limit in the prediction's units")
    limit, mass = observation["value"], prediction["value"]
    outcome = "within" if 0 <= mass < limit else "outside"
    return ("Rest mass", f"Solar-wind bound on rest energy: less than {limit:g} eV.",
            f"Historical lock gives {mass:g} eV, {outcome} the bound. The bound is indirect.",
            observation["source"]["url"])


def cases():
    yield mass_comparison()
    yield ("Vacuum speed", "Arrival times from GRB 090510 constrain energy-dependent delays.",
           "The free lock sets the speed to c at every energy. Emission timing limits the comparison.",
           "https://doi.org/10.1038/nature08574")
    yield ("Spin and helicity", "Spin 1. Along momentum the two helicity outcomes are +1 and -1.",
           "The all-motion rule gives spin 1. Fixing the axis to the motion and allowing both senses gives the helicity labels.",
           PDG)
    yield ("Electric charge", "The reference value is 0 C. Experiments place upper bounds on its magnitude.",
           "STANDARD-MODEL.md lists zero. The photon entry supplies no calculation of charge.", PDG)
    yield ("Stability", "The reference listing classifies the photon as stable in vacuum.",
           "The free lock persists by construction. The particle suite supplies no decay calculation.",
           "https://pdg.lbl.gov/2025/download/db2024.pdf")
    yield ("Energy and momentum", "For frequency f, E = hf and momentum magnitude p = E/c.",
           "The loop calculation takes E = ħω as input and its all-motion limit gives pc = E. Identifying the particle's turn rate with the optical frequency is an assumption.",
           KINEMATICS)
    yield ("Linear polarization", "The transmitted fraction follows cos² of the angle to the transmission axis. Ideal fractions at 0°, 45°, 90° are 1, 1/2, 0.",
           "The two helicity labels alone supply no output probabilities for a rotated analyzer.",
           POLARIZATION)
    yield ("Detection at a beam splitter", "Normalized coincidence ratio 0.18 ± 0.06 in triggered trials. This ratio compares joint detections with independent detections.",
           "One indivisible signal is consistent with suppressed coincidences. A numerical count prediction requires a source and detector model.",
           GRANGIER)
    yield ("Two-path interference", "With the paths recombined, fringe visibility exceeded 98% as the path length difference changed.",
           "The isolated spin rule supplies no output count as a function of relative path phase.",
           GRANGIER)
    # One input photon, two lossless 50:50 splitters, indistinguishable paths.
    # Choose phase zero at the setting that sends every photon to output A.
    for degrees in (0, 90, 180):
        arm_phase = cmath.exp(1j * math.radians(degrees))
        amplitude_a = (1 + arm_phase) / 2
        amplitude_b = (1 - arm_phase) / 2
        yield (f"Self-interference at {degrees}° relative path phase",
               f"Ideal quantum prediction per input photon: A {abs(amplitude_a)**2:.0%}, B {abs(amplitude_b)**2:.0%}.",
               "Both paths are open. The spin rule has no independent recombination probability yet.",
               GRANGIER)


if __name__ == "__main__":
    for title, evidence, model, source in cases():
        print(f"{title}\n  {evidence}\n  {model}\n  {source}\n")
