"""Trajectory symbols for the N SDK. Run this file to export the library."""

import math
from pathlib import Path
from dataclasses import replace
from typing import Optional

from n import Hurwitz, Particle, symbol_library as library

add = library['+']


def γ(q: Hurwitz = library['γ'].q, r=(0, 0, 0), *, E=1) -> Particle:
    return replace(library['γ'], q=q, position=r, E=E)


def σ(q: Hurwitz = library['σ'].q, r=(0, 0, 0), *, E=1) -> Particle:
    return replace(library['σ'], q=q, position=r, E=E)


def ω(q: Hurwitz = library['ω'].q, r=(0, 0, 0), *, E=1) -> Particle:
    return replace(library['ω'], q=q, position=r, E=E)


def line(sample) -> Optional[float]:
    """Read the unit spin on the line. The opposite tip has no finite value.

    Inverse of the circle parametrization in TheoryOfN.lean, paramRead.
    The spin starts along +x and turns toward +z.
    """
    x, _, z = sample.frame[1:]
    if x < 0:
        # Near the excluded point, 1+x loses precision. Use x²+z² = 1.
        if abs(z) <= math.ulp(1.0):
            return None
        return (1 - x) / z
    return z / (1 + x)


if __name__ == "__main__":
    folder = Path(__file__).parent
    add.export(folder / "periodic.html")
    library["γ"].sample(html=folder / "photon.html")
    library["ω"].sample(html=folder / "omega.html")
    samples = library["σ"].sample(until=math.tau, every=math.tau / 8, html=folder / "sigma.html")
    for sample in samples:
        value = line(sample)
        print("σ", "—" if value is None else f"{value: .6g}")
