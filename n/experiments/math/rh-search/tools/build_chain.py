#!/usr/bin/env python3
"""Rebuild the repo's earlier Littlewood chain (iterations 041-048) into the search build.

These sources were verified on 2026-11-04 by
n/experiments/math/GRH/src/iterations/048-littlewood/build.sh in the old repository layout.  They are
compiled here unchanged, in the same order, with n/experiments/math/rh-search/tools/leancheck.py
(--keep), so search modules can import e.g. `Results` (namespace `LittlewoodResults`).
Stops at the first file that is not CLEAN.
"""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
IT = ROOT / "n/experiments/math/GRH/src/iterations"
SOURCES = [
    IT / "041-glyph-bridge/SquaresUnmatched.lean",
    IT / "046-the-half/Stacking.lean",
    IT / "045-rh-no-priors/NoPriors.lean",
    IT / "047-walk-to-rh/InverseStacking.lean",
    IT / "047-walk-to-rh/ClassBound.lean",
    IT / "047-walk-to-rh/Reflect.lean",
    IT / "047-walk-to-rh/NoZerosRight.lean",
    IT / "047-walk-to-rh/WalkToRH.lean",
    ROOT / "n/experiments/math/GRH/src/foundations/SmoothedIntegral.lean",
    IT / "048-littlewood/ThetaReciprocal.lean",
    IT / "048-littlewood/ThetaInverse.lean",
    IT / "048-littlewood/ThetaUnsmoothing.lean",
    IT / "048-littlewood/ThetaSmoothedPerron.lean",
    IT / "048-littlewood/ThetaContour.lean",
    IT / "048-littlewood/ThetaEnvelope.lean",
    IT / "048-littlewood/ThetaLittlewood.lean",
    IT / "048-littlewood/ThetaStacking.lean",
    IT / "048-littlewood/RationalGlyph.lean",
    IT / "048-littlewood/ClassRH.lean",
    IT / "048-littlewood/Results.lean",
]


def main():
    start = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    for index, source in enumerate(SOURCES):
        if index < start:
            continue
        if not source.is_file():
            print(f"[{index}] MISSING {source}")
            return 2
        print(f"[{index}] {source.relative_to(ROOT)}", flush=True)
        proc = subprocess.run([sys.executable, str(HERE / "leancheck.py"), str(source), "--keep"],
                              text=True, capture_output=True)
        print(proc.stdout[-6000:], flush=True)
        if proc.returncode != 0:
            print(proc.stderr[-2000:])
            print(f"STOPPED at index {index}: {source.name}")
            return 1
    print("CHAIN CLEAN")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
