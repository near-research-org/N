"""Compile the baseline and shortened FLT modules on the toolchain of the upstream checkout."""
import argparse
import os
import subprocess
import tempfile
from pathlib import Path

from compact import DIRECTORY, DONOR, MODULES, compact


def check(upstream, work):
    short = work / "shortened"
    compact(upstream, short)
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=upstream, text=True).strip()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=upstream, text=True).strip().split(os.pathsep)
    # Options from the pinned FLT lakefile. Use separate object directories
    # so an edited module can never import a baseline object of the same name.
    flags = ["-DautoImplicit=false", "-DmaxHeartbeats=4000000", "-DsynthInstance.maxHeartbeats=400000",
             "-Dbackward.isDefEq.respectTransparency.types=false"]
    for label, src in (("baseline", upstream), ("shortened", short)):
        objects = work / f"{label}-objects"
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(
            [str(objects), *(str((upstream / path).resolve()) for path in paths)]))
        modules = [(upstream, Path("Definitions/Def_FLTPrelim_FreyPackage.lean")),
                   (upstream, Path("P2M/Util.lean")), (upstream, DIRECTORY / f"{DONOR}.lean")]
        modules.extend((src, DIRECTORY / f"{name}.lean") for name in MODULES)
        for root, file in modules:
            obj = (objects / file).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([lean, *flags, "-R", root, "-o", obj, root / file],
                           cwd=upstream, env=env, check=True)
        audit = work / "Axioms.lean"
        names = (*MODULES, DONOR)
        audit.write_text("\n".join(f"import P2M.Sol.{name}" for name in names) + "\n"
                         + "\n".join(f"#print axioms P2MW.{name}.solution" for name in names) + "\n")
        checked = subprocess.check_output([lean, *flags, audit], cwd=upstream, env=env, text=True)
        if "sorryAx" in checked:
            raise ValueError("A solution depends on an admitted proof")
        print(label, checked, sep="\n", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="n-frey-check-") as directory:
        check(args.upstream.resolve(), Path(directory))
