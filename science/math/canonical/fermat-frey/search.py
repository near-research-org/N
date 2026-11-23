"""Replay the N search on an FLT checkout without loading the target proof at verification."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from compact import DONOR

REPO = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(REPO))
from inventions.n.canonical.compiler import find_bend
from inventions.n.canonical.lean import emit_source, lean_environment

CONSUMER = "S_FreyPackage_padicValInt_two_freyCurveInt_discr"
GOAL = f"P2MW.{CONSUMER}.FreyArith.freyCurve_Δ"
SEED = f"P2MW.{DONOR}.solution"


def replay(upstream, output):
    lean, paths = lean_environment(REPO)
    objects = output / "objects"
    scopes = output / "scopes"
    scopes.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [objects, *paths])))

    def run(args, check=True):
        proc = subprocess.run(args, cwd=REPO, env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        if check and proc.returncode:
            raise RuntimeError(proc.stdout)
        return proc

    for module in ("Definitions.Def_FLTPrelim_FreyPackage", "P2M.Util",
                   f"P2M.Sol.{DONOR}", f"P2M.Sol.{CONSUMER}"):
        name = Path(*module.split("."))
        obj = (objects / name).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run([lean, "-R", upstream, "-o", obj, (upstream / name).with_suffix(".lean")])

    runtime = "\n".join((REPO / "inventions/n/lean" / f).read_text()
                        for f in ("TypedExtract.lean", "NativeExtract.lean", "Extract.lean"))
    names = {"Goal.conjecture": GOAL, "Map": "WeierstrassCurve.map_Δ",
             "Abs": "Int.natAbs_mul", "Seed": SEED}
    inspector = output / "Extract.lean"
    inspector.write_text(f"import Mathlib\nimport P2M.Sol.{DONOR}\nimport P2M.Sol.{CONSUMER}\n"
                         + runtime + "\n" + "\n".join("#n_extract " + json.dumps(n, ensure_ascii=False)
                                                       for n in names.values()) + "\n")
    records = {}
    for line in run([lean, inspector]).stdout.splitlines():
        if line.startswith("NEXTRACT\t"):
            _, name, record = line.split("\t", 2)
            records[name] = name + "\t" + record

    def import_scope(label):
        record = output / "record.tsv"
        record.write_text(records[names[label]] + "\n")
        run([find_bend(), REPO / "inventions/n/bend/TypedMain.bend", "--", "from-lean",
             record, scopes / (label + ".n")])

    def check_goal(module):
        goal = scopes / "Goal.conjecture.n"
        generated = emit_source(goal, root=REPO, namespace="FreyTrial")
        cert = output / "Certificate.lean"
        cert.write_text(f"import {module}\n" + generated)
        return run([lean, cert], check=False)

    for label in ("Goal.conjecture", "Map", "Abs"):
        import_scope(label)
    negative = check_goal("Definitions.Def_FLTPrelim_FreyPackage")
    if negative.returncode == 0 or "no checked application" not in negative.stdout:
        raise RuntimeError("Unexpected control result\n" + negative.stdout)
    import_scope("Seed")
    positive = check_goal(f"P2M.Sol.{DONOR}")
    if positive.returncode or f"N applied {SEED}" not in positive.stdout:
        raise RuntimeError("N did not certify the independent proof\n" + positive.stdout)
    print("Withholding the donor left the goal open.")
    print(positive.stdout.strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="n-frey-replay-") as work:
        replay(args.upstream.resolve(), Path(work))
