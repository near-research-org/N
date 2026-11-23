"""Write compact copies of five FLT solution modules to a separate directory."""
import argparse
import hashlib
import re
from pathlib import Path

REVISION = "6e837e75355538c7f80bab5b956861e86c4eacc2"
SHARED = "S_FreyPackage_freyCurveInt_discr_ne_zero"
MODULES = (
    SHARED,
    "S_FreyPackage_dvd_freyCurveInt_discr_iff",
    "S_FreyPackage_not_dvd_freyCurveInt_c4",
    "S_FreyPackage_padicValInt_freyCurveInt_discr",
    "S_FreyPackage_padicValInt_two_freyCurveInt_discr",
)
DONOR = "S_FreyPackage_freyCurve_discriminant"
DIRECTORY = Path("P2M/Sol")
OPEN = "\nnamespace FreyArith\n"
CLOSE = "\nend FreyArith\n"


def compact(upstream, output):
    sources = {name: (upstream / DIRECTORY / f"{name}.lean").read_text() for name in MODULES}
    donor_path = upstream / DIRECTORY / f"{DONOR}.lean"
    donor = donor_path.read_text()
    if "theorem solution (P : FreyPackage)" not in donor:
        raise ValueError(f"Missing independent discriminant theorem in {donor_path}")
    parts = {}
    for name, source in sources.items():
        before, rest = source.split(OPEN)
        body, after = rest.split(CLOSE)
        parts[name] = (before, body, after)
    shared_body = parts[SHARED][1]
    if any(body != shared_body for _, body, _ in parts.values()):
        raise ValueError(f"The helper blocks differ. The benchmark revision is {REVISION}.")
    names = re.findall(r"^(?:theorem|def) (\S+)", shared_body, re.MULTILINE)
    if len(names) != 11:
        raise ValueError("Unexpected helper declarations")
    aliases = "\n".join(f"alias {name} := _root_.P2MW.{SHARED}.FreyArith.{name}" for name in names)
    start, theorem = shared_body.split("\ntheorem freyCurve_Δ ", 1)
    theorem, tail = theorem.split("\n\ndef c₄Int", 1)
    statement, _ = theorem.split(" := by\n", 1)
    # The stock N typed search selected this independent upstream proof.
    new_body = (start + "\ntheorem freyCurve_Δ " + statement
                + f" := _root_.P2MW.{DONOR}.solution P\n\ndef c₄Int" + tail)
    out = output / DIRECTORY
    if any((out / f"{name}.lean").exists() for name in MODULES) or output.resolve() == upstream.resolve():
        raise ValueError("Choose a separate output directory with no existing solution files")
    out.mkdir(parents=True, exist_ok=True)
    before_count = after_count = len(donor.splitlines())
    for name, (before, _, after) in parts.items():
        dependency = DONOR if name == SHARED else SHARED
        replacement = new_body if name == SHARED else aliases
        source = f"import P2M.Sol.{dependency}\n" + before + OPEN + replacement + CLOSE + after
        (out / f"{name}.lean").write_text(source)
        before_count += len(sources[name].splitlines())
        after_count += len(source.splitlines())
    print(f"Helper block SHA-256: {hashlib.sha256(shared_body.encode()).hexdigest()}")
    print(f"Six solution files including the unchanged donor: {before_count} -> {after_count} lines")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    compact(args.upstream, args.output)
