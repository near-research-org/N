#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
slice="${N1_LEAN_SLICE:-$HOME/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice}"
lean="${N_LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean}"
test -x "$lean"
build="$PWD/.build"
mkdir -p "$build"
export LEAN_PATH="$build:$PWD/../052-one-sided/build:$PWD/../047-walk-to-rh/build:$slice/.lake/build/lib/lean"
for package in "$slice"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
done
shasum -a 256 PairFloor.lean OneSidedPair.lean build.sh > "$build/source.sha256"
{
  "$lean" --version
  "$lean" -j 1 -M 4096 --root=. -o "$build/PairFloor.olean" PairFloor.lean
  "$lean" -j 1 -M 4096 --root=. -o "$build/OneSidedPair.olean" OneSidedPair.lean
} 2>&1 | tee "$build/verification.log"
python3 - "$slice" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import re
import sys

here = Path.cwd()
iterations = here.parent
slice_root = Path(sys.argv[1]).resolve()
search = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(":")]
sources = {p.stem: p.resolve() for folder in (
    "041-glyph-bridge", "045-rh-no-priors", "046-the-half",
    "047-walk-to-rh", "052-one-sided", "079-pair-floor"
) for p in (iterations / folder).glob("*.lean")}
sources["Landau"] = iterations / "052-one-sided/codex-landau/Landau.lean"
library_sources = [slice_root] + sorted((slice_root / ".lake/packages").glob("*"))
records = []
seen = set()
pending = ["OneSidedPair"]

def hashed(path):
    return {"path": str(path.resolve()),
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}

while pending:
    module = pending.pop()
    if module in seen:
        continue
    seen.add(module)
    relative = Path(*module.split("."))
    artifact = next((p / relative.with_suffix(".olean") for p in search
                     if (p / relative.with_suffix(".olean")).is_file()), None)
    if artifact is None:
        raise RuntimeError(f"Missing imported artifact: {module}")
    source = sources.get(module)
    local = source is not None
    if source is None:
        source = next((p / relative.with_suffix(".lean") for p in library_sources
                       if (p / relative.with_suffix(".lean")).is_file()), None)
    if source is None:
        raise RuntimeError(f"Missing reference source: {module}")
    imports = re.findall(r"^import\s+(\S+)", source.read_text(), re.MULTILINE)
    records.append({"module": module, "source": hashed(source),
                    "artifact": hashed(artifact), "imports": imports,
                    "rebuilt_here": module in {"PairFloor", "OneSidedPair"}})
    if local:
        pending.extend(imports)

manifest = {
    "coverage": "Local source import closure and its direct library imports",
    "prebuilt_policy": "047, 052, and library artifacts are reused, not rebuilt. "
                       "Source hashes are reference records, not a claim that those "
                       "artifacts were compiled from current sources in this run.",
    "lean_path": [str(p) for p in search],
    "modules": sorted(records, key=lambda record: record["module"]),
}
(here / ".build/dependencies.json").write_text(json.dumps(manifest, indent=2) + "\n")
PY
