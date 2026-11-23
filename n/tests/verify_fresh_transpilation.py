"""Verify byte-for-byte deterministic fresh transpilation across all 8 binary .n files in FTN."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

BEND = shutil.which("bend") or str(Path.home() / ".bend" / "bin" / "bend")
MAIN_BEND = "n/bend/main.bend"
ROOT = Path(__file__).resolve().parents[2]

TARGETS = [
    ("FTN.n", "FTN.lean"),
    ("n/benchmarks/math/GRH/GRH.n", "n/benchmarks/math/GRH/GRHTranspiled.lean"),
    ("n/benchmarks/math/Diagnostics/boundaries.n", "n/benchmarks/math/Diagnostics/BoundariesTranspiled.lean"),
    ("n/benchmarks/math/Millennium/millennium.n", "n/benchmarks/math/Millennium/MillenniumTranspiled.lean"),
    ("n/benchmarks/math/PvsNP/PvsNP.n", "n/benchmarks/math/PvsNP/PvsNPTranspiled.lean"),
    ("n/benchmarks/ai/learner.n", "n/benchmarks/ai/Learner.lean"),
    ("n/benchmarks/physics/relativity.n", "n/benchmarks/physics/Lean/RelativityTranspiled.lean"),
    ("n/benchmarks/physics/cl3_spin.n", "n/benchmarks/physics/Lean/Cl3SpinTranspiled.lean"),
]

def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()

def test_transpilation():
    print("=================================================================")
    print("VERIFYING DETERMINISTIC FRESH TRANSPILATION ACROSS ALL 8 TARGETS")
    print("=================================================================")
    all_ok = True

    for n_rel, lean_rel in TARGETS:
        n_path = ROOT / n_rel
        lean_path = ROOT / lean_rel
        assert n_path.exists(), f"Missing binary source: {n_path}"
        assert lean_path.exists(), f"Missing target lean: {lean_path}"

        expected_bytes = lean_path.read_bytes()
        expected_sha = sha256_bytes(expected_bytes)

        with tempfile.NamedTemporaryFile(suffix=".lean", delete=True) as tmp:
            cmd = [BEND, MAIN_BEND, "legacy-transpile", n_rel, tmp.name]
            res = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True)
            if res.returncode != 0:
                print(f"[FAIL] Transpilation failed for {n_rel} -> {lean_rel} with code {res.returncode}")
                print(res.stderr or res.stdout)
                all_ok = False
                continue

            fresh_bytes = Path(tmp.name).read_bytes()
            fresh_sha = sha256_bytes(fresh_bytes)

            if fresh_sha == expected_sha:
                print(f"[PASS] {n_rel} -> {lean_rel}")
                print(f"       Bytes: {len(fresh_bytes)}, SHA256: {fresh_sha}")
            else:
                print(f"[FAIL] Mismatch for {n_rel} -> {lean_rel}!")
                print(f"       Expected: {len(expected_bytes)} bytes, SHA256: {expected_sha}")
                print(f"       Fresh:    {len(fresh_bytes)} bytes, SHA256: {fresh_sha}")
                # Show diff snippet
                all_ok = False

    return all_ok

if __name__ == "__main__":
    ok = test_transpilation()
    sys.exit(0 if ok else 1)
