"""Check the .olean boundary and execute the generated C with the host compiler."""

from pathlib import Path
import subprocess
import tempfile
import unittest


WORK = Path("/workspace/N/Flake/Lean")
LOCAL = Path(__file__).resolve().parents[3] == WORK.parents[1] and Path("/.dockerenv").exists()
MODEL = """Spin: r(↑ ↻) → g(─ ↻) → b(↓ ↻) → w(─ ↻) → closed
Spin: H(─ ∅) → ∅
Spin: r̄(↓ ↺) → ḡ(─ ↺) → b̄(↑ ↺) → w̄(─ ↺) → closed
Photon: r(↑ ↻) + r(↑ ↻) → g(─ ↻) + g(─ ↻) → b(↓ ↻) + b(↓ ↻) → w(─ ↻) + w(─ ↻) → closed
Photon: r(↑ ↻) + r̄(↓ ↺) → (─ ∅)
"""
REGISTER = "Register: (↓ ↻) → (↓ ∅) → (↓ ↺) → (↓ ∅) → closed\n"


def in_lake(script, *args, source=""):
    prefix = [] if LOCAL else ["docker", "exec", "-i", "-w", str(WORK), "n-dev"]
    return subprocess.check_output(
        [*prefix, "env", "-u", "GIT_DIR", "-u", "GIT_WORK_TREE", "sh", "-ec",
         """work=$(mktemp -d)
         trap 'rm -rf "$work"' EXIT
         export LEAN_PATH="$work:${LEAN_PATH:-}"
         """ + script, "sh", *args],
        input=source, text=True, cwd=WORK if LOCAL else None,
    )


def emit(module):
    return in_lake('lake exe nCompile "$1" --out "$work/out.c"; cat "$work/out.c"', module)


def execute(code):
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "trace"
        subprocess.run(["clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                        "-x", "c", "-", "-o", exe], input=code, text=True, check=True)
        return subprocess.run([exe], text=True, capture_output=True)


class CompilerTest(unittest.TestCase):
    def test_native_traces(self):
        for module, stdout in (("N", ""), ("Standard.IO", REGISTER), ("Standard.Model", MODEL)):
            with self.subTest(module=module):
                result = execute(emit(module))
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, stdout)

    def test_bytes(self):
        for module in ("Standard.Byte", "Standard.QByte", "Standard.ASCII"):
            with self.subTest(module=module):
                code = emit(module)
                if module == "Standard.ASCII":
                    values = code.split("N_ASCII[128] = {")[1].split("}")[0]
                    self.assertEqual([int(v) for v in values.replace(",", " ").split()], list(range(128)))
                    self.assertIn("N_Bit_One = 1", code)
                    self.assertIn("N_Bit_Zero = 0", code)
                result = execute(code)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")

    def test_runtime_guards(self):
        register = emit("Standard.IO")
        model = emit("Standard.Model")
        for code, before, after in (
            (register, "s.phase + 4 + 1", "s.phase + 4 + 2"),
            (register, "{ N_Memory_Ephemeral,", "{ N_Memory_Durable,"),
            (model, "int sum = x + y;", "int sum = x - y;"),
        ):
            with self.subTest(fault=after):
                self.assertIn(before, code)
                self.assertEqual(execute(code.replace(before, after)).returncode, 1)

    def test_only_verified_modules(self):
        source = "prelude\nimport N\nstructure Probe as P with X as θ and Y as ε\n"
        for extra in ("", "axiom bad : Sort 0", "def bad : Sort 0 := sorry"):
            with self.subTest(extra=extra):
                # For the first case only source exists. The other two have a real .olean.
                in_lake("""
                    cat > "$work/UnsafeRiver.lean"
                    if [ -n "$1" ]; then
                        lake env lean --trust=0 -R "$work" -o "$work/UnsafeRiver.olean" "$work/UnsafeRiver.lean"
                    fi
                    if lake exe nCompile UnsafeRiver --out "$work/bad.c" >"$work/log" 2>&1; then
                        exit 1
                    fi
                    test ! -e "$work/bad.c"
                """, extra, source=source + extra + "\n")
