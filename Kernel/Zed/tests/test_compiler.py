"""Check the .olean boundary and execute the generated C with the host compiler."""

from pathlib import Path
import subprocess
import tempfile
import unittest


WORK = Path("/workspace/N/Flake/Lean")
LOCAL = Path(__file__).resolve().parents[3] == WORK.parents[1] and Path("/.dockerenv").exists()
CONSTANTS = """Spin: r(↑ ↻) → g(─ ↻) → b(↓ ↻) → w(─ ↻) → r(↑ ↻) → closed
Spin: r̄(↓ ↺) → ḡ(─ ↺) → b̄(↑ ↺) → w̄(─ ↺) → r̄(↓ ↺) → closed
Action: h(↑ ↻) → (─ ↻) → (↓ ↻) → (─ ↻) → h(↑ ↻) → closed
Action: h̄(↓ ↺) → (─ ↺) → (↑ ↺) → (─ ↺) → h̄(↓ ↺) → closed
"""
HIGGS = """Higgs: H(─ ∅) → ∅
"""
PHOTON = """Photon: r(↑ ↻) + r(↑ ↻) → g(─ ↻) + g(─ ↻) → b(↓ ↻) + b(↓ ↻) → w(─ ↻) + w(─ ↻) → r(↑ ↻) + r(↑ ↻) → closed
Photon: r̄(↓ ↺) + r̄(↓ ↺) → ḡ(─ ↺) + ḡ(─ ↺) → b̄(↑ ↺) + b̄(↑ ↺) → w̄(─ ↺) + w̄(─ ↺) → r̄(↓ ↺) + r̄(↓ ↺) → closed
Photon: r(↑ ↻) + r̄(↓ ↺) → (─ ∅)
"""
REGISTER = """Register: (↓ ↻) → (↓ ∅) → (↓ ↺) → (↓ ∅) → (↓ ↻) → closed
Register: (↑ ↺) → (↑ ∅) → (↑ ↻) → (↑ ∅) → (↑ ↺) → closed
"""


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


def compile_source(source, dependency=""):
    return in_lake("""
        if [ -n "$1" ]; then
            printf '%s' "$1" > "$work/Family.lean"
            lake env lean --trust=0 -R "$work" -o "$work/Family.olean" "$work/Family.lean"
        fi
        cat > "$work/More.lean"
        lake env lean --trust=0 -R "$work" -o "$work/More.olean" "$work/More.lean"
        lake exe nCompile More --out "$work/more.c"
        cat "$work/more.c"
    """, dependency, source=source)


def execute(code):
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "trace"
        subprocess.run(["clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                        "-x", "c", "-", "-o", exe], input=code, text=True, check=True)
        return subprocess.run([exe], text=True, capture_output=True)


class CompilerTest(unittest.TestCase):
    def test_prime_orbit_counter(self):
        result = execute(emit("Langlands.Primes"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, """Prime: ℙ(↑ ↻) → (─ ↻) → (↓ ↻) → (─ ↻) → ℙ(↑ ↻) → closed
Prime: ℙ̄(↓ ↺) → (─ ↺) → (↑ ↺) → (─ ↺) → ℙ̄(↓ ↺) → closed
Prime: (─ ∅) → ∅
ζ²₂: ℙ(↑ ↻) + ℙ̄(↓ ↺) → (─ ∅)
""")

    def test_reverse_first_and_pinned_duals(self):
        result = execute(compile_source("""prelude
import N

structure Clock with Position as θ and Evolution as ↺

dynamize Clock as tick
    with ↓ and ↺
    then ─ and ↺
    then ↑ and ↺
     and ─ and ↺

structure Dial with Polarity as ↓ and Rotation as ε

dynamize Dial
    with ↓ and ∅
    then ↓ and ↺
    then ↓ and ∅
     and ↓ and ↻
"""))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, """Clock: tick(↓ ↺) → (─ ↺) → (↑ ↺) → (─ ↺) → tick(↓ ↺) → closed
Clock: tick̄(↑ ↻) → (─ ↻) → (↓ ↻) → (─ ↻) → tick̄(↑ ↻) → closed
Dial: (↓ ∅) → (↓ ↺) → (↓ ∅) → (↓ ↻) → (↓ ∅) → closed
Dial: (↑ ∅) → (↑ ↻) → (↑ ∅) → (↑ ↺) → (↑ ∅) → closed
""")

    def test_imported_counter_phases(self):
        family = """prelude
import N

structure Spin as σ with X as θ and Y as ε

dynamize Spin as σ
    with ↑ and ↻ as r
    then ─ and ↻ as g
    then ↓ and ↻ as b
     and ─ and ↻ as w
"""
        result = execute(compile_source("""prelude
import Family

structure Pair with A as σ and B as σ

dynamize Pair
    with w and w̄
    then r and r̄
    then g and ḡ
     and b and b̄
""", dependency=family))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Pair: w(─ ↻) + w̄(─ ↺) → r(↑ ↻) + r̄(↓ ↺) → "
                         "g(─ ↻) + ḡ(─ ↺) → b(↓ ↻) + b̄(↑ ↺) → w(─ ↻) + w̄(─ ↺) → closed\n"
                         "Pair: w̄(─ ↺) + w(─ ↻) → r̄(↓ ↺) + r(↑ ↻) → "
                         "ḡ(─ ↺) + g(─ ↻) → b̄(↑ ↺) + b(↓ ↻) → w̄(─ ↺) + w(─ ↻) → closed\n")

    def test_imported_structure_overloads(self):
        family = """prelude
import N

structure Foo as ℤ
    with Axis as θ

structure Foo as ℤ¹₁
    with Phase as θ
     and Direction as ε

structure Foo as ℤ²₂
    with Left as ℤ¹₁
     and Right as ℤ¹₁

structure Foo as W¹₁
    with Inner as ℤ¹₁
"""
        code = compile_source("""prelude
import Family

dynamize Foo as ℤ¹₁
    with ↑ and ∅

dynamize Foo as ℤ²₂
    with ↑ and ∅, ↓ and ∅

dynamize Foo as W¹₁
    with ↑ and ↻
    then ─ and ↻
    then ↓ and ↻
     and ─ and ↻
""", dependency=family)
        self.assertIn("typedef struct {\n    N_Polarity f_Axis;\n} N_Foo;", code)
        result = execute(code)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "ℤ¹₁: (↑ ∅) → ∅\nℤ²₂: (↑ ∅) + (↓ ∅) → ∅\n"
                         "W¹₁: (↑ ↻) → (─ ↻) → (↓ ↻) → (─ ↻) → (↑ ↻) → closed\n"
                         "W¹₁: (↓ ↺) → (─ ↺) → (↑ ↺) → (─ ↺) → (↓ ↺) → closed\n")

    def test_native_traces(self):
        for module, stdout in (("N", ""), ("Standard.IO", REGISTER),
                               ("Standard.Model.Constants", CONSTANTS),
                               ("Standard.Model.Higgs", HIGGS), ("Standard.Model.Photon", PHOTON)):
            with self.subTest(module=module):
                result = execute(emit(module))
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, stdout)

    def test_reversible_process(self):
        code = emit("Experimental.Hello")
        self.assertNotIn("Hello world", code)
        self.assertNotIn("Register:", code)
        for corrupted in (code.replace("q -= input;", "q += input;", 1),
                          code.replace("q -= input;", "q = 0;"),
                          code.replace("volatile int q = input;", "volatile int q = -input;")):
            self.assertNotEqual(corrupted, code)
            result = execute(corrupted)
            self.assertEqual((result.returncode, result.stdout), (1, ""))
        result = execute(code)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Hello world")

        source = """prelude
import Standard.Process
import Standard.String.ASCII

dynamize Process as out
    with ↑Two ␣ plus ␣ two and ↻
    then ──── ─ ──── ─ ─── and ∅
     and ↓Two ␣ plus ␣ two and ↺
"""
        code = compile_source(source)
        result = execute(code)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Two plus two")

    def test_reversible_product(self):
        source = """prelude
import Standard.String.ASCII

structure Tape
    with Cell as ─
     and Drive as ε

dynamize Tape
    with ↑Tape ␣ data and ↻
    then ───── ─ ──── and ∅
     and ↓Tape ␣ data and ↺
"""
        for visibility in ("", "private "):
            with self.subTest(visibility=visibility):
                code = compile_source(source.replace("structure Tape", visibility + "structure Tape"))
                result = execute(code)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "Tape data")

    def test_reversible_overload_with_custom_axes(self):
        family = """prelude
import N

enumerate Buffer as β
    with Full as ↑
      or Free as ─
     and Empty as ↓

enumerate Flow as ∇
    with Send as ↻
      or Wait as ∅
     and Receive as ↺

structure Channel as C with Slot as β
structure Channel as C¹₁ with Slot as β and Direction as ∇
"""
        code = compile_source("""prelude
import Family
import Standard.String.ASCII

dynamize Channel as C¹₁
    with ↑Cross ␣ over and ↻
    then ────── ─ ──── and ∅
     and ↓Cross ␣ over and ↺
""", dependency=family)
        self.assertIn("const int axis[] = { N_Flow_Send, N_Flow_Wait, N_Flow_Receive };", code)
        result = execute(code)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Cross over")

    def test_local_trace_with_imported_names(self):
        result = execute(compile_source("""prelude
import Standard.Model.Photon

dynamize Field as ℱ
    with r and r̄
     and ─ and ∅
"""))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Field: r(↑ ↻) + r̄(↓ ↺) → (─ ∅)\n")

    def test_bytes(self):
        for module in ("Standard.QByte", "Standard.String.ASCII"):
            with self.subTest(module=module):
                code = emit(module)
                if module == "Standard.String.ASCII":
                    values = code.split("N_ASCII[128] = {")[1].split("}")[0]
                    self.assertEqual([int(v) for v in values.replace(",", " ").split()], list(range(128)))
                    self.assertIn("N_Qubit_One = +1", code)
                    self.assertIn("N_Qubit_Zero = -1", code)
                result = execute(code)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")

    def test_runtime_guards(self):
        register = emit("Standard.IO")
        photon = emit("Standard.Model.Photon")
        for code, before, after in (
            (register, "s.phase + 4 + 1", "s.phase + 4 + 2"),
            # Leave the first three ticks intact and break only the return.
            (register, "s.phase + 4 + 1", "s.phase + 4 + (s.phase == 3 ? 0 : 1)"),
            (register, "{ N_Memory_Ephemeral,", "{ N_Memory_Durable,"),
            (photon, "int sum = x + y;", "int sum = x - y;"),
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
