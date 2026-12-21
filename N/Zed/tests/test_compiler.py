"""Check the .olean boundary and execute the generated C with the host compiler."""

from pathlib import Path
import subprocess
import tempfile
import unittest


WORK = Path("/workspace/N/Flake/Lean")
LOCAL = Path(__file__).resolve().parents[3] == WORK.parents[1] and Path("/.dockerenv").exists()
PRIME = """Prime: π(↑ ↻) → (─ ↻) → (↓ ↻) → (─ ↻) → π(↑ ↻) → closed
Prime: π̄(↓ ↺) → (─ ↺) → (↑ ↺) → (─ ↺) → π̄(↓ ↺) → closed
"""
COMPOSITE = "ζ₂²: π(↑ ↻) + π̄(↓ ↺) → (─ ∅)\n"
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
LAGRANGIAN = """Path: p(↑ ↻) → (─ ↻) → (↓ ↻) → (─ ↻) → p(↑ ↻) → closed
Path: p̄(↓ ↺) → (─ ↺) → (↑ ↺) → (─ ↺) → p̄(↓ ↺) → closed
Variation: p(↑ ↻) + p̄(↓ ↺) → (─ ∅)
"""
TRIGONOMETRY = """Wave: cos(↑ ↻) → sin(─ ↻) → cos'(↓ ↻) → sin'(─ ↻) → cos(↑ ↻) → closed
Wave: cos̄(↓ ↺) → sin̄(─ ↺) → cos'̄(↑ ↺) → sin'̄(─ ↺) → cos̄(↓ ↺) → closed
Wave: 1(↑ ∅) → ∅
Circle: cos(↑ ↻) + sin(─ ↻) → sin(─ ↻) + cos'(↓ ↻) → cos'(↓ ↻) + sin'(─ ↻) → sin'(─ ↻) + cos(↑ ↻) → cos(↑ ↻) + sin(─ ↻) → closed
Circle: cos̄(↓ ↺) + sin̄(─ ↺) → sin̄(─ ↺) + cos'̄(↑ ↺) → cos'̄(↑ ↺) + sin'̄(─ ↺) → sin'̄(─ ↺) + cos̄(↓ ↺) → cos̄(↓ ↺) + sin̄(─ ↺) → closed
"""
UNSAT = """Choice: x(↑ ↻) → p(─ ↻) → z(↓ ↻) → w(─ ↻) → x(↑ ↻) → closed
Choice: x̄(↓ ↺) → p̄(─ ↺) → z̄(↑ ↺) → w̄(─ ↺) → x̄(↓ ↺) → closed
Formula: x(↑ ↻) + x̄(↓ ↺) → (─ ∅)
Formula: p(─ ↻) + p̄(─ ↺) → (─ ∅)
Formula: z(↓ ↻) + z̄(↑ ↺) → (─ ∅)
Formula: w(─ ↻) + w̄(─ ↺) → (─ ∅)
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
    def test_reverse_first_and_pinned_duals(self):
        family = """prelude
import N.Primes

structure Clock with Position as θ and Evolution as ↺
structure Dial with Polarity as ↓ and Rotation as ε
"""
        result = execute(compile_source("""prelude
import Family

dynamize Clock as tick
    loop ↓ and ↺
    then ─ and ↺
    then ↑ and ↺
    then ─ and ↺
    loop ↓ and ↺

dynamize Clock as tick̄
    loop ↑ and ↻
    then ─ and ↻
    then ↓ and ↻
    then ─ and ↻
    loop ↑ and ↻

dynamize Dial as idle
    loop ↓ and ∅
    then ↓ and ↺
    then ↓ and ∅
    then ↓ and ↻
    loop ↓ and ∅

dynamize Dial as idlē
    loop ↑ and ∅
    then ↑ and ↻
    then ↑ and ∅
    then ↑ and ↺
    loop ↑ and ∅
""", dependency=family))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, """Clock: tick(↓ ↺) → (─ ↺) → (↑ ↺) → (─ ↺) → tick(↓ ↺) → closed
Clock: tick̄(↑ ↻) → (─ ↻) → (↓ ↻) → (─ ↻) → tick̄(↑ ↻) → closed
Dial: idle(↓ ∅) → (↓ ↺) → (↓ ∅) → (↓ ↻) → idle(↓ ∅) → closed
Dial: idlē(↑ ∅) → (↑ ↻) → (↑ ∅) → (↑ ↺) → idlē(↑ ∅) → closed
""")

    def test_imported_counter_phases(self):
        family = """prelude
import N.Primes

structure Spin as σ with X as θ and Y as ε

dynamize Spin as σ
    loop ↑ and ↻ as r
    then ─ and ↻ as g
    then ↓ and ↻ as b
    then ─ and ↻ as w
    loop ↑ and ↻ as r

dynamize Spin as σ
    loop ↓ and ↺ as r̄
    then ─ and ↺ as ḡ
    then ↑ and ↺ as b̄
    then ─ and ↺ as w̄
    loop ↓ and ↺ as r̄
"""
        result = execute(compile_source("""prelude
import Family

structure Pair with A as σ and B as σ

dynamize Pair
    loop w and w̄
    then r and r̄
    then g and ḡ
    then b and b̄
    loop w and w̄

dynamize Pair
    loop w̄ and w
    then r̄ and r
    then ḡ and g
    then b̄ and b
    loop w̄ and w
""", dependency=family))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Pair: w(─ ↻) + w̄(─ ↺) → r(↑ ↻) + r̄(↓ ↺) → "
                         "g(─ ↻) + ḡ(─ ↺) → b(↓ ↻) + b̄(↑ ↺) → w(─ ↻) + w̄(─ ↺) → closed\n"
                         "Pair: w̄(─ ↺) + w(─ ↻) → r̄(↓ ↺) + r(↑ ↻) → "
                         "ḡ(─ ↺) + g(─ ↻) → b̄(↑ ↺) + b(↓ ↻) → w̄(─ ↺) + w(─ ↻) → closed\n")

    def test_imported_structure_overloads(self):
        family = """prelude
import N.Primes

structure Foo as ℤ
    with Axis as θ

structure Foo as ℤ₁¹
    with Phase as θ
     and Direction as ε

structure Foo as ℤ₂²
    with Left as ℤ₁¹
     and Right as ℤ₁¹

structure Foo as W₁¹
    with Inner as ℤ₁¹
"""
        code = compile_source("""prelude
import Family

dynamize Foo as ℤ₁¹
    with ↑ and ∅

dynamize Foo as ℤ₂²
    with ↑ and ∅, ↓ and ∅

dynamize Foo as W₁¹
    loop ↑ and ↻
    then ─ and ↻
    then ↓ and ↻
    then ─ and ↻
    loop ↑ and ↻

dynamize Foo as W₁¹
    loop ↓ and ↺
    then ─ and ↺
    then ↑ and ↺
    then ─ and ↺
    loop ↓ and ↺
""", dependency=family)
        self.assertIn("typedef struct {\n    N_Polarity f_Axis;\n} N_Foo;", code)
        result = execute(code)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "ℤ₁¹: (↑ ∅) → ∅\nℤ₂²: (↑ ∅) + (↓ ∅) → ∅\n"
                         "W₁¹: (↑ ↻) → (─ ↻) → (↓ ↻) → (─ ↻) → (↑ ↻) → closed\n"
                         "W₁¹: (↓ ↺) → (─ ↺) → (↑ ↺) → (─ ↺) → (↓ ↺) → closed\n")

    def test_native_traces(self):
        for module, stdout in (("N.Primes", PRIME), ("ComputerScience.IO", REGISTER),
                               ("StandardModel.Constants", CONSTANTS),
                               ("StandardModel.Higgs", HIGGS), ("StandardModel.Photon", PHOTON),
                               ("Langlands.Primes", COMPOSITE), ("Langlands.Lagrangian", LAGRANGIAN),
                               ("Langlands.Trigonometry", TRIGONOMETRY), ("Experimental.UNSAT", UNSAT)):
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
import ComputerScience.Process
import ComputerScience.String.ASCII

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
import ComputerScience.String.ASCII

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
import N.Primes

dynamize Buffer as β
    loop Full as ↑
    then Free as ─
    then Empty as ↓
    then Free as ─
    loop Full as ↑

dynamize Buffer as β̄
    loop Empty as ↓
    then Free as ─
    then Full as ↑
    then Free as ─
    loop Empty as ↓

dynamize Flow as ∇
    loop Send as ↻
    then Wait as ∅
    then Receive as ↺
    then Wait as ∅
    loop Send as ↻

dynamize Flow as ∇̄
    loop Receive as ↺
    then Wait as ∅
    then Send as ↻
    then Wait as ∅
    loop Receive as ↺

structure Channel as C with Slot as β
structure Channel as C₁¹ with Slot as β and Direction as ∇
"""
        code = compile_source("""prelude
import Family
import ComputerScience.String.ASCII

dynamize Channel as C₁¹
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
import StandardModel.Photon

dynamize Field as ℱ₂²
    with r and r̄
     and ─ and ∅
"""))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Field: r(↑ ↻) + r̄(↓ ↺) → (─ ∅)\n")

    def test_bytes(self):
        for module in ("ComputerScience.QByte", "ComputerScience.String.ASCII"):
            with self.subTest(module=module):
                code = emit(module)
                if module == "ComputerScience.String.ASCII":
                    values = code.split("N_ASCII[128] = {")[1].split("}")[0]
                    self.assertEqual([int(v) for v in values.replace(",", " ").split()], list(range(128)))
                    self.assertIn("N_Qubit_One = +1", code)
                    self.assertIn("N_Qubit_Zero = -1", code)
                result = execute(code)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")

    def test_verified_table_in_another_module(self):
        root = Path(__file__).resolve().parents[3]
        table = (root / "ComputerScience/String/ASCII.lean").read_text()
        hello = (root / "Experimental/Hello.lean").read_text()
        code = compile_source(hello.replace("ComputerScience.String.ASCII", "Family"), dependency=table)
        result = execute(code)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "Hello world")

    def test_runtime_guards(self):
        register = emit("ComputerScience.IO")
        photon = emit("StandardModel.Photon")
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
        source = "prelude\nimport N.Primes\nstructure Probe as P with X as θ and Y as ε\n"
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
