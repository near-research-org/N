"""Check formatted river programs against the built Lean modules in n-dev."""

import pathlib
import subprocess
import sys
import unittest


FORMATTER = pathlib.Path(__file__).resolve().parents[1] / "bin/n-fmt.py"
STANDARD_IO = FORMATTER.parents[3] / "Standard/IO.lean"
PRIMES = FORMATTER.parents[3] / "Langlands/Primes.lean"
AXES = """prelude
import N
"""
PRIMITIVE = AXES + """
structure Primitive as ℙ
    with Phase as θ
    and Chirality as ε

dynamize Primitive as ℙ:
    with ↑ and ↻
    then ─ and ↻
    then ↓ and ↻
     and ─ and ↻
"""


SPINS = AXES + """
structure Spin as σ
    with Polarization as θ
    and Helicity as ε

dynamize Spin as σ
    with ↑ and ↻ as r
    then ─ and ↻ as g
    then ↓ and ↻ as b
     and ─ and ↻ as w

dynamize Spin as σ
    with ─ and ∅ as H

structure Field as ℱ
    with Electric as σ
    and Magnetic as σ

"""
HALT = """dynamize Field as ℱ
    with r and r̄
     and ─ and ∅
"""


def compile_source(source, *, audit=False):
    formatted = subprocess.check_output([sys.executable, "-B", str(FORMATTER)],
                                        input=source.encode())
    workdir = "/workspace/N/Flake/Lean"
    local = FORMATTER.parents[3] == pathlib.Path("/workspace/N") and pathlib.Path("/.dockerenv").exists()
    prefix = [] if local else ["docker", "exec", "-i", "-w", workdir, "n-dev"]
    return subprocess.run(
        [*prefix, "env", "-u", "GIT_DIR", "-u", "GIT_WORK_TREE", "sh", "-ec",
         """work=$(mktemp -d)
         trap 'rm -rf "$work"' EXIT
         file="$work/River.lean"
         cat > "$file"
         lake env lean --trust=0 -DwarningAsError=true -DautoImplicit=false \
             -R "$work" -o "$work/River.olean" "$file"
         lake lint -- "$file"
         if [ "$1" = audit ]; then
             LEAN_PATH="$work:${LEAN_PATH:-}" lake env axiom-audit --root River --modules River --allow=
         fi
         """, "sh", "audit" if audit else ""],
        cwd=workdir if local else None, input=formatted, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


class RiverTest(unittest.TestCase):
    def test_orbit_counter(self):
        source = PRIMES.read_text()
        self.assertEqual(source.count("ℙ̄"), 1)
        result = compile_source(source + """
private function opening : Prime :=
    (fun (_ : N.Equal Prime ℙ (Prime.mk (↑) (↻))) => ℙ) (N.refl Prime ℙ)
private function opposite : Prime :=
    (fun (_ : N.Equal Prime ℙ̄ (Prime.mk (↓) (↺))) => ℙ̄) (N.refl Prime ℙ̄)
""", audit=True)
        self.assertEqual(result.returncode, 0, result.stdout.decode())
        self.assertIn("all within the allowlist []", result.stdout.decode())

    def test_unknown_counter(self):
        result = compile_source(PRIMES.read_text().replace("ℙ̄", "unknown̄"))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unknown identifier", result.stdout.decode().lower())
        self.assertIn("unknown̄", result.stdout.decode())

    def test_orbit_can_shadow_an_outer_state(self):
        result = compile_source(SPINS + """
namespace Inner

dynamize Spin as H
    with ↓ and ∅

private function localState : σ :=
    (fun (_ : N.Equal σ H̄ (Spin.mk (↑) (∅))) => H̄) (N.refl σ H̄)

end Inner
""")
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_redundant_dual_orbit(self):
        forward = PRIMITIVE[PRIMITIVE.index("dynamize"):]
        reverse = """dynamize Primitive
    with ↓ and ↺
    then ─ and ↺
    then ↑ and ↺
     and ─ and ↺
"""
        prefix = PRIMITIVE.split("dynamize")[0]
        for first, second in [(forward, reverse), (reverse, forward)]:
            with self.subTest(first=first):
                result = compile_source(prefix + first + "\n" + second)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("redundant dual orbit: already deduced automatically", result.stdout.decode())
                self.assertIn("N.Counter", result.stdout.decode())

    def test_imported_rotated_dual(self):
        result = compile_source("""prelude
import Standard.Model

dynamize Spin
    with ─ and ↺
    then ↑ and ↺
    then ─ and ↺
     and ↓ and ↺
""")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("redundant dual orbit", result.stdout.decode())

    def test_literal_bar_cannot_override_counter(self):
        result = compile_source(SPINS + """
namespace Inner

private function «r̄» : σ := b

private function verify : σ :=
    (fun (_ : N.Equal σ r̄ (Spin.mk (↓) (↺))) => r̄) (N.refl σ r̄)

end Inner
""", audit=True)
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_explicit_barred_alias(self):
        for source in (
            SPINS.replace("as r\n", "as r̄\n"),
            SPINS.replace("as b\n", "as cos̄\n"),
            SPINS.replace("as w\n", "as w̄\n"),
            SPINS.replace("as H\n", "as 1̄\n"),
            PRIMES.read_text().split("structure Composite")[0].replace("as  ℙ", "as  ℙ̄"),
            PRIMITIVE.split("dynamize")[0] + "dynamize Primitive with ↑ and ∅ as x̄:\n",
        ):
            with self.subTest(source=source):
                result = compile_source(source)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("barred alias is deduced automatically from its base name via N.Counter",
                              result.stdout.decode())

    def test_structure_overloads(self):
        source = AXES + """
structure Foo as ℤ
    with Axis as θ

structure Foo as ℤ²
    with Base as ℤ
     and Axis as ℤ

private function origin : Foo := ℤ.mk Polarity.Neutrality
private function pair : ℤ² := ℤ².mk (ℤ².__c0 Polarity.Positivity) (ℤ².__c1 Polarity.Negativity)
private function base : N.Product (N.Product ℤ) := ℤ².Base pair
"""
        result = compile_source(source)
        self.assertEqual(result.returncode, 0, result.stdout.decode())
        for header in ("Foo", "Foo as ℤ", "Foo as ℤ²", "Other as ℤ²"):
            with self.subTest(header=header):
                result = compile_source(source + f"\nstructure {header}\n    with X as θ\n")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("already been declared", result.stdout.decode())

    def test_unrelated_overload(self):
        source = SPINS + """
structure Field as ℱ²
    with Phase as θ
     and Direction as ε
"""
        for alias in ("ℱ", "ℱ²"):
            with self.subTest(alias=alias):
                result = compile_source(source + f"\ndynamize Spin as {alias}\n    with ↑ and ∅\n")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("does not refer to", result.stdout.decode())

    def test_binary_axis(self):
        result = compile_source(AXES + """
enumerate Switch
    with On as ↑
     and Off as ↓

private function checkOff : Switch :=
    (fun (_ : N.Equal Switch Switch.Off (N.flip Switch.On)) => Switch.Off) (N.refl Switch Switch.Off)
""")
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_reversible_product(self):
        source = """prelude
import Standard.String.ASCII

structure Tape as T
    with Cell as ─
     and Drive as ε

dynamize Tape as T
    with ↑Tape ␣ data and ↻
    then ───── ─ ──── and ∅
     and ↓Tape ␣ data and ↺
"""
        for axis in ("─", "θ"):
            with self.subTest(axis=axis):
                result = compile_source(source.replace("Cell as ─", f"Cell as {axis}"), audit=True)
                self.assertEqual(result.returncode, 0, result.stdout.decode())
                self.assertIn("all within the allowlist []", result.stdout.decode())

        unrelated = source.replace("dynamize Tape as T", """structure Other as O with Cell as ─ and Drive as ε

dynamize Tape as O""")
        result = compile_source(unrelated)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("does not refer to Tape", result.stdout.decode())

    def test_reversible_layout_errors(self):
        for fields, error in (
            ("Cell as θ", "exactly two fields"),
            ("Cell as ε and Drive as ε", "polarity axis"),
            ("Cell as ↑ and Drive as ε", "pinned to neutral"),
            ("Cell as θ and Drive as θ", "evolution axis"),
            ("Cell as θ and Drive as ∅", "evolution field must be unpinned"),
        ):
            with self.subTest(fields=fields):
                result = compile_source(f"""prelude
import Standard.String.ASCII

structure Tape with {fields}

dynamize Tape
    with ↑A and ↻
    then ── and ∅
     and ↓A and ↺
""")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stdout.decode())

    def test_process_requires_verified_ascii(self):
        source = """prelude
import Standard.Process
import Standard.QByte

private function ASCII.A : QByte := QByte.idle

dynamize Process
    with ↑A and ↻
    then ── and ∅
     and ↓A and ↺
"""
        result = compile_source(source)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("verified Standard.String.ASCII", result.stdout.decode())

    def test_process_conservation(self):
        source = (FORMATTER.parents[3] / "Experimental/Hello.lean").read_text()
        for before, after, message in (
            ("↓Hello", "↓World", "match the input"),
            ("↓Hello ␣ world", "↓Hello", "match the input"),
            ("↓Hello", "↓Hello ␣ more", "match the input"),
            ("──────", "─────", "neutral width"),
            ("─ ─ ─────", "─ ── ─────", "neutral width"),
            (" ─ ─────", " ─ ────", "neutral width"),
            (" ─ ─────", "", "neutral segments"),
            (" ↺", " ↻", "error"),
            (" ↻", " ↺", "error"),
            (" ∅", " ↻", "error"),
            ("↑Hello", "↑ Hello", "error"),
        ):
            with self.subTest(change=after):
                invalid = source.replace(before, after)
                self.assertNotEqual(invalid, source)
                result = compile_source(invalid)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stdout.decode())

    def test_process_rejects_non_ascii(self):
        source = (FORMATTER.parents[3] / "Experimental/Hello.lean").read_text()
        result = compile_source(source.replace("world", "κόσμος"))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("expected a printable ASCII word", result.stdout.decode())

    def test_ascii_errors(self):
        source = (STANDARD_IO.parent / "String/ASCII.lean").read_text()
        for invalid, error in (
            (source.replace("↓", "↑", 1), "incorrect bit"),
            (source.replace("NUL", "US", 1), "expected NUL"),
            (source.replace("↓", "─", 1), "unexpected token"),
            (source.replace(source.splitlines(True)[5], ""), "exactly 128"),
        ):
            with self.subTest(error=error):
                result = compile_source(invalid)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stdout.decode())

    def test_register(self):
        result = compile_source(STANDARD_IO.read_text() + """
private function mk : ∀ (_ : Memory), ∀ (_ : Compute), ℛ := Register.mk
private function mem : μ := Memory.Ephemeral
private function input : Compute := Compute.Input
""")
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_pinned_second_field(self):
        source = AXES + """
structure Turn as T
    with Polarization as θ
     and Evolution as ↻

dynamize Turn as T
    with ↑ and ↻
    then ─ and ↻
    then ↓ and ↻
     and ─ and ↻
"""
        result = compile_source(source)
        self.assertEqual(result.returncode, 0, result.stdout.decode())
        result = compile_source(source.replace("and ↻", "and ↺"))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("pinned field", result.stdout.decode())

    def test_imported_pin(self):
        source = """prelude
import Standard.IO

dynamize Register as Fresh
    with ↓ and ↺
    then ↓ and ∅
    then ↓ and ↻
     and ↓ and ∅
"""
        result = compile_source(source)
        self.assertEqual(result.returncode, 0, result.stdout.decode())
        result = compile_source(source.replace("↓", "↑"))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("pinned field", result.stdout.decode())

    def test_invalid_register(self):
        head = STANDARD_IO.read_text().rsplit("    with ", 1)[0]
        rows = ["with ↓ and ↻", "then ↓ and ∅", "then ↓ and ↺", "and ↓ and ∅"]
        cases = [
            (["with ↑ and ↻", *rows[1:]], "pinned field"),
            ([rows[0], "then ↑ and ∅", *rows[2:]], "pinned field"),
            ([*rows[:3], "and ─ and ∅"], "pinned field"),
            ([rows[0], "then ↓ and ↺", *rows[2:]], "expected one tick"),
            ([rows[0], "then ↓ and ∅", "and ↓ and ↺"], "cycle is not closed"),
            ([*rows[:3], "then ↓ and ∅", "and ↓ and ↻"], "after cycle closure"),
            (["with ↓ and ∅"], "complete turnaround cycle"),
            (["with ↓ and ↻", "and ↓ and ∅"], "cycle is not closed"),
        ]
        for lines, diagnostic in cases:
            with self.subTest(rows=lines):
                result = compile_source(head + "".join("    " + row + "\n" for row in lines))
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(diagnostic, result.stdout.decode())

    def test_imported_axes_as_terms(self):
        result = compile_source(AXES + """
private function positive : θ := ↑
private function neutral : Polarity := ─
private function negative : θ :=
    (fun (_ : N.Equal θ (N.Counter (↑)) (↓)) => ↓) Polarity.Positivity.counter
private function clockwise : ε := ↻
private function stationary : Evolution :=
    (fun (_ : N.Equal ε (N.Counter (∅)) (∅)) => ∅) Evolution.Staticwise.counter
private function reverse : ε := ↺
""")
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_module_client(self):
        result = compile_source("module\n" + SPINS + HALT)
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_imported_state_metadata(self):
        # w and g both display ─. Only w advances to r.
        result = compile_source("""prelude
import Standard.Model

dynamize Field as ℱ
    with w and H
    then r and H
    then g and H
     and b and H
""")
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_named_cycle_and_halt(self):
        result = compile_source(SPINS + """dynamize Field as γ
    with r and r
    then g and g
    then b and b
     and w and w

""" + HALT + """
private function verify : σ :=
    (fun (_ : N.Equal σ r̄ (Spin.mk (↓) (↺))) => r̄) (N.refl σ r̄)
""", audit=True)
        self.assertEqual(result.returncode, 0, result.stdout.decode())
        self.assertIn("all within the allowlist []", result.stdout.decode())

    def test_invalid_states(self):
        for source, diagnostic in [
            (SPINS.replace("    then ↓ and ↻ as b\n     and ─ and ↻ as w",
                           "     and ↓ and ↻ as b"), "cycle is not closed"),
            (SPINS.replace("     and ─ and ↻ as w",
                           "    then ─ and ↻ as w\n     and ↑ and ↻ as r"), "after cycle closure"),
            (SPINS.replace("and ─ and ↻ as w", "and ↓ and ↻ as w"), "expected one tick"),
            (SPINS.replace("as H", "as H\n     and ─ and ∅ as H"), "static fixed point"),
            (SPINS.replace("then ─ and ↻ as g", "then ↓ and ↻ as g"), "expected one tick"),
            (SPINS.replace("then ─ and ↻ as g", "then ─ and ↺ as g"), "expected one tick"),
            (SPINS.replace("with ─ and ∅ as H", "with ─ and ↻ as H"), "requires static"),
            (SPINS + "dynamize Field as ℱ\n    with r and r\n     and w and w", "expected one tick"),
            (SPINS + "dynamize Field as ℱ\n    with r and r\n     and g and g", "cycle is not closed"),
            # After two ticks w and g look alike, but their phases differ.
            (SPINS + "dynamize Field as ℱ\n    with w and H\n     and r and H", "cycle is not closed"),
            (SPINS + HALT.replace("r and r̄", "r and r"), "do not cancel"),
            (SPINS + HALT.replace("r and r̄", "r and b̄"), "do not cancel"),
            (SPINS + HALT.replace("r and r̄", "r and b"), "do not cancel"),
            (SPINS + HALT.replace("r and r̄", "r and r̄\n    then r and r"), "expected one tick"),
            (SPINS + HALT.replace("─ and ∅", "g and g as ─ and ∅"), "expected one tick"),
            (SPINS + HALT.replace("─ and ∅", "g and ḡ as ↑ and ∅"), "do not cancel"),
            (SPINS + HALT.replace("r and r̄", "r and ↑"), "type mismatch"),
            (SPINS + HALT.replace("─ and ∅", "g and g"), "expected one tick"),
            (SPINS + HALT.replace("and ─ and ∅", "then g and g"), "error"),
        ]:
            with self.subTest(trace=source[-100:]):
                result = compile_source(source)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(diagnostic, result.stdout.decode())

    def test_dynamize_aliases(self):
        result = compile_source(PRIMITIVE + """
structure Field as ℱ
    with Electric as ℙ
    and Magnetic as ℙ

dynamize Field as γ
    with ↑ and ↻, ↑ and ↻
    then ─ and ↻, ─ and ↻
    then ↓ and ↻, ↓ and ↻
     and ─ and ↻, ─ and ↻

dynamize Field as ℱ
    with ↑ and ↻, ↓ and ↺
     and ─ and ↻, ─ and ↺ as ─ and ∅

dynamize γ with ↓ and ↻, ↑ and ↺:
    ─ and ↻, ─ and ↺ as ─ and ∅
""")
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_conflicting_alias(self):
        result = compile_source(PRIMITIVE + """
dynamize Primitive as θ
    with ↓ and ↺
     and ─ and ∅
""")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("does not refer to", result.stdout.decode())

    def test_static_and_neutral_start(self):
        result = compile_source(PRIMITIVE.split("dynamize")[0] + """
dynamize Primitive as ℙ
    with ↑ and ∅ as P

dynamize ℙ with ↓ and ∅:

dynamize Primitive as ℙ
    with ─ and ↺
    then ↑ and ↺
    then ─ and ↺
     and ↓ and ↺
""")
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_unverified_static_transition(self):
        result = compile_source(PRIMITIVE + """
dynamize Primitive as ℙ
    with ↓ and ↺
     and ─ and ∅
""")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("expected one tick", result.stdout.decode())

    def test_named_neutral_start(self):
        result = compile_source(SPINS + """
dynamize Field as ℱ
    with w and H
    then r and H
    then g and H
     and b and H
""")
        self.assertEqual(result.returncode, 0, result.stdout.decode())

    def test_single_moving_state(self):
        result = compile_source(PRIMITIVE.split("dynamize")[0] + "dynamize Primitive as ℙ\n    with ↑ and ↻ as r")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("requires static", result.stdout.decode())

    def test_unclosed_enumeration(self):
        result = compile_source(AXES + """
enumerate OpenAxis as Ω
    with First as A
      or Second as B
""")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unclosed `or` chain", result.stdout.decode())
        self.assertIn("Close with `and`", result.stdout.decode())

    def test_unclosed_trace(self):
        result = compile_source(PRIMITIVE.replace("    then ↓ and ↻\n     and ─ and ↻", "     and ↓ and ↻"))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("cycle is not closed", result.stdout.decode())


if __name__ == "__main__":
    unittest.main()
