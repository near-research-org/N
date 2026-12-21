"""Regression tests for the stdin formatter."""

import json
import pathlib
import subprocess
import sys
import unittest


FORMATTER = pathlib.Path(__file__).resolve().parents[1] / "bin/n-fmt.py"


def format_bytes(source):
    return subprocess.check_output([sys.executable, "-B", str(FORMATTER)], input=source)


class FormatterTest(unittest.TestCase):
    def check_format(self, source, expected):
        result = format_bytes(source.encode())
        self.assertEqual(result, expected.encode())
        self.assertEqual(format_bytes(result), result)

    def test_computer_science_io(self):
        source = (FORMATTER.parents[3] / "ComputerScience/IO.lean").read_text()
        self.check_format(source, source)
        self.check_format("\n".join(" ".join(line.split()) for line in source.split("\n")), source)
        self.check_format(
            "structure Buffer\nwith Memory as ↓\nand Compute as λ\n",
            "structure Buffer\n     with Memory  as ↓\n      and Compute as λ\n",
        )

    def test_reversible_process(self):
        source = (FORMATTER.parents[3] / "Experimental/Hello.lean").read_text()
        self.check_format("\n".join(" ".join(line.split()) for line in source.split("\n")), source)

    def test_reversible_overload(self):
        source = """dynamize Channel as C₁¹
    with ↑Cross ␣ over and ↻
    then ────── ─ ──── and ∅
     and ↓Cross ␣ over and ↺
"""
        self.check_format("".join(line.lstrip() for line in source.splitlines(True)), source)

    def test_byte_rivers(self):
        for module in ("QByte", "String/ASCII"):
            source = (FORMATTER.parents[3] / f"ComputerScience/{module}.lean").read_text()
            declarations, sep, functions = source.partition("/-!")
            self.check_format("".join(line.lstrip(" ") for line in declarations.splitlines(True))
                              + sep + functions, source)

    def test_domain_snippets(self):
        snippets = json.loads((FORMATTER.parents[1] / "snippets/lean 4.json").read_text())
        by_prefix = {prefix: s["body"] for s in snippets.values() for prefix in s["prefix"]}
        for prefix, symbol in (("mu", "μ"), ("lambda", "λ"), ("reg", "ℛ"), ("calr", "ℛ"),
                               ("photon", "γ₂²"), ("field", "ℱ₂²"), ("gamma", "γ"),
                               ("psi", "ψ"), ("psi2", "ψ²"), ("psi4", "ψ⁴"), ("psi8", "ψ⁸"),
                               ("bit", "ψ"), ("byte", "ψ⁸"), ("ascii", "𝒜"), ("space", "␣")):
            self.assertEqual(by_prefix[prefix], [symbol])

    def test_kernel_files(self):
        for name in ("N/Verifier.lean", "N/Sugar.lean", "N/Primes.lean",
                     "N/Compiler.lean", "StandardModel/Constants.lean",
                     "StandardModel/Higgs.lean", "StandardModel/Photon.lean",
                     "Langlands/Calculus.lean", "Langlands/Lagrangian.lean", "Langlands/Lattice.lean",
                     "Langlands/Primes.lean", "Langlands/Tensors.lean", "Langlands/Trigonometry.lean",
                     "Experimental/UNSAT.lean"):
            with self.subTest(name=name):
                source = (FORMATTER.parents[3] / name).read_text()
                self.check_format(source, source)

    def test_enumerate_rivers(self):
        header = "module\nprelude\npublic import Verifier\npublic meta import Sugar\n\n"
        self.check_format(
            header + "enumerate Polarity as θ\n"
            "  with Positivity as ↑\n"
            "or Neutrality  as  ─\n"
            "  or Negativity as ↓\n"
            "\n"
            "enumerate  Evolution as ε\n"
            "with Clockwise as ↻\n"
            "     or   Staticwise as ∅\n"
            "or Counter-clockwise as ↺\n",
            header + "enumerate Polarity   as θ\n"
            "     with Positivity as ↑\n"
            "       or Neutrality as ─\n"
            "       or Negativity as ↓\n"
            "\n"
            "enumerate Evolution         as ε\n"
            "     with Clockwise         as ↻\n"
            "       or Staticwise        as ∅\n"
            "       or Counter-clockwise as ↺\n",
        )

    def test_single_field_structure(self):
        self.check_format(
            "structure Integers as ℤ\nwith Axis as θ\n\n"
            "structure Integers as ℤ²\nwith Base as ℤ\nand Axis as ℤ\n",
            "structure Integers as ℤ\n     with Axis     as θ\n\n"
            "structure Integers as ℤ²\n     with Base     as ℤ\n      and Axis     as ℤ\n",
        )
        self.check_format(
            "structure Foo as ℤ\nwith Coordinate as θ",
            "structure Foo        as ℤ\n     with Coordinate as θ",
        )

    def test_structure_header_sets_width(self):
        self.check_format(
            "structure Primitive as ℙ\n"
            "  with Phase as θ\n"
            "  and Spin as ε",
            "structure Primitive as ℙ\n"
            "     with Phase     as θ\n"
            "      and Spin      as ε",
        )

    def test_anonymous_river(self):
        self.check_format(
            "structure Photon as  γ₂²\n    with   ℙ\n    and ℙ -- second\n",
            "structure Photon as γ₂²\n     with ℙ\n      and ℙ -- second\n",
        )

    def test_modified_header(self):
        self.check_format(
            "public structure Pair as P\n"
            "  with Phase as θ\n"
            "  and Chirality as ε\n",
            "public structure Pair      as P\n"
            "            with Phase     as θ\n"
            "             and Chirality as ε\n",
        )

    def test_comments_and_line_endings(self):
        comment = (
            "/- outer /- inner -/\r\n"
            "with Unrelated as χ\r\n"
            "-/\r\n"
        )
        self.check_format(
            "  structure Pair as P  -- pair\r\n"
            "    with Current Phase as θ /- phase -/\r\n"
            f"{comment}"
            "    and Spin as ε\t-- spin\r\n",
            "  structure Pair          as P  -- pair\r\n"
            "       with Current Phase as θ /- phase -/\r\n"
            f"{comment}"
            "        and Spin          as ε\t-- spin\r\n",
        )

    def test_colon_blocks(self):
        self.check_format(
            "structure Primitive as ℙ:\n"
            "    Phase as θ\n"
            "    and Chirality as ε\n"
            "enumerate Evolution:\n"
            "    Clockwise as ↻\n"
            "    Counter-clockwise as ↺\n",
            "structure Primitive as ℙ:\n"
            "    Phase         as θ\n"
            "    and Chirality as ε\n"
            "enumerate Evolution:\n"
            "    Clockwise         as ↻\n"
            "    Counter-clockwise as ↺\n",
        )

    def test_colon_fields_keep_indentation(self):
        self.check_format(
            "structure Primitive as ℙ:\n"
            "        Phase as θ\n"
            "    and Chirality as ε\n",
            "structure Primitive as ℙ:\n"
            "        Phase     as θ\n"
            "    and Chirality as ε\n",
        )

    def test_dynamize_rivers(self):
        self.check_format(
            "dynamize  Primitive   as ℙ\n"
            "with ↑ and ↻\n"
            "then ─  and ↻\n"
            "then ↓ and ↻\n"
            "and ─ and ↻\n\n"
            "dynamize Field  as  γ₂²\n"
            "with ↑ and ↻,↑ and ↻\n"
            "then ─ and ↻ , ─ and ↻\n"
            "then ↓ and ↻, ↓ and ↻\n"
            "and ─ and ↻, ─ and ↻\n\n"
            "dynamize Field as  ℱ₂²\n"
            "with ↑ and ↻, ↓ and ↺\n"
            "and ─ and ↻, ─ and ↺   as ─ and ∅",
            "dynamize Primitive as  ℙ\n"
            "    with         ↑ and ↻\n"
            "    then         ─ and ↻\n"
            "    then         ↓ and ↻\n"
            "     and         ─ and ↻\n\n"
            "dynamize Field as γ₂²\n"
            "    with ↑ and ↻, ↑ and ↻\n"
            "    then ─ and ↻, ─ and ↻\n"
            "    then ↓ and ↻, ↓ and ↻\n"
            "     and ─ and ↻, ─ and ↻\n\n"
            "dynamize Field as ℱ₂²\n"
            "    with ↑ and ↻, ↓ and ↺\n"
            "     and ─ and ↻, ─ and ↺ as ─ and ∅",
        )

    def test_named_rows_and_combining_width(self):
        self.check_format(
            "dynamize Spin  as σ\r\n"
            "with ↓ and ↺  as   r -- first\r\n"
            "then ─ and ↺ as g\r\n"
            "then ↑ and ↺ as b\r\n"
            "and ─ and ↺ as w\r\n"
            "dynamize Field as ℱ₂²\r\n"
            "with r̄ and r\r\n"
            "and ─ and ∅",
            "dynamize Spin as  σ\r\n"
            "    with    ↓ and ↺ as r -- first\r\n"
            "    then    ─ and ↺ as g\r\n"
            "    then    ↑ and ↺ as b\r\n"
            "     and    ─ and ↺ as w\r\n"
            "dynamize Field as  ℱ₂²\r\n"
            "    with     r̄ and r\r\n"
            "     and     ─ and ∅",
        )

    def test_static_singleton(self):
        for colon in ("", ":"):
            self.check_format(
                f"dynamize  Spin  as σ{colon}\nwith ─  and ∅   as H -- fixed",
                f"dynamize Spin as  σ{colon}\n    with    ─ and ∅ as H -- fixed",
            )

    def test_dynamize_single_and(self):
        self.check_format(
            "dynamize P as ℙ:\n"
            "with ↑ and ↻\n"
            "and Down and ↺",
            "dynamize P    as  ℙ:\n"
            "    with    ↑ and ↻\n"
            "     and Down and ↺",
        )

    def test_dynamize_repeated_with(self):
        comment = "/- outer /- nested -/\r\nthen ignored and ↺\r\n-/\r\n"
        self.check_format(
            "  dynamize P as ℙ:  -- header\r\n"
            "with ↑ and ↻\t-- first\r\n"
            f"{comment}"
            "with Phase and ↺ /- second -/\r\n"
            "with ↓ and ∅\r\n",
            "  dynamize P     as  ℙ:  -- header\r\n"
            "      with     ↑ and ↻\t-- first\r\n"
            f"{comment}"
            "      with Phase and ↺ /- second -/\r\n"
            "      with     ↓ and ∅\r\n",
        )

    def test_dynamize_pair_results(self):
        self.check_format(
            "dynamize LongName as  ℱ₂²:\r\n"
            "with A and B,C and D as X and Y -- first\r\n"
            "then Long and B, C and D\t-- middle\r\n"
            "and A and B, C and DD  as   X  and Z\r\n",
            "dynamize LongName as ℱ₂²:\r\n"
            "    with A and B, C and D    as X and Y -- first\r\n"
            "    then Long and B, C and D\t-- middle\r\n"
            "     and A and B, C and DD   as X and Z\r\n",
        )

    def test_dynamize_without_alias(self):
        self.check_format(
            "dynamize Field:\n  with ↑ and ↻,↓ and ↺\n and ─ and ↻,─ and ↺ as ─ ∅\n",
            "dynamize Field:\n    with ↑ and ↻, ↓ and ↺\n     and ─ and ↻, ─ and ↺ as ─ ∅\n",
        )

    def test_dynamize_inline_forms(self):
        source = (
            "dynamize P as ℙ with ↑ and ↻ then ─ and ↺ and ↓ and ↻\n"
            "dynamize P as ℙ:\n"
            "  with ↑ and ↻\n"
            "  then ─ and ↺ and ↓ and ↻\n"
            "dynamize F as ℱ₂²\n"
            "  with ↑ and ↻, ↓ and ↺ and ─ and ↻, ─ and ↺\n"
        )
        self.check_format(source, source)

    def test_unchanged_forms(self):
        source = (
            "prelude\nimport N\n\n"
            "structure Photon as γ₂²\n"
            "     with ℙ\n"
            "      and ℙ\n\n"
            "structure Photon as γ₂²:\n"
            "    ℙ and ℙ\n\n"
            "structure Pair as P with Phase as θ and Chirality as ε\n"
            "structure Pair as P:\n"
            "    Phase as θ and Chirality  as  ε\n\n"
            "dynamize Primitive as ℙ:\n"
            "    with ↑ and ↻\n"
        )
        self.check_format(source, source)


if __name__ == "__main__":
    unittest.main()
