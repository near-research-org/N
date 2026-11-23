"""Exercise exact sharing and replay through native N."""

import itertools
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from inventions.n.canonical.compiler import CompilerUnavailable, compile_file, find_bend
from inventions.n.canonical.lean import LeanEmitError
from inventions.n.canonical.shared_proof import Join, certificate, edge, optimize, problem, saturate


FIXTURE = ROOT / "inventions/n/tests/fixtures/shared-equality.n"


class SharedProof(unittest.TestCase):
    def test_unreachable_and_reflexive_goals(self):
        givens = {("a", "b"), ("c", "d")}
        self.assertIsNone(optimize(givens, {("a", "d")}, time.monotonic() + 10))
        self.assertEqual(optimize(givens, {("a", "a"), ("a", "b")}, time.monotonic() + 10), [])

    def test_replay_rejects_forward_references(self):
        givens = {("a", "b"), ("b", "c")}
        goals = [(3, "a", "c")]
        with self.assertRaisesRegex(LeanEmitError, "unavailable equality"):
            certificate(givens, goals, [Join(("a", "c"), "d")])

    def test_incompatible_givens_and_unmarked_target(self):
        def term(symbol):
            return [{"base": "ε", "direction": 1, "amount": symbol}]

        ir = {"scopes": [
            {"statements": [{"line": 1, "lhs": term("a"), "rhs": term("b")}]},
            {"statements": [
                {"line": 3, "lhs": term("b"), "rhs": term("c")},
                {"line": 4, "lhs": term("a"), "rhs": term("c")},
            ]},
        ]}
        with self.assertRaisesRegex(ValueError, "same comparison givens"):
            problem(ir, ["ε↑a ≅? ε↑b", "", "ε↑b ≅ ε↑c", "ε↑a ≅? ε↑c"])
        with self.assertRaisesRegex(ValueError, "Mark the final comparison"):
            problem(ir, ["ε↑a ≅ ε↑b"])

    def test_strict_gap_for_every_individually_shortest_selection(self):
        try:
            find_bend()
        except CompilerUnavailable as exc:
            self.skipTest(str(exc))
        givens, goals = problem(compile_file(FIXTURE), FIXTURE.read_text().splitlines())
        goals = {edge(a, b) for _, a, b in goals}
        atoms = sorted({v for pair in givens | goals for v in pair})
        universe = set(itertools.combinations(atoms, 2)) - givens
        deadline = time.monotonic() + 10
        self.assertEqual(len(optimize(givens, goals, deadline)), 5)
        shortest_choices = []
        for goal in sorted(goals):
            self.assertEqual(len(optimize(givens, {goal}, deadline)), 2)
            choices = [
                {goal, extra}
                for extra in universe - {goal}
                if goal in saturate(givens, {goal, extra}, atoms, deadline)[0]
            ]
            self.assertEqual(len(choices), 2)
            shortest_choices.append(choices)
        all_unions = [len(set.union(*selection)) for selection in itertools.product(*shortest_choices)]
        self.assertEqual(all_unions, [6] * 8)

    def test_cli_certificate_and_timeout_preserves_output(self):
        try:
            find_bend()
        except CompilerUnavailable as exc:
            self.skipTest(str(exc))
        if not shutil.which("lean"):
            self.skipTest("Lean is unavailable")
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "Proof.lean"
            cmd = [ROOT / "inventions/n/bin/n", "compress", FIXTURE, "-o", output, "--seconds", "180"]
            checked = subprocess.run(cmd, cwd=ROOT, check=True, capture_output=True, text=True)
            report = json.loads(checked.stdout)
            self.assertEqual((report["status"], report["cost"]), ("optimal", 5))
            original = output.read_bytes()
            self.assertEqual(original.count(b":= Eq.trans"), 5)
            replay = subprocess.run(["lean", output], cwd=ROOT, check=True, capture_output=True, text=True)
            self.assertIn("'nShared' does not depend on any axioms", replay.stdout)
            stopped = subprocess.run([*cmd, "--seconds", "0.000001"], cwd=ROOT,
                                     capture_output=True, text=True)
            self.assertEqual(stopped.returncode, 1)
            self.assertEqual(json.loads(stopped.stdout)["status"], "unresolved")
            self.assertEqual(original, output.read_bytes())
