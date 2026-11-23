"""Native Collatz: exact ordinary transitions, stopping, and one finite path."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kernel import P, Rejected, app, check_theorem
from n import World
from serial import numeral
from syntax import parse_module


def tick(n):
    """Positive tick chain, deliberately not a decimal birth-flower literal."""
    if n < 1:
        raise ValueError("ticks start at one")
    value = P([])
    for _ in range(n - 1):
        value = P([value])
    return value


class Collatz(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.world = World(quiet=True)
        cls.world.load("collatz")

    def test_exact_ordinary_transitions(self):
        for n, m in ((2, 1), (3, 10), (10, 5), (5, 16),
                     (16, 8), (8, 4), (4, 2)):
            with self.subTest(n=n, m=m):
                proof = self.world.rules[f"collatz.{n}.{m}"]
                self.assertEqual(proof.hyps, [])
                self.assertEqual(proof.concl, app("cstep", [tick(n), tick(m)]))
                self.assertEqual(proof.layer, "theorem")
                self.assertIn("collatz.odd" if n % 2 else "collatz.even", proof.uses)
                self.assertIn("times.one", proof.uses)
                self.assertFalse(any(name.startswith("import.") for name in proof.uses))

    def test_one_has_no_outgoing_transition(self):
        proof = self.world.rules["collatz.one.stops"]
        expected = app("not", [app("cstep", [tick(1), ("V", "M")])])
        self.assertEqual(proof.hyps, [])
        self.assertEqual(proof.concl, expected)
        self.assertIn("cstep.induct", proof.uses)

    def test_three_reaches_one_by_the_checked_steps(self):
        proof = self.world.rules["collatz.three.reaches.one"]
        expected = app("runs", [("A", "collatz"), tick(3), tick(1)])
        self.assertEqual(proof.hyps, [])
        self.assertEqual(proof.concl, expected)
        self.assertIn("runs.cons", proof.uses)
        self.assertIn("collatz.even", proof.uses)
        self.assertIn("collatz.odd", proof.uses)

    def test_changing_a_transition_breaks_the_path(self):
        proof = self.world.rules["collatz.three.reaches.one"]
        changed = [(label, "collatz.5.16" if rule == "collatz.3.10" else rule,
                    values, refs) for label, rule, values, refs in proof.proof]
        with self.assertRaises(Rejected):
            check_theorem("broken.path", [], proof.concl, changed, self.world.rules)

    def test_two_step_observations_are_proved_paths(self):
        for a, b in ((3, 5), (5, 8)):
            with self.subTest(a=a, b=b):
                proof = self.world.rules[f"collatz.{a}.{b}.path"]
                self.assertEqual(proof.hyps, [])
                self.assertEqual(proof.concl,
                                 app("runs", [("A", "collatz"), tick(a), tick(b)]))
                self.assertIn("runs.induct", proof.uses)

    def test_general_retiming_target_is_not_a_rule(self):
        self.assertIn("collatz.acceleration.arithmetic", self.world.targets)
        self.assertNotIn("collatz.acceleration.arithmetic", self.world.rules)

    def test_positive_parameter_cannot_be_omitted(self):
        raw = ("F", "times", (tick(2), tick(1)))
        with self.assertRaisesRegex(Rejected, "premises"):
            check_theorem("broken.even", [], app("cstep", [raw, tick(1)]),
                          [("s", "collatz.even", {"K": tick(1)}, [])],
                          self.world.rules)

    def test_no_extra_transition_can_extend_closed_definition(self):
        module = parse_module(
            "module broken\nrule broken.one: |- cstep((), (()))\n", numeral)
        with self.assertRaisesRegex(Rejected, "inductive.*closed"):
            self.world.add("broken", module["items"][0])


if __name__ == "__main__":
    unittest.main()
