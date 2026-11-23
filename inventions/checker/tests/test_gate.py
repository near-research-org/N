"""Integration controls for the Lean evidence gate, using the pinned environment."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from inventions.checker import check


class LeanGateControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean, _, cls.paths = check.environment()

    def compile(self, body, declaration="candidate"):
        with tempfile.TemporaryDirectory(prefix="gate-control-", dir=check.BUILD) as directory:
            root = Path(directory)
            (root / "Control.lean").write_text("import FTN\n" + body)
            result = check.compile_file(self.lean, [check.BUILD, *self.paths], root,
                                        "Control", True, declaration)
            retained = (root / ".build/Control.olean").exists()
        return result, retained

    def test_genuine_proof_is_accepted(self):
        result, retained = self.compile("theorem candidate : True := by trivial\n#print axioms candidate\n")
        self.assertEqual(result["status"], "proved")
        self.assertTrue(retained)

    def test_open_goal_has_no_usable_artifact(self):
        result, retained = self.compile("theorem candidate : False := by done\n#print axioms candidate\n")
        self.assertEqual(result["status"], "open")
        self.assertFalse(retained)

    def test_assuming_the_answer_is_rejected(self):
        result, retained = self.compile(
            "axiom assumed_answer : False\ntheorem candidate : False := assumed_answer\n#print axioms candidate\n")
        self.assertEqual(result["status"], "build_error")
        self.assertIn("assumed_answer", result["unexpected_axioms"])
        self.assertFalse(retained)

    def test_admitted_proof_is_rejected(self):
        result, retained = self.compile("theorem candidate : False := by sorry\n#print axioms candidate\n")
        self.assertEqual(result["status"], "build_error")
        self.assertFalse(retained)

    def test_missing_target_audit_is_rejected(self):
        result, retained = self.compile("theorem candidate : True := by trivial\n")
        self.assertEqual(result["status"], "build_error")
        self.assertFalse(retained)

    def test_type_error_is_not_a_mathematical_gap(self):
        result, retained = self.compile("theorem candidate : False := unknown_lemma\n#print axioms candidate\n")
        self.assertEqual(result["status"], "build_error")
        self.assertFalse(retained)


if __name__ == "__main__":
    unittest.main()
