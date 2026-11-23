"""Report prose must stay within the results supplied by the recorded run.

These fixtures exercise presentation only; they do not certify Lean proofs.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from inventions.checker.benchmarks.export_report import research_frontiers


def report_with(records):
    return {"derivations": {"records": [
        {"module": module, "status": status} for module, status in records
    ]}}


class RecordedResearchScope(unittest.TestCase):
    GROUPS = (
        (("ParticleFitRotating", "ParticleFitBaryon"), "proton/neutron"),
        (("ParticleAlgebraWeak", "ParticleAlgebraSlots", "ParticleAlgebraColor"),
         "selects three colours"),
        (("MarketOperationalChecker", "MarketOperationalClock"),
         "actual source certificates and operation counts"),
    )

    def test_old_or_empty_report_has_no_later_results(self):
        for report in ({}, report_with([("UnrelatedEarlierModule", "checked")])):
            with self.subTest(report=report):
                text = research_frontiers(report)
                self.assertIn("no verified result for the later diagnostic summaries", text)
                self.assertNotIn("force is proved o(n)", text)
                for _, claim in self.GROUPS:
                    self.assertNotIn(claim, text)

    def test_open_or_failed_arithmetic_does_not_become_a_result(self):
        for status in ("open", "build_error"):
            with self.subTest(status=status):
                text = research_frontiers(report_with([
                    ("ArithmeticCharacterCancellation", status),
                    ("ArithmeticCharacterInverse", "checked"),
                ]))
                self.assertNotIn("force is proved o(n)", text)
                self.assertIn("no verified result", text)

    def test_combined_claim_requires_every_recorded_result(self):
        for modules, claim in self.GROUPS:
            for unavailable in modules:
                for status in (None, "open", "build_error"):
                    with self.subTest(group=modules, unavailable=unavailable, status=status):
                        records = [(module, "checked") for module in modules
                                   if module != unavailable]
                        if status is not None:
                            records.append((unavailable, status))
                        text = research_frontiers(report_with(records))
                        self.assertNotIn(claim, text)

    def test_complete_recorded_group_only_displays_its_own_claim(self):
        for modules, claim in self.GROUPS:
            with self.subTest(group=modules):
                text = research_frontiers(report_with([(module, "checked") for module in modules]))
                self.assertIn(claim, text)
                self.assertNotIn("no verified result", text)
                self.assertNotIn("force is proved o(n)", text)
                for other_modules, other_claim in self.GROUPS:
                    if other_modules != modules:
                        self.assertNotIn(other_claim, text)


if __name__ == "__main__":
    unittest.main()
