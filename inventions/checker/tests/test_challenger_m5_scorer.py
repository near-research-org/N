"""Empirical stress-testing of observation scoring (inventions/checker/benchmarks/observations.py and experiments/physics/scorer/scoring.py).

Adversarial Challenger Suite:
1. Validates that authentic native FTN predictions have input_count == 0 (zero smuggled inputs).
2. Verifies that perturbing derived predictions triggers chi2 shifts and verdict transitions:
   - Within 2 sigma: pass
   - Between 2 and 5 sigma: partial
   - Beyond 5 sigma: fail (refutation)
3. Verifies that upper-limit bounds are strictly enforced (gw170817 speed difference).
4. Verifies that smuggling inputs via status='input' or input_ids triggers input_count > 0.
5. Verifies validation error boundaries (NaN, Inf, domain violations, unit mismatches).
"""
import copy
import math
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "experiments/physics/scorer"))
from scoring import load_catalogue, score, ValidationError


class ChallengerScorerStressTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalogue = load_catalogue(ROOT / "experiments/physics/scorer/catalogue")
        cls.authentic_predictions = {
            "relativity.ives_stilwell.botermann2014": {
                "status": "derived", "value": 0.0, "uncertainty": 0.0, "units": "1",
                "source": {"citation": "FTN Relativity.ftn_run_1", "year": 2026, "url": "https://github.com/near/FTN"}
            },
            "gravity.microscope.eta_ti_pt": {
                "status": "derived", "value": 0.0, "uncertainty": 0.0, "units": "1",
                "source": {"citation": "FTN Cl3_spin.ftn_run_3", "year": 2026, "url": "https://github.com/near/FTN"}
            },
            "gravity.gw170817.absolute_speed_difference": {
                "status": "derived", "value": 0.0, "uncertainty": 0.0, "units": "1",
                "source": {"citation": "FTN Cl3_spin.ftn_run_2", "year": 2026, "url": "https://github.com/near/FTN"}
            },
            "gravity.cassini.gamma_minus_one": {
                "status": "derived", "value": 0.0, "uncertainty": 0.0, "units": "1",
                "source": {"citation": "FTN Cl3_spin.ftn_run_1", "year": 2026, "url": "https://github.com/near/FTN"}
            }
        }

    def test_authentic_predictions_zero_smuggled_inputs(self):
        """Authentic native predictions must have zero smuggled inputs."""
        res = score(self.catalogue, self.authentic_predictions)
        summary = res["summary"]
        self.assertEqual(summary["input_count"], 0, f"Smuggled inputs detected: {summary['input_ids']}")
        self.assertEqual(summary["input_entries"], 0)
        self.assertEqual(summary["input_ids"], [])
        self.assertEqual(summary["derived"], 4)
        self.assertEqual(summary["verdicts"]["fail"], 0)
        self.assertEqual(summary["verdicts"]["pass with input"], 0)
        self.assertGreater(summary["chi2"], 0.0)

    def test_perturbation_triggers_chi2_change_and_fail_verdict(self):
        """Perturbing Ives-Stilwell value beyond 5 sigma must trigger verdict='fail' and surge chi2."""
        perturbed = copy.deepcopy(self.authentic_predictions)
        base_res = score(self.catalogue, perturbed)
        base_chi2 = base_res["summary"]["chi2"]

        # Ives-Stilwell observed = 1.5e-9, uncert = 2.3e-9.
        # Perturb by +10 sigma away from observation: value = 1.5e-9 + 10 * 2.3e-9 = 2.45e-8
        perturbed["relativity.ives_stilwell.botermann2014"]["value"] = 2.45e-8
        res = score(self.catalogue, perturbed)
        row = next(r for r in res["rows"] if r["id"] == "relativity.ives_stilwell.botermann2014")

        self.assertEqual(row["verdict"], "fail")
        self.assertAlmostEqual(row["pull"], 10.0, places=3)
        self.assertAlmostEqual(row["chi2"], 100.0, places=2)
        self.assertGreater(res["summary"]["chi2"], base_chi2 + 90.0)
        self.assertEqual(res["summary"]["verdicts"]["fail"], 1)

    def test_perturbation_triggers_partial_verdict(self):
        """Perturbing Ives-Stilwell to 3 sigma must trigger verdict='partial'."""
        perturbed = copy.deepcopy(self.authentic_predictions)
        # Observed: 1.5e-9, uncert: 2.3e-9 -> 1.5e-9 + 3.5 * 2.3e-9
        perturbed["relativity.ives_stilwell.botermann2014"]["value"] = 1.5e-9 + 3.5 * 2.3e-9
        res = score(self.catalogue, perturbed)
        row = next(r for r in res["rows"] if r["id"] == "relativity.ives_stilwell.botermann2014")

        self.assertEqual(row["verdict"], "partial")
        self.assertAlmostEqual(row["pull"], 3.5, places=3)
        self.assertAlmostEqual(row["chi2"], 12.25, places=2)

    def test_perturbation_exact_zero_residual(self):
        """Setting prediction exactly to observed value must yield pull=0 and chi2=0."""
        perturbed = copy.deepcopy(self.authentic_predictions)
        perturbed["relativity.ives_stilwell.botermann2014"]["value"] = 1.5e-9
        res = score(self.catalogue, perturbed)
        row = next(r for r in res["rows"] if r["id"] == "relativity.ives_stilwell.botermann2014")

        self.assertEqual(row["verdict"], "pass")
        self.assertAlmostEqual(row["pull"], 0.0, places=5)
        self.assertAlmostEqual(row["chi2"], 0.0, places=5)

    def test_upper_limit_bound_violation(self):
        """Exceeding GW170817 upper limit (7e-16) must mark bound_compatible=False."""
        perturbed = copy.deepcopy(self.authentic_predictions)
        # Authentic value is 0.0 <= 7e-16 -> compatible
        res0 = score(self.catalogue, perturbed)
        row0 = next(r for r in res0["rows"] if r["id"] == "gravity.gw170817.absolute_speed_difference")
        self.assertTrue(row0["bound_compatible"])
        self.assertIn("is compatible with", row0["reason"])

        # Perturb above upper limit
        perturbed["gravity.gw170817.absolute_speed_difference"]["value"] = 1.0e-14
        res1 = score(self.catalogue, perturbed)
        row1 = next(r for r in res1["rows"] if r["id"] == "gravity.gw170817.absolute_speed_difference")
        self.assertFalse(row1["bound_compatible"])
        self.assertIn("is outside", row1["reason"])

    def test_smuggled_input_detection(self):
        """Scorer must detect smuggled inputs when status='input' or input_ids are provided."""
        tampered = copy.deepcopy(self.authentic_predictions)
        tampered["relativity.ives_stilwell.botermann2014"]["status"] = "input"
        res = score(self.catalogue, tampered)
        self.assertEqual(res["summary"]["input_count"], 1)
        self.assertIn("relativity.ives_stilwell.botermann2014", res["summary"]["input_ids"])
        self.assertEqual(res["summary"]["verdicts"]["pass with input"], 1)

        # Smuggled external parameter ID
        tampered2 = copy.deepcopy(self.authentic_predictions)
        tampered2["gravity.microscope.eta_ti_pt"]["input_ids"] = ["smuggled_fitted_constant_G"]
        res2 = score(self.catalogue, tampered2)
        self.assertEqual(res2["summary"]["input_count"], 1)
        self.assertIn("smuggled_fitted_constant_G", res2["summary"]["input_ids"])

    def test_validation_error_boundaries(self):
        """Scorer must strictly reject non-finite, negative uncertainty, or mismatched unit inputs."""
        for bad_val in (float("nan"), float("inf"), -float("inf")):
            p = copy.deepcopy(self.authentic_predictions)
            p["relativity.ives_stilwell.botermann2014"]["value"] = bad_val
            with self.assertRaises(ValidationError):
                score(self.catalogue, p)

        # Negative uncertainty
        p = copy.deepcopy(self.authentic_predictions)
        p["relativity.ives_stilwell.botermann2014"]["uncertainty"] = -1.0
        with self.assertRaises(ValidationError):
            score(self.catalogue, p)

        # Unit mismatch
        p = copy.deepcopy(self.authentic_predictions)
        p["relativity.ives_stilwell.botermann2014"]["units"] = "GeV"
        with self.assertRaises(ValidationError):
            score(self.catalogue, p)

        # Unknown ID
        p = copy.deepcopy(self.authentic_predictions)
        p["nonexistent.physics.observable"] = {
            "status": "derived", "value": 1.0, "uncertainty": 0.1, "units": "1"
        }
        with self.assertRaises(ValidationError):
            score(self.catalogue, p)


if __name__ == "__main__":
    unittest.main()
