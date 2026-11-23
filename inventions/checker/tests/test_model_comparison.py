"""Prevent numerical model residuals from silently acquiring false units or scope."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from inventions.checker.benchmarks.observations import catalogue_comparison


class ModelComparisonControls(unittest.TestCase):
    def test_matching_units_keep_training_scope(self):
        model = {"calculation": {"prediction_MeV": 105, "training": True}}
        result = catalogue_comparison(model, {"units": "MeV", "value": 100})
        self.assertEqual(result["catalogue_comparison"]["difference"], 5)
        self.assertEqual(result["catalogue_comparison"]["relative_difference"], 0.05)
        self.assertTrue(result["calculation"]["training"])
        self.assertNotIn("catalogue_comparison", model)
        self.assertNotIn("ftn_prediction", result)

    def test_incompatible_units_are_not_compared(self):
        result = catalogue_comparison({"calculation": {"prediction_MeV": 1}},
                                      {"units": "keV", "value": 1000})
        self.assertNotIn("catalogue_comparison", result)

    def test_excluded_extrapolation_is_not_a_prediction(self):
        result = catalogue_comparison({"calculation": {"model_value": 3,
            "units": "keV/nucleon", "status": "outside_model_domain"}},
            {"units": "keV/nucleon", "value": 2})
        self.assertEqual(result["comparison_status"], "outside_model_domain")
        self.assertNotIn("catalogue_comparison", result)


if __name__ == "__main__":
    unittest.main()
