"""Adversarial statistical fixtures independent of the catalogue snapshots."""
import copy
import math
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scoring import ValidationError, score, validate_catalogue


SOURCE = {"citation": "Synthetic test fixture", "year": 2026, "url": "https://example.org/fixture"}


def prediction(value=0, uncertainty=0, status="derived", **extra):
    return {"value": value, "uncertainty": uncertainty, "status": status, "note": "Test fixture", **extra}


def entry(ident="x", **extra):
    return {"id": ident, "area": "test", "part": "A", "quantity": ident,
            "value": 0, "uncertainty": 1, "units": "1", "source": SOURCE,
            "tests": "Synthetic statistical behavior", "correlated_with": [],
            "reference": prediction(None, None, "open", source=SOURCE), **extra}


def catalogue(*entries, groups=None):
    return {"schema_version": 1, "entries": list(entries), "covariance_groups": groups or []}


def covariance(ids=("x", "y"), matrix=None, ident="joint"):
    return {"id": ident, "ids": list(ids), "matrix": matrix or [[1, .5], [.5, 1]], "source": SOURCE}


class IndependentScoringReview(unittest.TestCase):
    def one(self, observation=None, pred=None):
        return score(catalogue(observation or entry()), {"x": pred or prediction()})

    def test_missing_predictions_are_open_not_perfect_zero_fit(self):
        report = score(catalogue(entry()), {})
        self.assertEqual(report["rows"][0]["verdict"], "open")
        self.assertEqual(report["summary"]["coverage"], 0)
        self.assertIsNone(report["summary"]["chi2"])
        self.assertEqual(report["summary"]["excluded_entries"], 1)

    def test_fitted_observation_is_input_not_predictive_evidence(self):
        report = self.one(pred=prediction(status="input", input_ids=["parameter"]))
        self.assertEqual(report["rows"][0]["verdict"], "pass with input")
        self.assertEqual(report["summary"]["input_count"], 1)
        self.assertEqual(report["summary"]["coverage"], 0)
        self.assertIsNone(report["summary"]["chi2"])

    def test_inputs_count_unique_parameters_and_disclosed_dependencies(self):
        report = score(catalogue(entry("x"), entry("y"), entry("z")), {
            "x": prediction(status="input", input_ids=["shared"]),
            "y": prediction(status="input", input_ids=["shared"]),
            "z": prediction(input_ids=["shared", "external"]),
        })
        self.assertEqual(report["summary"]["input_count"], 2)
        self.assertEqual(report["summary"]["input_entries"], 2)
        self.assertEqual(report["summary"]["coverage"], 1 / 3)
        self.assertEqual(report["summary"]["scored_entries"], 1)

    def test_unknown_prediction_error_never_becomes_exact(self):
        report = self.one(pred=prediction(0, None))
        self.assertIsNone(report["rows"][0]["pull"])
        self.assertEqual(report["rows"][0]["verdict"], "partial")
        self.assertEqual(report["summary"]["coverage"], 1)
        self.assertEqual(report["summary"]["scored_entries"], 0)
        self.assertIsNone(report["summary"]["chi2"])

    def test_unknown_measurement_error_is_unscored(self):
        report = self.one(observation=entry(uncertainty=None))
        self.assertIsNone(report["rows"][0]["pull"])
        self.assertIsNone(report["summary"]["chi2"])

    def test_asymmetric_errors_select_opposing_sides(self):
        obs = entry(uncertainty={"minus": 1, "plus": 3})
        pred = prediction(2, {"minus": 4, "plus": 11})
        self.assertAlmostEqual(self.one(obs, pred)["rows"][0]["pull"], .4)
        pred["value"] = -2
        self.assertAlmostEqual(self.one(obs, pred)["rows"][0]["pull"], -2 / math.sqrt(122))

    def test_two_known_errors_combine_in_quadrature(self):
        report = self.one(entry(uncertainty=3), prediction(10, 4))
        self.assertAlmostEqual(report["rows"][0]["pull"], 2)
        self.assertAlmostEqual(report["summary"]["chi2"], 4)

    def test_zero_combined_error_is_not_a_calibrated_success(self):
        report = self.one(entry(uncertainty=0), prediction(0, 0))
        self.assertEqual(report["rows"][0]["verdict"], "partial")
        self.assertIsNone(report["summary"]["chi2"])

    def test_documented_verdict_boundaries(self):
        for value, verdict in [(2, "pass"), (2.01, "partial"), (5, "partial"), (5.01, "fail"), (-6, "fail")]:
            with self.subTest(value=value):
                self.assertEqual(self.one(pred=prediction(value))["rows"][0]["verdict"], verdict)

    def test_limits_do_not_masquerade_as_gaussian_measurements(self):
        for kind, value, compatible in [("upper_limit", 9, True), ("upper_limit", 11, False),
                                        ("lower_limit", 9, False), ("lower_limit", 11, True)]:
            with self.subTest(kind=kind, value=value):
                report = self.one(entry(kind=kind, value=10, uncertainty=None, confidence_level=.95), prediction(value))
                row = report["rows"][0]
                self.assertEqual(row["bound_compatible"], compatible)
                self.assertEqual(row["verdict"], "partial")
                self.assertIsNone(row["pull"])
                self.assertIsNone(report["summary"]["chi2"])

    def test_one_way_correlations_exclude_both_rows(self):
        report = score(catalogue(entry("x", correlated_with=["y"]), entry("y")),
                       {"x": prediction(1), "y": prediction(1)})
        self.assertEqual(report["summary"]["scored_entries"], 0)
        self.assertEqual(report["summary"]["excluded_entries"], 2)
        self.assertTrue(all(row["pull"] == 1 for row in report["rows"]))
        self.assertIsNone(report["summary"]["chi2"])

    def test_missing_full_likelihood_keeps_only_diagnostic_pull(self):
        report = self.one(entry(likelihood_group="cmb"), prediction(1))
        self.assertEqual(report["rows"][0]["pull"], 1)
        self.assertIsNone(report["summary"]["chi2"])

    def test_circular_boundary_and_multiple_turns(self):
        for observed, predicted, expected in [(359, 1, 2), (1, 359, -2), (719, -359, 2),
                                               (0, 180, -180), (0, -180, -180)]:
            with self.subTest(observed=observed, predicted=predicted):
                report = self.one(entry(value=observed, period=360), prediction(predicted))
                self.assertAlmostEqual(report["rows"][0]["pull"], expected)
                self.assertTrue(any("Circular" in w for w in report["rows"][0]["warnings"]))


class CovarianceScoringReview(unittest.TestCase):
    def two(self, preds=None, groups=None, observations=None):
        return score(catalogue(*(observations or [entry("x"), entry("y")]),
                               groups=groups or [covariance()]),
                     preds or {"x": prediction(1), "y": prediction(1)})

    def test_positive_correlation_changes_chi_square(self):
        self.assertAlmostEqual(self.two()["summary"]["chi2"], 4 / 3)
        report = self.two({"x": prediction(1), "y": prediction(-1)})
        self.assertAlmostEqual(report["summary"]["chi2"], 4)
        self.assertEqual(report["summary"]["scored_entries"], 2)
        self.assertEqual(len(report["components"]), 1)

    def test_prediction_covariance_is_added_once(self):
        report = self.two({"predictions": {"x": prediction(1, 1), "y": prediction(1, 1)},
                           "covariance_groups": [covariance(matrix=[[1, -.25], [-.25, 1]], ident="theory")]})
        self.assertAlmostEqual(report["summary"]["chi2"], 8 / 9)

    def test_theory_covariance_member_order_can_differ(self):
        report = self.two({"predictions": {"x": prediction(1, 1), "y": prediction(1, 2)},
                           "covariance_groups": [covariance(ids=("y", "x"), matrix=[[4, 0], [0, 1]], ident="theory")]})
        # Combined matrix [[2, .5], [.5, 5]]; [1,1] C^-1 [1,1]^T = 6/9.75.
        self.assertAlmostEqual(report["summary"]["chi2"], 6 / 9.75)

    def test_group_with_input_or_missing_member_is_not_independent(self):
        for pred in [prediction(status="input"), prediction(None, None, "open")]:
            report = self.two({"x": prediction(1), "y": pred})
            self.assertEqual(report["summary"]["excluded_entries"], 2)
            self.assertIsNone(report["summary"]["chi2"])

    def test_cross_group_correlation_excludes_entire_components(self):
        cat = catalogue(entry("x", correlated_with=["z"]), entry("y"), entry("z"), entry("w"),
                        groups=[covariance(), covariance(("z", "w"), ident="other")])
        report = score(cat, {k: prediction(1) for k in ("x", "y", "z", "w")})
        self.assertEqual(report["summary"]["excluded_entries"], 4)
        self.assertIsNone(report["summary"]["chi2"])

    def test_mixed_area_joint_component_is_not_attributed_twice(self):
        report = self.two(observations=[entry("x", area="one"), entry("y", area="two")])
        self.assertAlmostEqual(report["summary"]["chi2"], 4 / 3)
        self.assertIsNone(report["areas"]["one"]["chi2"])
        self.assertIsNone(report["areas"]["two"]["chi2"])

    def test_circular_covariance_uses_wrapped_residual(self):
        report = self.two({"x": prediction(1), "y": prediction(1)},
                          groups=[covariance(matrix=[[1, 0], [0, 1]])],
                          observations=[entry("x", value=359, period=360), entry("y")])
        self.assertAlmostEqual(report["summary"]["chi2"], 5)


class ValidationReview(unittest.TestCase):
    def test_unknown_prediction_and_unit_mismatch_rejected(self):
        for preds in [{"absent": prediction()}, {"x": prediction(units="GeV")}]:
            with self.assertRaises(ValidationError):
                score(catalogue(entry()), preds)

    def test_nonfinite_boolean_and_negative_errors_rejected(self):
        for field, value in [("value", math.inf), ("value", math.nan), ("value", True),
                             ("uncertainty", -1), ("uncertainty", False),
                             ("uncertainty", {"minus": 1, "plus": math.inf})]:
            with self.subTest(field=field, value=value), self.assertRaises(ValidationError):
                score(catalogue(entry()), {"x": prediction(**{field: value})})

    def test_malformed_documents_fail_with_validation_error(self):
        for invalid in [None, [], "not a mapping"]:
            with self.subTest(invalid=invalid), self.assertRaises(ValidationError):
                score(catalogue(entry()), invalid)
            with self.subTest(invalid_catalogue=invalid), self.assertRaises(ValidationError):
                validate_catalogue(invalid)

    def test_duplicate_unknown_and_self_correlations_rejected(self):
        for cat in [catalogue(entry(), entry()), catalogue(entry(correlated_with=["absent"])),
                    catalogue(entry(correlated_with=["x"]))]:
            with self.assertRaises(ValidationError):
                validate_catalogue(cat)

    def test_invalid_covariance_rejected(self):
        matrices = [[[1, 2], [2, 1]], [[1, 1], [1, 1]], [[1, .5], [.2, 1]],
                    [[1, .5]], [[2, .5], [.5, 1]], [[1, math.nan], [math.nan, 1]]]
        for matrix in matrices:
            with self.subTest(matrix=matrix), self.assertRaises(ValidationError):
                validate_catalogue(catalogue(entry("x"), entry("y"), groups=[covariance(matrix=matrix)]))

    def test_covariance_group_must_be_object(self):
        with self.assertRaises(ValidationError):
            validate_catalogue(catalogue(entry(), groups=[None]))

    def test_asymmetric_measurement_cannot_claim_gaussian_covariance(self):
        with self.assertRaises(ValidationError):
            validate_catalogue(catalogue(entry("x", uncertainty={"minus": 1, "plus": 2}), entry("y"), groups=[covariance()]))

    def test_invalid_periods_rejected(self):
        for period in [0, -1, None, True, math.inf]:
            with self.subTest(period=period), self.assertRaises(ValidationError):
                validate_catalogue(catalogue(entry(period=period)))
        with self.assertRaises(ValidationError):
            validate_catalogue(catalogue(entry(period=360, kind="upper_limit")))

    def test_invalid_source_rejected(self):
        for field, value in [("url", "javascript:alert(1)"), ("year", True), ("citation", {})]:
            src = copy.deepcopy(SOURCE)
            src[field] = value
            with self.subTest(field=field), self.assertRaises(ValidationError):
                validate_catalogue(catalogue(entry(source=src)))

    def test_optional_prediction_source_cannot_inject_executable_url(self):
        src = dict(SOURCE, url="javascript:alert(1)")
        with self.assertRaises(ValidationError):
            score(catalogue(entry()), {"x": prediction(source=src)})

    def test_physical_domain_bounds_are_inclusive(self):
        cat = catalogue(entry(value=.5, physical_domain={"minimum": 0, "maximum": 1}))
        for value in [0, 1]:
            with self.subTest(value=value):
                report = score(cat, {"x": prediction(value)})
                self.assertIsNotNone(report["rows"][0]["pull"])
        for value in [-.01, 1.01]:
            with self.subTest(value=value), self.assertRaises(ValidationError):
                score(cat, {"x": prediction(value)})

    def test_invalid_physical_domains_rejected(self):
        for domain in [None, {}, [], {"minimum": 2, "maximum": 1}, {"minimum": True},
                       {"maximum": math.inf}, {"minimum": math.nan}, {"min": 0}]:
            with self.subTest(domain=domain), self.assertRaises(ValidationError):
                validate_catalogue(catalogue(entry(physical_domain=domain)))

    def test_measured_and_reference_values_must_be_in_physical_domain(self):
        with self.assertRaises(ValidationError):
            validate_catalogue(catalogue(entry(value=-1, physical_domain={"minimum": 0})))
        for status in ["derived", "input", "open"]:
            with self.subTest(status=status), self.assertRaises(ValidationError):
                validate_catalogue(catalogue(entry(physical_domain={"minimum": 0},
                    reference=prediction(-1, None, status, source=SOURCE))))

    def test_absolute_bound_rejects_negative_predictions_before_compatibility(self):
        cat = catalogue(entry(value=10, uncertainty=None, kind="upper_limit", physical_domain={"minimum": 0}))
        for status in ["derived", "input", "open"]:
            for error in [0, None]:
                with self.subTest(status=status, uncertainty=error), self.assertRaises(ValidationError):
                    score(cat, {"x": prediction(-1, error, status)})
        self.assertTrue(score(cat, {"x": prediction(0)})["rows"][0]["bound_compatible"])

    def test_null_open_value_is_allowed_in_physical_domain(self):
        report = score(catalogue(entry(physical_domain={"minimum": 0})), {"x": prediction(None, None, "open")})
        self.assertEqual(report["rows"][0]["verdict"], "open")

    def test_physical_domain_does_not_clip_error_bars(self):
        report = score(catalogue(entry(value=0, uncertainty=1, physical_domain={"minimum": 0})), {"x": prediction(.1, 1)})
        self.assertAlmostEqual(report["rows"][0]["pull"], .1 / math.sqrt(2))


if __name__ == "__main__":
    unittest.main()
