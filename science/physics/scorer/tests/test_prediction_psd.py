"""Shared prediction uncertainties may have rank below the observation dimension."""
import math
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scoring import ValidationError, score, validate_prediction_psd
from test_scoring_review import catalogue, covariance, entry, prediction


def fixture(scales=(1, 1)):
    ids = [f"x{i}" for i in range(len(scales))]
    observations = [entry(ident, uncertainty=scale) for ident, scale in zip(ids, scales)]
    measurement_covariance = [[scale * scale if i == j else 0 for j in range(len(ids))]
                              for i, scale in enumerate(scales)]
    data = catalogue(*observations, groups=[covariance(ids, measurement_covariance, "observed")])
    predictions = {ident: prediction(value=scale, uncertainty=scale) for ident, scale in zip(ids, scales)}
    model_covariance = [[a * b for b in scales] for a in scales]
    return data, {"predictions": predictions,
                  "covariance_groups": [covariance(ids, model_covariance, "predicted")]}


class PredictionPSDTests(unittest.TestCase):
    def test_shared_rank_one_prediction_covariance_is_scored_once(self):
        data, predictions = fixture()
        result = score(data, predictions)
        self.assertEqual(result["summary"]["scored_entries"], 2)
        self.assertAlmostEqual(result["summary"]["chi2"], 2 / 3)
        density = result["components"][0]["gaussian_likelihood"]
        self.assertAlmostEqual(density["log_normalization"], 2 * math.log(2 * math.pi) + math.log(3))

    def test_all_exact_prediction_errors_may_have_zero_covariance(self):
        data, predictions = fixture()
        for pred in predictions["predictions"].values():
            pred["uncertainty"] = 0
        predictions["covariance_groups"][0]["matrix"] = [[0, 0], [0, 0]]
        result = score(data, predictions)
        self.assertAlmostEqual(result["summary"]["chi2"], 2)

    def test_zero_variance_coordinate_can_coexist_with_correlated_others(self):
        validate_prediction_psd([[0, 0, 0], [0, 1, 1], [0, 1, 1]])

    def test_zero_variance_forbids_even_tiny_nonzero_cross_covariance(self):
        with self.assertRaisesRegex(ValidationError, "zero cross-covariance"):
            validate_prediction_psd([[0, 1e-200], [1e-200, 1]])

    def test_pairwise_bounds_do_not_hide_negative_eigenvalue(self):
        # Every off-diagonal correlation is within [-1, 1], but the full
        # correlation matrix has a negative eigenvalue.
        with self.assertRaisesRegex(ValidationError, "positive semidefinite"):
            validate_prediction_psd([[1, .5, .5], [.5, 1, -.9], [.5, -.9, 1]])

    def test_negative_and_excessive_correlations_are_rejected(self):
        for matrix in ([[-1, 0], [0, 1]], [[1, 1.000001], [1.000001, 1]],
                       [[1, -1.000001], [-1.000001, 1]]):
            with self.subTest(matrix=matrix), self.assertRaises(ValidationError):
                validate_prediction_psd(matrix)

    def test_rank_one_score_is_invariant_under_large_unit_rescaling(self):
        for scales in ((1, 1, 1), (1e-100, 1, 1e100), (1e100, 1e-100, 1)):
            with self.subTest(scales=scales):
                data, predictions = fixture(scales)
                result = score(data, predictions)
                self.assertAlmostEqual(result["summary"]["chi2"], 3 / 4)
                self.assertAlmostEqual(result["components"][0]["gaussian_likelihood"]["log_normalization"],
                                       3 * math.log(2 * math.pi) + math.log(4), places=12)

    def test_scaled_indefinite_prediction_covariance_stays_rejected(self):
        scales = (1e-100, 1, 1e100)
        correlation = [[1, .5, .5], [.5, 1, -.9], [.5, -.9, 1]]
        matrix = [[correlation[i][j] * scales[i] * scales[j] for j in range(3)] for i in range(3)]
        with self.assertRaisesRegex(ValidationError, "positive semidefinite"):
            validate_prediction_psd(matrix)

    def test_small_entries_cannot_hide_collective_negative_mode(self):
        size = 11
        tolerance = 64 * math.ulp(1.0) * size
        coupling = math.sqrt(1 - .1 * tolerance)
        signs = [1] * 5 + [-1] * 5
        matrix = [[1] + [coupling] * 10]
        for i in range(10):
            row = [coupling] + [coupling ** 2 + tolerance * (i == j) - .9 * tolerance * signs[i] * signs[j]
                                for j in range(10)]
            row[i + 1] = 1
            matrix.append(row)
        # The null-sum sign mode has eigenvalue approximately -8*tolerance,
        # although every entry in the terminal Schur block is below tolerance.
        with self.assertRaisesRegex(ValidationError, "positive semidefinite"):
            validate_prediction_psd(matrix)

    def test_tiny_positive_rank_one_schur_block_is_still_valid(self):
        size = 11
        tolerance = 64 * math.ulp(1.0) * size
        coupling = math.sqrt(1 - .1 * tolerance)
        signs = [1] * 5 + [-1] * 5
        matrix = [[1] + [coupling] * 10]
        for i in range(10):
            row = [coupling] + [coupling ** 2 + .1 * tolerance * signs[i] * signs[j] for j in range(10)]
            row[i + 1] = 1
            matrix.append(row)
        validate_prediction_psd(matrix)

    def test_near_symmetry_uses_same_lower_triangle_as_scoring(self):
        data, predictions = fixture((1, 1, 1))
        predictions["covariance_groups"][0]["matrix"] = [
            [1 if i == j else -.5 + (2e-11 if i < j else -2e-11) for j in range(3)] for i in range(3)]
        # The symmetric average is PSD, but the lower triangle actually used by
        # scoring represents a negative eigenvalue substantially beyond tolerance.
        with self.assertRaisesRegex(ValidationError, "positive semidefinite"):
            score(data, predictions)

    def test_measurement_covariance_remains_strictly_positive_definite(self):
        data, predictions = fixture()
        data["covariance_groups"][0]["matrix"] = [[1, 1], [1, 1]]
        with self.assertRaisesRegex(ValidationError, "positive definite"):
            score(data, predictions)


if __name__ == "__main__":
    unittest.main()
