"""Controls against reporting missing or invalid numerical output as evidence."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from inventions.checker.benchmarks.derivations import evaluation_rows


class EvaluationRowsControls(unittest.TestCase):
    def test_audits_do_not_become_observation_rows(self):
        output = ("'Example.result' depends on axioms: [propext, Classical.choice]\n"
                  "'Example.exact' does not depend on any axioms\n"
                  '{"id":"first","value":1.5}\n{"id":"second","value":0}\n')
        self.assertEqual([row["id"] for row in evaluation_rows(output)], ["first", "second"])

    def test_no_numerical_output_is_failure(self):
        with self.assertRaises(ValueError):
            evaluation_rows("'Example.result' does not depend on any axioms\n")

    def test_nonfinite_statistics_are_failure(self):
        for value in ("NaN", "Infinity", "-Infinity", "1e999"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                evaluation_rows('{"statistics":{"value":' + value + '}}')

    def test_partial_or_unexpected_output_is_failure(self):
        for invalid in ('{"id":', '[{"id":"wrong-shape"}]', 'numerical solver failed'):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                evaluation_rows('{"id":"valid"}\n' + invalid)

    def test_duplicate_or_missing_ids_are_failure(self):
        for invalid in ('{"id":"valid"}', '{}', '{"id":3}', '{"id":""}'):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                evaluation_rows('{"id":"valid"}\n' + invalid)


if __name__ == "__main__":
    unittest.main()
