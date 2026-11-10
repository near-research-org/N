"""External evaluations cannot silently become a comparison of different data."""
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from likelihoods import compare_likelihoods, validate_result
from scoring import ValidationError


def receipt(value=10):
    return {'schema_version': 1, 'status': 'evaluated',
            'likelihoods': [{'name': 'synthetic.joint', 'loglike': -value / 2, 'minus2_loglike': value}],
            'joint_minus2_loglike': value, 'data': {'sha256': 'a' * 64},
            'comparison_contract': {'schema_version': 1, 'data_sha256': 'a' * 64,
                'components': {'synthetic.joint': {'settings': {'use_abs_mag': False, 'cuts': [2, 30]},
                                                   'implementation_sha256': 'b' * 64}},
                'runtime_versions': {'cobaya': 'fixture', 'numpy': 'fixture', 'scipy': 'fixture'}}}


class MatchedLikelihoodTests(unittest.TestCase):
    def test_fixed_point_delta_excludes_priors(self):
        a, b = receipt(10), receipt(16)
        a['logpriors'], b['logpriors'] = [1], [-10000]
        b['point'] = {'H0': 70}
        result = compare_likelihoods(a, b)
        self.assertEqual(result['status'], 'matched')
        self.assertEqual(result['delta_joint_minus2_loglike'], 6)
        self.assertEqual(result['components'][0]['delta_minus2_loglike'], 6)

    def test_mismatched_provenance_never_gets_delta(self):
        for field in ('data', 'implementation', 'settings', 'runtime'):
            with self.subTest(field=field):
                a, b = receipt(), receipt(11)
                c = b['comparison_contract']
                if field == 'data':
                    c['data_sha256'] = b['data']['sha256'] = 'c' * 64
                elif field == 'implementation':
                    c['components']['synthetic.joint']['implementation_sha256'] = 'c' * 64
                elif field == 'settings':
                    c['components']['synthetic.joint']['settings']['cuts'] = [2, 29]
                else:
                    c['runtime_versions']['scipy'] = 'other'
                result = compare_likelihoods(a, b)
                self.assertEqual(result['status'], 'unavailable')
                self.assertIsNone(result['delta_joint_minus2_loglike'])
                self.assertTrue(result['reasons'])

    def test_missing_component_is_explicit_gap_not_subset_comparison(self):
        a, b = receipt(), receipt()
        b['likelihoods'][0]['name'] = 'other.joint'
        b['comparison_contract']['components']['other.joint'] = b['comparison_contract']['components'].pop('synthetic.joint')
        result = compare_likelihoods(a, b)
        self.assertEqual(len(result['components']), 2)
        self.assertIsNone(result['delta_joint_minus2_loglike'])
        self.assertEqual(result['components'][1]['theory_status'], 'open')

    def test_legacy_receipt_visible_but_not_matched(self):
        a = receipt()
        del a['comparison_contract']
        self.assertIs(validate_result(a), a)
        self.assertEqual(compare_likelihoods(a, receipt())['status'], 'unavailable')

    def test_no_theory_evaluation_is_visible_gap(self):
        result = compare_likelihoods(receipt(), None)
        self.assertEqual(result['components'][0]['theory_status'], 'open')
        self.assertIsNone(result['delta_joint_minus2_loglike'])

    def test_contract_must_cover_exactly_the_evaluated_components(self):
        result = receipt()
        result['comparison_contract']['components'] = {}
        with self.assertRaisesRegex(ValidationError, 'components differ'):
            validate_result(result)

    def test_contract_must_agree_with_verified_data_receipt(self):
        result = receipt()
        result['data']['sha256'] = 'c' * 64
        with self.assertRaisesRegex(ValidationError, 'hash disagrees'):
            validate_result(result)

    def test_malformed_data_metadata_rejected(self):
        result = receipt()
        result['data'] = None
        with self.assertRaises(ValidationError):
            validate_result(result)

    def test_contradictory_runtime_metadata_is_rejected(self):
        result = receipt()
        result['versions'] = {'cobaya': 'contradictory'}
        with self.assertRaisesRegex(ValidationError, 'versions contradict'):
            validate_result(result)

    def test_numeric_overflow_is_rejected(self):
        result = receipt()
        result['joint_minus2_loglike'] = 10 ** 1000
        with self.assertRaises(ValidationError):
            validate_result(result)
        result = receipt(1e308)
        result['likelihoods'].append({**result['likelihoods'][0], 'name': 'other'})
        with self.assertRaisesRegex(ValidationError, 'overflows'):
            validate_result(result)
        with self.assertRaisesRegex(ValidationError, 'difference overflows'):
            compare_likelihoods(receipt(-1e308), receipt(1e308))

    def test_reject_nonfinite_settings_and_incomplete_versions(self):
        for kind in ('settings', 'versions'):
            result = receipt()
            if kind == 'settings':
                result['comparison_contract']['components']['synthetic.joint']['settings']['cut'] = float('nan')
            else:
                del result['comparison_contract']['runtime_versions']['scipy']
            with self.subTest(kind=kind), self.assertRaises(ValidationError):
                validate_result(result)

    def test_failed_pilot_and_arithmetically_invalid_receipts_rejected(self):
        for change in ({'status': 'pilot_completed'}, {'joint_minus2_loglike': 12}, {'likelihoods': []}):
            with self.subTest(change=change), self.assertRaises(ValidationError):
                validate_result({**receipt(), **change})


if __name__ == '__main__':
    unittest.main()
