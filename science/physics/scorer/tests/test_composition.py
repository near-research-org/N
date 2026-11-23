"""Likelihood composition must use disjoint data and the Gaussian normalization."""
from copy import deepcopy
import math
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from composition import compose_statistics, compare_compositions, fingerprint, observation_fingerprint, covariance_fingerprint
from scoring import score, ValidationError
from test_cli import catalogue, prediction, source
from test_likelihoods import receipt
from likelihoods import compare_likelihoods


def policy(data, evaluation):
    return {'schema_version': 1, 'id': 'synthetic-policy',
            'likelihood_contract_sha256': fingerprint(evaluation['comparison_contract']),
            'likelihood_areas': {r['name']: 'cosmology' for r in evaluation['likelihoods']},
            'measurement_covariance_sha256': covariance_fingerprint(data,[e['id'] for e in data['entries']]),
            'independent_scalar_entries': [{'id': e['id'], 'observation_sha256': observation_fingerprint(e),
                                           'basis': 'Independent synthetic fixture'} for e in data['entries']],
            'assumptions': ['Synthetic data factorization for a numerical test only.']}


class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.data, self.likelihood = catalogue(), receipt(10)
        self.policy = policy(self.data, self.likelihood)

    def compose(self, predictions, likelihood=None, policy_override=None):
        return compose_statistics(self.data, score(self.data, predictions), likelihood or self.likelihood,
                                  self.policy if policy_override is None else policy_override)

    def test_area_and_total_combine_normalized_scalar_and_native_likelihood(self):
        result = self.compose({'fixture.mass': prediction(14)})
        expected_gaussian = 4 + math.log(2 * math.pi * 4)
        self.assertEqual(result['status'], 'composed')
        self.assertAlmostEqual(result['areas']['particles']['minus2_loglike'], expected_gaussian)
        self.assertEqual(result['areas']['cosmology']['minus2_loglike'], 10)
        self.assertAlmostEqual(result['total_minus2_loglike'], 10 + expected_gaussian)
        self.assertEqual(result['included_scalar_entries'], 1)

    def test_larger_model_error_cannot_hide_density_normalization(self):
        a = self.compose({'fixture.mass': prediction(10)})
        b = self.compose({'fixture.mass': prediction(10, math.sqrt(12))})
        delta = compare_compositions(a, b, compare_likelihoods(self.likelihood, self.likelihood))
        self.assertEqual(delta['status'], 'matched')
        self.assertAlmostEqual(delta['delta_minus2_loglike'], math.log(4))

    def test_normalization_uses_full_covariance_determinant(self):
        a = self.data['entries'][0]
        b = deepcopy(a)
        b.update(id='fixture.second', uncertainty=3)
        self.data['entries'].append(b)
        self.data['covariance_groups'] = [{'id': 'pair', 'ids': ['fixture.mass','fixture.second'],
            'matrix': [[4,2],[2,9]], 'source': source()}]
        scored = score(self.data, {e['id']: prediction(10) for e in self.data['entries']})
        result = compose_statistics(self.data, scored, self.likelihood, policy(self.data,self.likelihood))
        expected = 10 + 2 * math.log(2 * math.pi) + math.log(32)
        self.assertAlmostEqual(result['total_minus2_loglike'], expected)
        self.assertEqual(result['included_scalar_entries'],2)

    def test_unreviewed_scalar_is_not_added_and_has_reason(self):
        self.policy['independent_scalar_entries'] = []
        result = self.compose({'fixture.mass': prediction(14)})
        self.assertEqual(result['total_minus2_loglike'],10)
        self.assertEqual(result['included_scalar_entries'],0)
        self.assertEqual(result['excluded_scalar_components'][0]['id'],'fixture.mass')

    def test_asymmetric_pulls_do_not_claim_normalized_gaussian_likelihood(self):
        self.data['entries'][0]['uncertainty'] = {'minus':1, 'plus':2}
        self.policy = policy(self.data,self.likelihood)
        result = self.compose({'fixture.mass': prediction(14)})
        self.assertEqual(result['total_minus2_loglike'],10)
        self.assertIn('symmetric Gaussian',result['excluded_scalar_components'][0]['reason'])

    def test_different_scalar_coverage_prevents_total_delta(self):
        a = self.compose({'fixture.mass': prediction(14)})
        b = self.compose({})
        result = compare_compositions(a,b,compare_likelihoods(self.likelihood,self.likelihood))
        self.assertEqual(result['status'],'unavailable')
        self.assertIsNone(result['delta_minus2_loglike'])

    def test_changed_observation_cannot_reuse_old_independence_policy(self):
        self.data['entries'][0]['value'] = 12
        with self.assertRaisesRegex(ValidationError,'fingerprint mismatch'):
            self.compose({'fixture.mass':prediction(14)})

    def test_changed_likelihood_settings_cannot_reuse_policy(self):
        other = receipt()
        other['comparison_contract']['components']['synthetic.joint']['settings']['cuts'] = [2,29]
        result = self.compose({'fixture.mass':prediction(14)},likelihood=other)
        self.assertEqual(result['status'],'unavailable')
        self.assertIsNone(result['total_minus2_loglike'])

    def test_missing_receipt_or_policy_is_not_zero_likelihood(self):
        scored=score(self.data,{})
        for evaluation, selection in ((None,self.policy),(self.likelihood,None)):
            with self.subTest(evaluation=bool(evaluation)):
                result=compose_statistics(self.data,scored,evaluation,selection)
                self.assertEqual(result['status'],'unavailable')
                self.assertIsNone(result['total_minus2_loglike'])

    def test_cross_area_covariance_is_in_total_without_arbitrary_area_allocation(self):
        b=deepcopy(self.data['entries'][0]);b.update(id='fixture.second',area='another')
        self.data['entries'].append(b)
        self.data['covariance_groups']=[{'id':'pair','ids':['fixture.mass','fixture.second'],
                                       'matrix':[[4,1],[1,4]],'source':source()}]
        scored=score(self.data,{e['id']:prediction(10) for e in self.data['entries']})
        result=compose_statistics(self.data,scored,self.likelihood,policy(self.data,self.likelihood))
        self.assertIsNone(result['areas']['particles']['minus2_loglike'])
        self.assertIsNone(result['areas']['another']['minus2_loglike'])
        self.assertAlmostEqual(result['total_minus2_loglike'],10+2*math.log(2*math.pi)+math.log(15))

    def test_group_name_matching_entry_id_cannot_hide_different_coverage(self):
        for name in ('x','y'):
            item=deepcopy(self.data['entries'][0]);item['id']=name;self.data['entries'].append(item)
        self.data['covariance_groups']=[{'id':'fixture.mass','ids':['x','y'],
                                        'matrix':[[4,1],[1,4]],'source':source()}]
        self.policy=policy(self.data,self.likelihood)
        a=self.compose({e['id']:prediction(10) for e in self.data['entries']})
        b=self.compose({'fixture.mass':prediction(10)})
        self.assertEqual(a['included_scalar_entries'],3)
        self.assertEqual(b['included_scalar_entries'],1)
        comparison=compare_compositions(a,b,compare_likelihoods(self.likelihood,self.likelihood))
        self.assertEqual(comparison['status'],'unavailable')
        self.assertIsNone(comparison['delta_minus2_loglike'])

    def test_changed_measurement_covariance_cannot_reuse_policy(self):
        b=deepcopy(self.data['entries'][0]);b['id']='second';self.data['entries'].append(b)
        self.data['covariance_groups']=[{'id':'pair','ids':['fixture.mass','second'],
                                        'matrix':[[4,1],[1,4]],'source':source()}]
        self.policy=policy(self.data,self.likelihood)
        self.data['covariance_groups'][0]['matrix']=[[4,2],[2,4]]
        with self.assertRaisesRegex(ValidationError,'measurement covariance fingerprint'):
            self.compose({e['id']:prediction(10) for e in self.data['entries']})

    def test_duplicate_composed_component_identity_is_rejected(self):
        result=self.compose({'fixture.mass':prediction(10)})
        result['components'].append(deepcopy(result['components'][0]))
        with self.assertRaisesRegex(ValidationError,'duplicate composed'):
            compare_compositions(result,result,compare_likelihoods(self.likelihood,self.likelihood))


if __name__ == '__main__':
    unittest.main()
