"""Driver failure receipts and cleanup, independent of the optional science stack."""
from contextlib import redirect_stderr, redirect_stdout
import copy
import importlib.util
import io
import json
from pathlib import Path
import tempfile
from types import ModuleType, SimpleNamespace
import unittest
from unittest.mock import Mock, patch

HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('cosmology_driver_failure_tests', HERE / 'run.py')
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


class DriverReceiptTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(dir=HERE.parent / 'work')
        self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name)
        self.config = self.directory / 'custom.yaml'
        self.config.write_text('# custom fixture\n')
        self.info = {'params': {'x': {'prior': {'min': -1, 'max': 1}, 'ref': 0},
                                'fixed': {'value': 3}}, 'likelihood': {'custom': {}}}
        self.posterior = SimpleNamespace(loglikes=[-2.0], logpriors=[0.0], derived=[4.0])
        self.model = SimpleNamespace(
            info=lambda: copy.deepcopy(self.info), likelihood={'custom': object()},
            parameterization=SimpleNamespace(sampled_params=lambda: {'x': 0},
                                             constant_params=lambda: {'fixed': 3},
                                             derived_params=lambda: {'chi2': 4}),
            logposterior=Mock(side_effect=lambda point: self.posterior), close=Mock())
        yaml_module = ModuleType('cobaya.yaml')
        yaml_module.yaml_load_file = lambda path: copy.deepcopy(self.info)
        model_module = ModuleType('cobaya.model')
        model_module.get_model = Mock(return_value=self.model)
        modules = {'cobaya': ModuleType('cobaya'), 'cobaya.yaml': yaml_module,
                   'cobaya.model': model_module}
        for context in [patch.dict('sys.modules', modules),
                        patch.object(driver, 'version', side_effect=lambda name: driver.PINS.get(name, '1.0')),
                        patch.object(driver, 'manifest', return_value={'sha256': 'a' * 64}),
                        patch.object(driver, 'build_comparison_contract', side_effect=driver.ContractUnavailable('Custom fixture'))]:
            context.start()
            self.addCleanup(context.stop)

    def run_driver(self, *arguments):
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            code = driver.main(['--config', str(self.config), '--output', str(self.directory / 'output'), *arguments])
        return code, json.loads((self.directory / 'output/result.json').read_text())

    def test_outside_prior_saves_failure_and_closes(self):
        self.posterior.logpriors = [-float('inf')]
        self.posterior.loglikes = []
        code, result = self.run_driver('--point', '{"x":2}')
        self.assertEqual(code, 2)
        self.assertEqual(result['status'], 'failed')
        self.assertIn('outside the prior', result['error'])
        self.assertNotIn('joint_minus2_loglike', result)
        self.model.close.assert_called_once()

    def test_empty_likelihood_is_not_success(self):
        self.posterior.loglikes = []
        code, result = self.run_driver()
        self.assertEqual(code, 2)
        self.assertIn('empty', result['error'])
        self.model.close.assert_called_once()

    def test_cancelling_loglikes_cannot_hide_component_overflow(self):
        self.model.likelihood = {'positive': object(), 'negative': object()}
        self.posterior.loglikes = [1e308, -1e308]
        code, result = self.run_driver()
        self.assertEqual(code, 2)
        self.assertIn('component likelihood statistic is nonfinite', result['error'])
        self.assertNotIn('joint_minus2_loglike', result)
        self.model.close.assert_called_once()

    def test_evaluation_exception_still_closes_model_and_saves_receipt(self):
        self.model.logposterior.side_effect = RuntimeError('reader failed')
        code, result = self.run_driver()
        self.assertEqual(code, 2)
        self.assertEqual(result['error'], 'RuntimeError: reader failed')
        self.model.close.assert_called_once()

    def test_invalid_json_saved_before_model_creation(self):
        for text in ('[]', '{"x":0,"x":1}', '{broken'):
            with self.subTest(text=text):
                code, result = self.run_driver('--point', text)
                self.assertEqual(code, 2)
                self.assertEqual(result['status'], 'failed')
        self.model.logposterior.assert_not_called()

    def test_invalid_overrides_saved_and_model_closed(self):
        code, result = self.run_driver('--point', '{"fixed":4}')
        self.assertEqual(code, 2)
        self.assertIn('sampled parameters only', result['error'])
        self.model.close.assert_called_once()
        self.model.logposterior.assert_not_called()

    def test_custom_config_has_generic_metadata_and_unavailable_contract(self):
        code, result = self.run_driver('--point', '{"x":0.5}', '--label', 'Candidate point')
        self.assertEqual(code, 0)
        self.assertEqual(result['point'], {'x': 0.5})
        self.assertEqual(result['label'], 'Candidate point')
        self.assertNotIn('Planck', result['conditioning'])
        self.assertFalse(any('Plik' in item for item in result['limitations']))
        self.assertIsNone(result['comparison_contract'])
        self.assertEqual(result['comparison_unavailable_reason'], 'Custom fixture')
        self.assertEqual(result['parameter_inventory']['sampled']['x']['prior'], {'min': -1, 'max': 1})
        self.assertEqual(result['parameter_inventory']['fixed']['fixed']['value'], 3)
        self.assertEqual(result['parameter_inventory']['derived']['chi2']['value'], 4)
        self.model.close.assert_called_once()

    def test_bad_cost_still_writes_finite_failed_receipt(self):
        code, result = self.run_driver('--compute-hourly-usd', 'nan')
        self.assertEqual(code, 2)
        self.assertEqual(result['compute_cost_estimate_usd'], 0)

    def test_missing_config_saves_failed_receipt(self):
        self.config.unlink()
        code, result = self.run_driver()
        self.assertEqual(code, 2)
        self.assertIn('FileNotFoundError', result['error'])


if __name__ == '__main__':
    unittest.main()
