"""Adversarial point and opt-in real-data contract checks.

Run the integration cases with CHECKER_COSMOLOGY_INTEGRATION=1 using the locked
cosmology environment. They initialize the cached likelihoods without running
CAMB, downloading data, or using AWS.
"""
import copy
import importlib.util
import json
import math
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('cosmology_contract_review', HERE / 'run.py')
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


class PointResolutionReviewTests(unittest.TestCase):
    def setUp(self):
        self.info = {'params': {
            'H0': {'prior': {'min': 40, 'max': 100}, 'ref': 67.36},
            'zero': {'prior': {'min': -1, 'max': 1}, 'ref': 0},
            'mnu': {'value': 0.06},
        }}

    def test_override_only_sampled_values_and_keep_scalar_zero_reference(self):
        before = copy.deepcopy(self.info)
        self.assertEqual(driver.resolve_point(self.info, ['H0', 'zero'], {'H0': 70}),
                         {'H0': 70.0, 'zero': 0.0})
        self.assertEqual(before, self.info)

    def test_unknown_and_fixed_overrides_are_rejected(self):
        for name in ('unknown', 'mnu'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                driver.resolve_point(self.info, ['H0', 'zero'], {name: 1})

    def test_nonfinite_or_nonscalar_overrides_are_rejected(self):
        for value in (True, False, None, '70', [70], {'value': 70},
                      math.nan, math.inf, -math.inf):
            with self.subTest(value=value), self.assertRaises(ValueError):
                driver.resolve_point(self.info, ['H0', 'zero'], {'H0': value})

    def test_distribution_reference_requires_explicit_point(self):
        self.info['params']['H0']['ref'] = {'dist': 'norm', 'loc': 67.36, 'scale': 0.5}
        with self.assertRaises(ValueError):
            driver.resolve_point(self.info, ['H0', 'zero'], {})
        self.assertEqual(driver.resolve_point(self.info, ['H0', 'zero'], {'H0': 70})['H0'], 70)

    def test_bad_scalar_reference_is_not_a_fallback(self):
        for value in (None, True, '67.36', math.nan, math.inf):
            with self.subTest(value=value):
                self.info['params']['H0']['ref'] = value
                with self.assertRaises(ValueError):
                    driver.resolve_point(self.info, ['H0', 'zero'], {})

    def test_missing_reference_is_not_guessed_from_prior(self):
        self.info['params']['H0'].pop('ref')
        with self.assertRaises(ValueError):
            driver.resolve_point(self.info, ['H0', 'zero'], {})


@unittest.skipUnless(os.environ.get('CHECKER_COSMOLOGY_INTEGRATION') == '1',
                     'set CHECKER_COSMOLOGY_INTEGRATION=1 for cached real-data checks')
class RealLikelihoodContractReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from cobaya.model import get_model
        from cobaya.yaml import yaml_load_file

        cls.packages = HERE.parent / 'work' / 'cosmology-packages'
        cls.manifest_path = HERE / 'data-manifest.json'
        cls.data_record = driver.manifest(cls.packages, cls.manifest_path)
        cls.info = yaml_load_file(str(HERE / 'lcdm.yaml'))
        cls.info['packages_path'] = str(cls.packages)
        cls.info['debug'] = False
        cls.model = get_model(copy.deepcopy(cls.info))
        cls.addClassCleanup(cls.model.close)
        cls.baseline = driver.build_comparison_contract(
            cls.model, cls.packages, cls.manifest_path, cls.data_record)

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(dir=HERE.parent / 'work')
        self.addCleanup(self.temporary.cleanup)
        self.scratch = Path(self.temporary.name)

    def contract_for(self, change):
        from cobaya.model import get_model

        info = copy.deepcopy(self.info)
        change(info)
        model = get_model(info)
        try:
            return driver.build_comparison_contract(
                model, self.packages, self.manifest_path, self.data_record)
        finally:
            model.close()

    def test_baseline_records_exact_scientific_files_and_loglike_names(self):
        self.assertEqual(self.baseline['schema_version'], 1)
        self.assertEqual(self.baseline['data_sha256'], self.data_record['sha256'])
        self.assertEqual(set(self.baseline['components']), set(self.model.likelihood))
        counts = {
            'planck_2018_lowl.TT': 5,
            'planck_2018_lowl.EE': 1,
            'planck_2018_highl_plik.TTTEEE_lite_native': 6,
            'planck_2018_lensing.native': 23,
            'bao.desi_dr2.desi_bao_all': 2,
            'sn.pantheonplus': 3,
        }
        verified = {item['path'] for item in json.loads(self.manifest_path.read_text())['files']}
        observed = set()
        for name, count in counts.items():
            component = self.baseline['components'][name]
            files = component['settings']['resolved_data_files']
            self.assertEqual(len(files), count, name)
            self.assertTrue(set(files) <= verified, name)
            observed.update(files)
            self.assertRegex(component['implementation_sha256'], r'^[0-9a-f]{64}$')
        self.assertEqual(len(observed), 40)

    def test_scientific_cut_changes_contract(self):
        name = 'planck_2018_highl_plik.TTTEEE_lite_native'
        variant = self.contract_for(lambda info: info['likelihood'].update({
            name: {'dataset_params': {'use_cl': 'tt te ee', 'bins_for_L_range': [100, 2000]}}
        }))
        self.assertNotEqual(self.baseline['components'][name]['settings'],
                            variant['components'][name]['settings'])

    def test_diagnostic_speed_does_not_change_contract(self):
        variant = self.contract_for(lambda info: info['likelihood'].update({
            'bao.desi_dr2.desi_bao_all': {'speed': 10}
        }))
        self.assertEqual(self.baseline, variant)

    def test_theory_backend_options_do_not_define_likelihood_identity(self):
        variant = self.contract_for(lambda info: info['theory']['camb']['extra_args'].update({
            'AccuracyBoost': 1.1
        }))
        self.assertEqual(self.baseline, variant)

    def test_absolute_magnitude_marginalization_changes_contract(self):
        def change(info):
            info['likelihood']['sn.pantheonplus'] = {'use_abs_mag': True}
            info['params']['Mb'] = -19.3

        variant = self.contract_for(change)
        self.assertNotEqual(self.baseline['components']['sn.pantheonplus']['settings'],
                            variant['components']['sn.pantheonplus']['settings'])

    def test_absolute_covariance_outside_verified_manifest_is_rejected(self):
        outside = self.scratch / 'same-covariance.txt'
        shutil.copyfile(self.packages / 'data/bao_data/desi_bao_dr2/desi_gaussian_bao_ALL_GCcomb_cov.txt', outside)
        with self.assertRaises(driver.ContractUnavailable):
            self.contract_for(lambda info: info['likelihood'].update({
                'bao.desi_dr2.desi_bao_all': {'cov_file': str(outside)}
            }))

    def test_dataset_nested_data_override_outside_manifest_is_rejected(self):
        outside = self.scratch / 'same-supernova-data.dat'
        shutil.copyfile(self.packages / 'data/sn_data/PantheonPlus/Pantheon+SH0ES.dat', outside)
        with self.assertRaises(driver.ContractUnavailable):
            self.contract_for(lambda info: info['likelihood'].update({
                'sn.pantheonplus': {'dataset_params': {'data_file': str(outside)}}
            }))

    def test_symlink_inside_packages_cannot_cover_outside_data(self):
        outside = self.scratch / 'same-covariance.txt'
        shutil.copyfile(self.packages / 'data/bao_data/desi_bao_dr2/desi_gaussian_bao_ALL_GCcomb_cov.txt', outside)
        with tempfile.TemporaryDirectory(dir=self.packages) as directory:
            linked = Path(directory) / 'covariance.txt'
            linked.symlink_to(outside)
            with self.assertRaises(driver.ContractUnavailable):
                self.contract_for(lambda info: info['likelihood'].update({
                    'bao.desi_dr2.desi_bao_all': {'cov_file': str(linked)}
                }))

    def test_external_callable_does_not_get_builtin_identity(self):
        from cobaya.model import get_model

        model = get_model({'params': {'x': {'prior': {'min': -1, 'max': 1}, 'ref': 0}},
                           'likelihood': {'custom': {'external': lambda x: -x * x}}})
        try:
            with self.assertRaises(driver.ContractUnavailable):
                driver.build_comparison_contract(
                    model, self.packages, self.manifest_path, self.data_record)
        finally:
            model.close()

    def plik_dataset_with_verified_manifest(self, directory, suffix):
        """Create an otherwise covered dataset using absolute verified data paths."""
        source = self.packages / 'data/planck_2018_pliklite_native/plik_lite_v22.dataset'
        content = source.read_text()
        for filename in ('cl_cmb_plik_v22.dat', 'blmin.dat', 'blmax.dat',
                         'bweight.dat', 'c_matrix_plik_v22.dat'):
            content = content.replace(filename, str(source.parent / filename))
        dataset = Path(directory) / 'review.dataset'
        dataset.write_text(content + '\n' + suffix + '\n')
        value = json.loads(self.manifest_path.read_text())
        value['files'].append({'path': dataset.relative_to(self.packages).as_posix(),
                               'bytes': dataset.stat().st_size,
                               'sha256': driver.digest(dataset)})
        manifest = self.scratch / 'extended-manifest.json'
        manifest.write_text(json.dumps(value))
        return dataset, manifest

    def test_ini_environment_reparse_cannot_claim_actual_initial_settings(self):
        from cobaya.model import get_model

        with tempfile.TemporaryDirectory(dir=self.packages) as directory:
            dataset, manifest = self.plik_dataset_with_verified_manifest(
                directory, 'calibration_param = $(CHECKER_CONTRACT_TEST_VALUE)')
            record = driver.manifest(self.packages, manifest)
            info = copy.deepcopy(self.info)
            info['likelihood']['planck_2018_highl_plik.TTTEEE_lite_native'] = {
                'dataset_file': str(dataset)}
            with patch.dict(os.environ, {'CHECKER_CONTRACT_TEST_VALUE': 'A_planck'}):
                model = get_model(info)
                try:
                    os.environ['CHECKER_CONTRACT_TEST_VALUE'] = 'changed-after-initialization'
                    with self.assertRaises(driver.ContractUnavailable):
                        driver.build_comparison_contract(model, self.packages, manifest, record)
                finally:
                    model.close()

    def test_verified_dataset_cannot_include_unverified_external_file(self):
        from cobaya.model import get_model

        outside = self.scratch / 'outside.ini'
        outside.write_text('review_unused = external\n')
        with tempfile.TemporaryDirectory(dir=self.packages) as directory:
            dataset, manifest = self.plik_dataset_with_verified_manifest(
                directory, f'INCLUDE({outside})')
            record = driver.manifest(self.packages, manifest)
            info = copy.deepcopy(self.info)
            info['likelihood']['planck_2018_highl_plik.TTTEEE_lite_native'] = {
                'dataset_file': str(dataset)}
            model = get_model(info)
            try:
                with self.assertRaises(driver.ContractUnavailable):
                    driver.build_comparison_contract(model, self.packages, manifest, record)
            finally:
                model.close()


if __name__ == '__main__':
    unittest.main()
