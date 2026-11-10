import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('cosmology_driver', HERE / 'run.py')
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)


class ManifestTests(unittest.TestCase):
    def setUp(self):
        scratch = HERE.parent / 'work'
        scratch.mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(dir=scratch)
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name)
        self.packages = self.base / 'packages'
        versions = {'bao_data': 'v2.6', 'sn_data': 'v1.8',
                    'planck_2018_lowT_native': 'v1', 'planck_2018_lowE_native': 'v1',
                    'planck_2018_pliklite_native': 'v1', 'planck_supp_data_and_covmats': 'v2.1'}
        for name, version in versions.items():
            path = self.packages / 'data' / name / 'version.dat'
            path.parent.mkdir(parents=True)
            path.write_text(version)
        self.input = self.packages / 'data' / 'bao_data' / 'covariance.txt'
        self.input.write_text('1 0.5\n0.5 1\n')
        self.manifest = self.base / 'data-manifest.json'

    def test_record_then_verify_and_detect_data_tampering(self):
        original = driver.manifest(self.packages, self.manifest, record=True)
        self.assertEqual(original, driver.manifest(self.packages, self.manifest))
        self.input.write_text('1 0.0\n0.0 1\n')
        with self.assertRaisesRegex(ValueError, 'hash mismatch'):
            driver.manifest(self.packages, self.manifest)

    def test_release_change_refused_before_recording(self):
        (self.packages / 'data/sn_data/version.dat').write_text('v1.9')
        with self.assertRaisesRegex(ValueError, 'releases differ'):
            driver.manifest(self.packages, self.manifest, record=True)
        self.assertFalse(self.manifest.exists())

    def test_manifest_path_traversal_rejected(self):
        driver.manifest(self.packages, self.manifest, record=True)
        data = json.loads(self.manifest.read_text())
        data['files'][0]['path'] = '../outside'
        self.manifest.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, 'Unsafe'):
            driver.manifest(self.packages, self.manifest)

    def test_manifest_release_metadata_rejected(self):
        driver.manifest(self.packages, self.manifest, record=True)
        data = json.loads(self.manifest.read_text())
        data['releases']['bao_data']['tag'] = 'new'
        self.manifest.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, 'release metadata'):
            driver.manifest(self.packages, self.manifest)


if __name__ == '__main__':
    unittest.main()
