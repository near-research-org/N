"""The shipped app uses the same library and refuses ambiguous or altered modules."""
import json
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import build
from library import Library, snapshot

HERE = Path(__file__).resolve().parent


class Distribution(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.directory = Path(cls.temp.name)
        cls.app = cls.directory / 'n.pyz'
        build(cls.app)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def run_app(self, *args, app=None, roots=()):
        env = {**os.environ, 'N1_PATH': os.pathsep.join(map(str, roots))}
        return subprocess.run([sys.executable, str(app or self.app), *args], env=env,
                              text=True, capture_output=True, timeout=30)

    def source_package(self, directory, text=None, title='Example source'):
        text = text or 'module cited\nuses logic\nmark known\ntarget cited.claim: |- known(A)\n'
        Path(directory, 'cited.n').write_text(text)
        manifest = {'format': 'n1.source.v1', 'name': 'cited', 'status': 'source-only',
                    'modules': {'cited.n': hashlib.sha256(text.encode()).hexdigest()},
                    'provenance': [{'url': 'https://example.org/paper', 'title': title,
                                    'authors': ['Example Author'], 'version': 'v1'}],
                    'declarations': [{'module': 'cited', 'name': 'cited.claim',
                                      'status': 'source-theorem', 'source': 0,
                                      'locator': 'Theorem 1', 'meaning': 'The paper reports this statement.'}],
                    'dictionary': {'known': 'The property described in Theorem 1.'}}
        encoded = json.dumps(manifest, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode()
        manifest['source_sha256'] = hashlib.sha256(encoded).hexdigest()
        manifest['version'] = 'sha256:' + manifest['source_sha256']
        Path(directory, 'source.json').write_text(json.dumps(manifest))
        return manifest

    def test_deterministic_build_and_library_version(self):
        other = self.directory / 'same.pyz'
        build(other)
        self.assertEqual(self.app.read_bytes(), other.read_bytes())
        result = self.run_app('version')
        self.assertEqual(result.returncode, 0, result.stderr)
        record = json.loads(result.stdout)
        expected = Library(HERE / 'lib', roots=[]).describe()
        self.assertEqual(record['version'], expected['version'])
        self.assertEqual(record['modules'], expected['modules'])
        self.assertTrue(record['bundled'])
        self.assertNotEqual(snapshot({'a': b'one'})['version'], snapshot({'a': b'two'})['version'])

    def test_native_check_and_import_status_are_preserved(self):
        source = self.run_app('check', 'placement', 'import_halting', app=HERE / 'n.py')
        bundled = self.run_app('check', 'placement', 'import_halting')
        self.assertEqual(source.returncode, 0, source.stderr)
        self.assertEqual(bundled.returncode, 0, bundled.stderr)
        self.assertEqual(source.stdout, bundled.stdout)

    def test_external_module_can_use_standard_library(self):
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, 'user.n').write_text(
                'module user\nuses logic\ntheorem user.id: |- imp(A, A)\n'
                'proof\n  1: id {A := A}\nqed\n')
            result = self.run_app('check', 'user', roots=[directory])
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn('user.id', result.stdout)

    def test_duplicates_and_traversal_are_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, 'logic.n').write_text('module logic\n')
            result = self.run_app('check', 'logic', roots=[directory])
            self.assertEqual(result.returncode, 1)
            self.assertIn('ambiguous module', result.stdout)
        for name in ('../logic', '/logic', 'a\\logic', '..'):
            result = self.run_app('check', name)
            self.assertEqual(result.returncode, 1)
            self.assertIn('invalid module name', result.stdout)

    def test_modified_bundled_library_is_refused(self):
        corrupt = self.directory / 'corrupt.pyz'
        with zipfile.ZipFile(self.app) as source, zipfile.ZipFile(corrupt, 'w') as target:
            for entry in source.infolist():
                data = source.read(entry.filename)
                if entry.filename == 'lib/logic.n':
                    data += b'\n-- altered\n'
                target.writestr(entry, data)
        result = self.run_app('check', 'logic', app=corrupt)
        self.assertEqual(result.returncode, 1)
        self.assertIn('differs from its snapshot', result.stdout)

    def test_play_does_not_write_into_bundle(self):
        result = self.run_app('play', '2')
        self.assertEqual(result.returncode, 1)
        self.assertIn('--no-write', result.stdout)
        result = self.run_app('play', '2', '--no-write')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('every frame checked', result.stdout)

    def test_source_metadata_survives_packaging_without_proof_status(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = self.source_package(directory)
            app = self.directory / 'sources.pyz'
            build(app, source_packages=[directory])
            result = self.run_app('sources', 'cited.claim', app=app)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            record = json.loads(result.stdout)[0]
            for key, value in manifest.items():
                self.assertEqual(record[key], value)
            self.assertFalse(record['kernel_verified'])
            self.assertFalse(record['meaning_verified'])
            result = self.run_app('show', 'cited.claim', app=app)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn('target: stated, not proved', result.stdout)
            self.assertIn('https://example.org/paper', result.stdout)
            before = json.loads(self.run_app('version', app=app).stdout)['version']
            self.source_package(directory, title='Changed citation')
            build(app, source_packages=[directory])
            after = json.loads(self.run_app('version', app=app).stdout)['version']
            self.assertNotEqual(before, after)

    def test_source_package_rejects_proofs_and_changed_metadata(self):
        with tempfile.TemporaryDirectory() as directory:
            self.source_package(directory, text='module cited\nuses logic\nmark known\n'
                                'rule cited.claim (logic): |- known(A)\n')
            with self.assertRaisesRegex(ValueError, 'must be targets'):
                build(self.directory / 'bad-sources.pyz', source_packages=[directory])
            manifest = self.source_package(directory)
            manifest['provenance'][0]['title'] = 'Altered without resealing'
            Path(directory, 'source.json').write_text(json.dumps(manifest))
            with self.assertRaisesRegex(ValueError, 'version digest mismatch'):
                build(self.directory / 'bad-sources.pyz', source_packages=[directory])

    def test_external_source_manifest_covers_exactly_its_own_directory(self):
        with tempfile.TemporaryDirectory() as directory, tempfile.TemporaryDirectory() as earlier:
            self.source_package(directory)
            unlisted = Path(directory, 'unlisted.n')
            unlisted.write_text('module unlisted\nuses logic\nrule assumed (logic): |- imp(A, A)\n')
            result = self.run_app('check', 'unlisted', roots=[directory])
            self.assertEqual(result.returncode, 1)
            self.assertIn('source package has unlisted modules', result.stdout)
            unlisted.unlink()
            Path(directory, 'cited.n').rename(Path(earlier, 'cited.n'))
            result = self.run_app('sources', 'cited', roots=[earlier, directory])
            self.assertEqual(result.returncode, 1)
            self.assertIn('source module digest mismatch', result.stdout)

    def test_target_name_cannot_be_overwritten_or_reused_as_a_rule(self):
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, 'first.n').write_text('module first\nuses logic\ntarget shared: |- imp(A, A)\n')
            for declaration in ('target shared: |- imp(A, A)',
                                'rule shared (library): |- imp(A, A)',
                                'theorem shared: |- imp(A, A)\nproof\n  1: id {A := A}\nqed'):
                with self.subTest(declaration=declaration.split()[0]):
                    Path(directory, 'second.n').write_text('module second\nuses logic\n' + declaration + '\n')
                    result = self.run_app('check', 'first', 'second', roots=[directory])
                    self.assertEqual(result.returncode, 1)
                    self.assertIn('shared is already defined', result.stdout)


if __name__ == '__main__':
    unittest.main()
