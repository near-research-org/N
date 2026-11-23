"""Lossy Lean renderings stay targets even when their source receipt reports success."""
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from kernel import Rejected, check_theorem
from n import World

spec = importlib.util.spec_from_file_location('import_lean_projection', HERE / 'tactics' / 'import_lean.py')
projection = importlib.util.module_from_spec(spec)
spec.loader.exec_module(projection)


class Projection(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.directory = Path(self.temp.name)
        self.package = self.directory / 'package'
        self.package.mkdir()
        self.native = self.directory / 'native'
        (self.native / 'lib').mkdir(parents=True)
        shutil.copyfile(HERE / 'lib' / 'logic.n', self.native / 'lib' / 'logic.n')
        self.manifest = {'name': 'example', 'package_sha256': 'a' * 64}
        self.fields = {'format': 'lean-kernel-environment-v1', 'roots': [1]}
        self.tables = {
            'names': {
                0: {'constructor': 'Lean.Name.anonymous', 'arguments': {}},
                1: {'constructor': 'Lean.Name.str', 'arguments': {'parent': {'ref': 'names/0'}, 'segment': 'demo'}},
                2: {'constructor': 'Lean.Name.str', 'arguments': {'parent': {'ref': 'names/0'}, 'segment': 'True'}},
            },
            'expressions': {
                0: {'constructor': 'Lean.Expr.const', 'arguments': {'name': {'ref': 'names/2'}, 'levels': []}},
                1: {'constructor': 'Lean.Expr.lit', 'arguments': {'literalKind': 0, 'value': 0}},
            },
            'declarations': {
                0: {'constructor': 'Lean.ConstantInfo.thmInfo', 'arguments': {
                    'payload': {'name': {'ref': 'names/1'}, 'type': {'ref': 'expressions/0'}}}},
            },
        }

    def tearDown(self):
        self.temp.cleanup()

    def successful_receipt(self):
        return {'format': 'n1.receipt.v1', 'complete': True, 'failures': [],
                'verification': 'source-audit-and-fresh-kernel', 'checks': {'source': True, 'replay': True},
                'package': {'package_sha256': self.manifest['package_sha256']}}

    def render(self, receipt=None):
        (self.package / 'manifest.json').write_text(json.dumps(self.manifest))
        records = [{'kind': 'field', 'name': name, 'value': value} for name, value in self.fields.items()]
        for name, table in self.tables.items():
            records.append({'kind': 'table', 'name': name})
            records.extend({'kind': 'node', 'index': index, 'value': value} for index, value in table.items())
        (self.package / 'terms.n').write_text('\n'.join(json.dumps(record) for record in records) + '\n')
        if receipt is not None:
            (self.package / 'checks').mkdir(exist_ok=True)
            (self.package / 'checks' / 'receipt.json').write_text(json.dumps(receipt))
        with patch.object(projection, 'HERE', str(self.native)), contextlib.redirect_stdout(io.StringIO()):
            projection.main(str(self.package), 'projected')
        return (self.native / 'lib' / 'projected.n').read_text()

    def test_successful_source_receipt_makes_an_import_rule(self):
        text = self.render(self.successful_receipt())
        self.assertIn('receipt reports successful full-package source audit', text)
        self.assertIn('does not validate the package, receipt or execution', text)
        self.assertIn("Named facts (layer import)", text)
        self.assertIn(self.manifest['package_sha256'], text)
        self.assertIn('\nrule import.demo (import)', text)
        world = World(lib=self.native / 'lib', roots=[], quiet=True)
        world.load('projected')
        self.assertIn('import.demo', world.rules)
        self.assertEqual(world.rules['import.demo'].layer, 'import')
        statement = world.rules['import.demo'].concl
        uses = check_theorem('valid_use', [], statement, [('1', 'import.demo', {}, [])], world.rules)
        self.assertIn('import.demo', uses)

    def test_missing_or_failed_receipts_are_not_reported_successful(self):
        self.assertIn('no receipt supplied', self.render())
        for key, value in [('complete', False), ('failures', ['failed']),
                           ('checks', {'source': True, 'replay': False}),
                           ('checks', {'source': 1}), ('package', {'package_sha256': 'b' * 64})]:
            receipt = self.successful_receipt()
            receipt[key] = value
            with self.subTest(key=key, value=value):
                text = self.render(receipt)
                self.assertIn('does not report complete successful full-package checking', text)
                self.assertNotIn('receipt reports successful', text)
                self.assertNotIn('\nrule ', text)

    def test_definition_body_is_also_an_import_rule(self):
        self.tables['declarations'][0]['constructor'] = 'Lean.ConstantInfo.defnInfo'
        self.tables['declarations'][0]['arguments']['payload']['value'] = {'ref': 'expressions/1'}
        text = self.render(self.successful_receipt())
        self.assertIn('rule import.demo.def (import):', text)
        world = World(lib=self.native / 'lib', roots=[], quiet=True)
        world.load('projected')
        self.assertTrue({'import.demo', 'import.demo.def'} <= set(world.rules))

    def test_sanitized_target_collisions_fail_before_writing(self):
        self.tables['names'][1]['arguments']['segment'] = 'α'
        self.tables['names'][3] = {'constructor': 'Lean.Name.str',
                                  'arguments': {'parent': {'ref': 'names/0'}, 'segment': 'β'}}
        self.tables['declarations'][1] = {'constructor': 'Lean.ConstantInfo.thmInfo', 'arguments': {
            'payload': {'name': {'ref': 'names/3'}, 'type': {'ref': 'expressions/0'}}}}
        self.fields['roots'] = [1, 3]
        with self.assertRaisesRegex(ValueError, 'target name collision'):
            self.render()
        self.assertFalse((self.native / 'lib' / 'projected.n').exists())

    def test_provenance_cannot_inject_a_rule_through_comments(self):
        self.manifest['name'] = 'example\nrule injected (logic): |- imp(A, A)'
        self.fields['format'] = 'format\nrule injected2 (logic): |- imp(A, A)'
        text = self.render()
        self.assertNotIn('\nrule ', text)
        world = World(lib=self.native / 'lib', roots=[], quiet=True)
        world.load('projected')
        self.assertEqual(set(world.targets), {'import.demo'})
        self.assertNotIn('injected', world.rules)


if __name__ == '__main__':
    unittest.main()
