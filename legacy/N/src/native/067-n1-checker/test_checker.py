import copy
import json
import unittest
from pathlib import Path

from checker import Rejected, canonical, check, emit, parse


def record(record_name, kind, a, b, **proof):
    return dict(name=record_name, claim=dict(kind=kind, left=a, right=b), proof=proof)


class CheckerTests(unittest.TestCase):
    def test_nested_unordered_placement(self):
        a = '(((())()))'
        b = '((()(())))'
        self.assertEqual(canonical(parse(a)), canonical(parse(b)))
        rs = [record('order', 'placement', '((())())', '(()(()))', rule='shape')]
        self.assertFalse(check(dict(records=rs))[0]['holes'])

    def test_same_size_different_shape_rejected(self):
        rs = [record('wrong', 'placement', '(()())', '((()))', rule='shape')]
        with self.assertRaises(Rejected):
            check(dict(records=rs))

    def test_multiplicity_is_not_erased(self):
        self.assertNotEqual(canonical(parse('(()())')), canonical(parse('(())')))

    def test_malformed_brackets_rejected(self):
        for text in ['', '(', ')', '())', '()()', '(x)', '(𝒩)', '(()']:
            with self.subTest(text=text), self.assertRaises(Rejected):
                parse(text)
        self.assertEqual(parse(' ( ( ) ( ) ) '), ((), ()))

    def test_forged_transitivity_rejected(self):
        rs = [record('one', 'placement', '()', '()', rule='shape'),
              record('two', 'placement', '(())', '(())', rule='shape'),
              record('forged', 'placement', '()', '(())', rule='trans',
                     first='one', second='two')]
        with self.assertRaises(Rejected):
            check(dict(records=rs))

    def test_next_is_not_placement(self):
        for rule in ['shape', 'unknown']:
            with self.subTest(rule=rule), self.assertRaises(Rejected):
                check(dict(records=[record('next', 'next', '()', '(())', rule=rule)]))

    def test_conflicting_hole_identifier_rejected(self):
        rs = [record('first', 'next', '()', '(())', rule='hole', name='same'),
              record('second', 'next', '(())', '()', rule='hole', name='same')]
        with self.assertRaises(Rejected):
            check(dict(records=rs))

    def test_transport_preserves_exact_hole(self):
        rs = [record('first', 'next', '((())())', '((()()))', rule='hole', name='line.6-7'),
              record('second', 'next', '(()(()))', '((()()))', rule='transport',
                     **{'from': 'first'})]
        result = check(dict(records=rs))
        self.assertEqual(result[0]['holes'], result[1]['holes'])
        self.assertIn('record_1_conditional', emit(result))
        self.assertNotIn('record_1_closed', emit(result))

    def test_extra_proof_escape_rejected(self):
        rs = [record('escape', 'placement', '()', '(())', rule='shape', lean='by sorry')]
        with self.assertRaises(Rejected):
            check(dict(records=rs))

    def test_all_documented_examples(self):
        document = json.loads(Path(__file__).with_name('records.json').read_text())
        results = check(document)
        self.assertEqual(len(results), 9)
        self.assertEqual(sum(not r['holes'] for r in results), 6)
        changed = copy.deepcopy(document)
        changed['records'][0]['claim']['right'] = '()'
        with self.assertRaises(Rejected):
            check(changed)

    def test_saved_certificates_match_records(self):
        folder = Path(__file__).parent
        records = json.loads((folder / 'records.json').read_text())
        self.assertEqual((folder / 'Examples.lean').read_text(), emit(check(records)))


if __name__ == '__main__':
    unittest.main()
