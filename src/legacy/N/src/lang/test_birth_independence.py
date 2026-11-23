"""Proof-boundary checks for the birth/independence experiment, not numerical sampling."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kernel import Rejected, check_theorem
from n import World
from serial import numeral
from syntax import parse_pattern


def term(text):
    return parse_pattern(text, numeral)


class BirthIndependence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.world = World(quiet=True)
        cls.world.load('birth_independence')

    def test_only_declared_definitions_and_calculus_are_new_rules(self):
        self.assertEqual(
            {name for name, rule in self.world.rules.items()
             if rule.source == 'birth_independence' and rule.layer != 'theorem'},
            {'bmem.here', 'bmem.weaken', 'bmem.empty', 'bmem.cases',
             'bholds.empty', 'bholds.add', 'bholds.head', 'bholds.tail',
             'bproof.identity', 'bproof.cut', 'bproof.truth', 'bproof.assumption',
             'bproof.and', 'bproof.induct'})
        for name in ('birth.support', 'birth.complete', 'birth.sound',
                     'birth.semantic.complete', 'birth.fresh.unprovable',
                     'birth.select.true.backward', 'birth.select.false.backward'):
            rule = self.world.rules[name]
            self.assertEqual(rule.layer, 'theorem')
            self.assertFalse(any(self.world.rules[dep].layer == 'import' for dep in rule.uses))

    def test_freshness_cannot_be_omitted(self):
        sub = {'A': term('()'), 'X': term('(())')}
        goal = term('not(bproof((), ((()))))')
        check_theorem('fresh', [term('not(bmem((), (())))')], goal,
                      [('1', 'birth.fresh.unprovable', sub, ['h1'])], self.world.rules)
        with self.assertRaises(Rejected):
            check_theorem('missing', [], goal,
                          [('1', 'birth.fresh.unprovable', sub, [])], self.world.rules)

    def test_repetition_does_not_become_placement_equality(self):
        sub = {'X': term('()')}
        check_theorem('repeat', [], term('bproof((()), (() ()))'),
                      [('1', 'birth.repetition.forward', sub, [])], self.world.rules)
        check_theorem('different', [], term('not(eq((()), (() ())))'),
                      [('1', 'birth.repetition.different', sub, [])], self.world.rules)
        with self.assertRaises(Rejected):
            check_theorem('false_equality', [], term('eq((()), (() ()))'),
                          [('1', 'birth.repetition.forward', sub, [])], self.world.rules)

    def test_selector_cannot_switch_the_selected_branch(self):
        sub = {'A': term('()'), 'R': term('(())'), 'S': term('((()))')}
        selector = 'or(not(imp((), not((())))), not(imp(not(()), not(((()))))))'
        check_theorem('right_branch', [term('()')], term(f'imp({selector}, (()))'),
                      [('1', 'birth.select.true.backward', sub, ['h1'])], self.world.rules)
        with self.assertRaises(Rejected):
            check_theorem('wrong_branch', [term('()')], term(f'imp({selector}, ((())))'),
                          [('1', 'birth.select.true.backward', sub, ['h1'])], self.world.rules)

    def test_no_assumed_godel_or_S2_equivalence(self):
        for name in ('birth.select.true.forward', 'birth.select.true.backward',
                     'birth.select.false.forward', 'birth.select.false.backward'):
            self.assertEqual({self.world.rules[dep].layer for dep in self.world.rules[name].uses},
                             {'logic'})
        self.assertEqual(self.world.rules['birth.S2.drawn'].uses, {'S2.birth', 'S1.drawn'})


if __name__ == '__main__':
    unittest.main()
