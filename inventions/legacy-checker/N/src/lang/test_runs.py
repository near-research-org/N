"""Finite paths compose; simulation and acceptance need their stated hypotheses."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kernel import Rejected, app, check_theorem
from n import World
from serial import numeral
from syntax import parse_pattern


class Runs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.world = World(quiet=True, roots=[])
        cls.world.load('runs')

    def test_only_path_constructors_and_generated_induction_are_added_rules(self):
        rules = self.world.rules
        self.assertEqual({name for name, rule in rules.items()
                          if rule.source == 'runs' and rule.layer != 'theorem'},
                         {'runs.refl', 'runs.cons', 'runs.induct'})
        for name in ('runs.single', 'runs.compose', 'runs.simulation', 'runs.terminal', 'runs.no_acceptance'):
            self.assertEqual(rules[name].layer, 'theorem')
            self.assertFalse(any(rules[dep].layer == 'import' for dep in rules[name].uses))

    def test_composition_checks_the_joining_state(self):
        g, a, b, c, d = [('A', name) for name in ('g', 'a', 'b', 'c', 'd')]
        hypotheses = [app('step', [g, a, b]), app('step', [g, b, c])]
        lines = [('1', 'runs.single', {'R': g, 'X': a, 'Y': b}, ['h1']),
                 ('2', 'runs.single', {'R': g, 'X': b, 'Y': c}, ['h2']),
                 ('3', 'runs.compose', {'R': g, 'A': a, 'B': b, 'C': c}, ['1', '2'])]
        check_theorem('path', hypotheses, app('runs', [g, a, c]), lines, self.world.rules)
        lines[-1] = ('3', 'runs.compose', {'R': g, 'A': a, 'B': d, 'C': c}, ['1', '2'])
        with self.assertRaises(Rejected):
            check_theorem('bad_join', hypotheses, app('runs', [g, a, c]), lines, self.world.rules)

    def test_simulation_requires_step_preservation(self):
        pattern = lambda text: parse_pattern(text, numeral)
        hypotheses = [pattern('all(all(imp(step(g, _1, _0), step(h, runmap(f, _1), runmap(f, _0)))))'),
                      pattern('runs(g, a, b)')]
        goal = pattern('runs(h, runmap(f, a), runmap(f, b))')
        sub = {var: ('A', val) for var, val in [('R', 'g'), ('S', 'h'), ('F', 'f'), ('A', 'a'), ('B', 'b')]}
        lines = [('1', 'runs.simulation', sub, ['h1', 'h2'])]
        check_theorem('mapped', hypotheses, goal, lines, self.world.rules)
        with self.assertRaises(Rejected):
            check_theorem('missing_simulation', [hypotheses[1], hypotheses[1]], goal, lines, self.world.rules)

    def test_no_acceptance_requires_terminal_preservation(self):
        pattern = lambda text: parse_pattern(text, numeral)
        hypotheses = [pattern('all(all(imp(step(g, _1, _0), step(h, runmap(f, _1), runmap(f, _0)))))'),
                      pattern('all(imp(terminal(t, _), terminal(u, runmap(f, _))))'),
                      pattern('all(imp(runs(h, runmap(f, a), _), not(terminal(u, _))))')]
        goal = pattern('all(imp(runs(g, a, _), not(terminal(t, _))))')
        sub = {var: ('A', val) for var, val in [('R', 'g'), ('S', 'h'), ('F', 'f'),
                                             ('T', 't'), ('U', 'u'), ('A', 'a')]}
        lines = [('1', 'runs.no_acceptance', sub, ['h1', 'h2', 'h3'])]
        check_theorem('no_accepting_path', hypotheses, goal, lines, self.world.rules)
        hypotheses[1] = hypotheses[0]
        with self.assertRaises(Rejected):
            check_theorem('missing_terminal_map', hypotheses, goal, lines, self.world.rules)


if __name__ == '__main__':
    unittest.main()
