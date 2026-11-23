"""End-to-end controls for source-derived arithmetic and calculus examples."""
from pathlib import Path
import unittest

import sympy as sp

from inventions.n.canonical.compiler import compile_text
from inventions.n.canonical.examples import calculus_residuals, configuration, source_examples, verify_examples
from inventions.n.canonical.math import solve_scope

ROOT = Path(__file__).resolve().parents[3]


class DocumentedExamples(unittest.TestCase):
    def test_entire_published_example_sequence(self):
        report = verify_examples(ROOT)
        failures = [row for row in report['examples'] if row['status'] != 'verified']
        self.assertEqual(report['example_count'], 35)
        self.assertEqual(failures, [])
        self.assertEqual(report['status'], 'verified')

    def test_changing_native_heat_source_breaks_heat_equation(self):
        source = source_examples(ROOT/'inventions/n/EXAMPLES.md')[29]
        changed = source.replace('ε↑τ ε↑t ε↑t ε↑t ε↑t', 'ε↑τ ε↑t ε↑t ε↑t')
        self.assertNotEqual(source, changed)
        scope = compile_text(changed, root=ROOT)['scopes'][0]
        inputs, assumptions = configuration(29)
        result = solve_scope(scope, inputs=inputs, assumptions=assumptions)
        self.assertEqual(result.status, 'solved')
        self.assertEqual(len(result.solutions), 1)
        u = result.solutions[0]['u']
        x, t = result.model.symbols['x'], result.model.symbols['t']
        residual = sp.simplify(sp.diff(u,t)-sp.diff(u,x,2))
        self.assertNotEqual(residual, 0)
        self.assertNotEqual(sp.simplify(residual.subs({x:0,t:0})), 0)

    def test_same_letters_in_separate_scopes_do_not_leak(self):
        ir = compile_text('ε↑a ≅ ε↑τ ε↑τ\n\nε↑a ≅ ε↑τ ε↑τ ε↑τ\n', root=ROOT)
        values = [solve_scope(scope).solutions[0]['a'] for scope in ir['scopes']]
        self.assertEqual(values, [2, 3])

    def test_changing_mixed_primitive_breaks_both_rectangle_integrals(self):
        source = source_examples(ROOT/'inventions/n/EXAMPLES.md')[33]
        changed = source.replace("P↑f ≅ ε↑m ε↑m", "P↑f ≅ ε↑m")
        self.assertNotEqual(source, changed)
        scope = compile_text(changed, root=ROOT)['scopes'][0]
        inputs, assumptions = configuration(33)
        result = solve_scope(scope, inputs=inputs, assumptions=assumptions)
        self.assertEqual(result.status, 'solved')
        outputs, = result.solutions
        residuals = calculus_residuals(33, outputs, result.model.symbols)
        self.assertNotEqual(sp.simplify(residuals['rectangle x then y']), 0)
        self.assertNotEqual(sp.simplify(residuals['rectangle y then x']), 0)

    def test_signed_area_weight_breaks_the_affine_pullback(self):
        source = source_examples(ROOT/'inventions/n/EXAMPLES.md')[34]
        changed = source.replace("ε↑f ε↑f ε↑f ε↑f ε↑f ε↑f", "ε↓f ε↓f ε↓f ε↓f ε↓f ε↓f")
        self.assertNotEqual(source, changed)
        scope = compile_text(changed, root=ROOT)['scopes'][0]
        inputs, assumptions = configuration(34)
        result = solve_scope(scope, inputs=inputs, assumptions=assumptions)
        self.assertEqual(result.status, 'solved')
        outputs, = result.solutions
        residuals = calculus_residuals(34, outputs, result.model.symbols)
        self.assertEqual(sp.simplify(residuals['Jacobian determinant']), 0)
        self.assertNotEqual(sp.simplify(residuals['absolute determinant weight']), 0)
        self.assertNotEqual(sp.simplify(residuals['affine change of variables']), 0)

    def test_integration_constant_is_added_to_the_value(self):
        # Source changed to shift the exponent: it cannot pass as e^x + C.
        scope = compile_text('ε↑x ε↑c ≅ p↑τ\n', root=ROOT)['scopes'][0]
        result = solve_scope(scope, inputs=('x','c'))
        p=result.solutions[0]['p']; x=result.model.symbols['x']; c=result.model.symbols['c']
        self.assertEqual(sp.simplify(p-sp.exp(x+c)), 0)
        self.assertNotEqual(sp.simplify(sp.diff(p,c)-1), 0)

    def test_power_can_be_solved_backwards_without_losing_base_domain(self):
        scope = compile_text('A↑x ≅ B↑τ\n',root=ROOT)['scopes'][0]
        concrete=solve_scope(scope,inputs={'A':2,'B':8})
        self.assertEqual(concrete.status,'solved')
        self.assertEqual(concrete.solutions[0]['x'],3)
        generic=solve_scope(scope,inputs=('A','B'))
        self.assertEqual(generic.status,'conditional')
        a,b=generic.model.symbols['A'],generic.model.symbols['B']
        self.assertEqual(sp.simplify(generic.solutions[0]['x']-sp.log(b)/sp.log(a)),0)
        self.assertTrue(generic.conditions[0])
        degenerate=solve_scope(scope,inputs={'A':1,'B':1})
        self.assertEqual(degenerate.status,'underdetermined')


if __name__ == '__main__':
    unittest.main()
