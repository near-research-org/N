"""Tests: the kernel accepts the library and rejects broken proofs."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kernel import P, Rejected, Rule, app, canon, check_theorem, fill, loose_holes   # noqa: E402
from n import World                                              # noqa: E402
from serial import numeral, tick_of                               # noqa: E402


def world_with(text, uses=('logic', 'placement')):
    d = tempfile.mkdtemp()
    lib = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib')
    for m in uses:
        open(os.path.join(d, m + '.n'), 'w').write(open(os.path.join(lib, m + '.n')).read())
    open(os.path.join(d, 'test.n'), 'w').write(text)
    w = World(lib=d, quiet=True)
    w.load('test')
    return w


HEAD = "module test\nuses logic placement\nmark a b c\n"


class Kernel(unittest.TestCase):
    def test_unordered_with_multiplicity(self):
        a, b = ('A', 'a'), ('A', 'b')
        self.assertEqual(P([a, b]), P([b, a]))
        self.assertNotEqual(P([a, a]), P([a]))

    def test_roles_injective(self):
        y, b = ('A', 'y'), ('A', 'b')
        self.assertNotEqual(app('f', [P([y]), b]), app('f', [P([b]), y]))

    def test_binder_scoping(self):
        body = app('eq', [('H', 0), ('H', 1)])
        self.assertEqual(loose_holes(app('all', [body])), {0})
        self.assertEqual(fill(app('all', [body]), ('A', 'z')), app('all', [app('eq', [('H', 0), ('A', 'z')])]))

    def test_numerals_follow_births(self):
        for n in range(1, 400):
            self.assertEqual(tick_of(numeral(n)), n)
        self.assertEqual(numeral(12), canon(P([P([]), P([]), P([P([])])])))

    def test_library_checks(self):
        w = World(quiet=True)
        w.load('placement')
        self.assertIn('eq.trans', w.rules)

    def bad(self, proof_text, msg):
        with self.assertRaises(Rejected) as e:
            world_with(HEAD + proof_text)
        self.assertIn(msg, str(e.exception))

    def test_wrong_line(self):
        self.bad("theorem t: |- imp(a, a)\nproof\n  1: ax1 {A := a; B := b}\nqed\n", "last line")

    def test_missing_variable(self):
        self.bad("theorem t: |- imp(a, imp(b, a))\nproof\n  1: ax1 {A := a}\nqed\n", "missing B")

    def test_hypothesis_mismatch(self):
        self.bad("theorem t: a |- b\nproof\n  1: mp {A := a; B := b} (h1, h1)\nqed\n", "not hypothesis 2")

    def test_fresh_in_statement(self):
        # generalizing over a variable the statement mentions would be unsound
        self.bad("theorem t: |- all(eq(_, X))\nproof\n  1: eq.refl {A := X}\n"
                 "  2: all.intro {P := eq(_, X); X := X} (1)\nqed\n", "fresh")

    def test_fresh_in_context(self):
        self.bad("theorem t: |- all(eq(_, _))\nproof\n  1: eq.refl {A := Y}\n"
                 "  2: all.intro {P := eq(Y, _); X := Y} (1)\nqed\n", "occurs in the value of P")

    def test_generalization_ok(self):
        w = world_with(HEAD + "theorem t: |- all(eq(_, _))\nproof\n  1: eq.refl {A := Y}\n"
                       "  2: all.intro {P := eq(_, _); X := Y} (1)\nqed\n")
        self.assertIn('t', w.rules)

    def test_loose_hole(self):
        self.bad("theorem t: |- eq(_, _)\nproof\n  1: eq.refl {A := _}\nqed\n", "loose hole")

    def test_distinct_refuses_functions(self):
        # a defined function's value is fixed by its equations only; distinct must not separate it
        from kernel import builtin_distinct
        with self.assertRaises(Rejected):
            builtin_distinct({'A': ('F', 'dsg', (P([]),)), 'B': P([('A', 'pos')])})

    def test_tick_balance_checks(self):
        w = World(quiet=True)
        w.load('arrows')
        self.assertIn('tick.balance', w.rules)
        self.assertEqual(w.rules['tick.balance'].hyps, [])

    def test_ticks_check(self):
        w = World(quiet=True)
        w.load('ticks')
        self.assertTrue(any(n.startswith('tick.') for n in w.rules))

    def test_counting_laws_check(self):
        w = World(quiet=True)
        w.load('nat_thm')
        for name in ('plus.assoc', 'plus.comm', 'times.one.left'):
            self.assertIn(name, w.rules)

    def test_lean_imports_are_named_facts(self):
        w = World(quiet=True)
        w.load('import_zeta')
        names = [n for n in w.rules if n.startswith('import.')]
        self.assertTrue(names)
        self.assertTrue(all(w.rules[n].layer == 'import' for n in names))

    def test_inductive_closed_world(self):
        # once st is inductive, no new axiom may conclude it (it would break st.induct)
        with self.assertRaises(Rejected) as e:
            world_with("module test\nuses time\nrule bad (time): |- st(a, a, a, a)\nmark a\n", uses=('logic', 'placement', 'time'))
        self.assertIn('inductive', str(e.exception))

    def test_inductive_must_list_every_rule(self):
        with self.assertRaises(Rejected) as e:
            world_with("module test\nuses logic\nmark q a\nrule q1: |- q(a)\nrule q2: q(X) |- q((X))\ninductive q by q1\n", uses=('logic',))
        self.assertIn('list every generating rule', str(e.exception))

    def test_birth_rule_universal(self):
        w = World(quiet=True)
        w.load('universe')
        self.assertIn('drawn.balance', w.rules)

    def test_equation_between_constructors_refused(self):
        with self.assertRaises(Rejected) as e:
            world_with(HEAD + "rule bad: |- eq(imp(a, b), b)\n")
        self.assertIn('constructor terms', str(e.exception))

    def test_distinct_on_unfoldings(self):
        from kernel import builtin_distinct, unfold
        self.assertNotEqual(unfold(('A', 'pos')), unfold(('A', 'neg')))
        with self.assertRaises(Rejected):
            builtin_distinct({'A': ('A', 'pos'), 'B': unfold(('A', 'pos'))})

    def test_twin_exact(self):
        w = World(quiet=True)
        w.load('twin')
        self.assertIn('twin.exact', w.rules)
        self.assertIn('twin.count', w.rules['twin.exact'].uses)

    def test_spread_outside(self):
        with self.assertRaises(Rejected):
            world_with(HEAD + "rule r: |- Xs...\n")

    DV = HEAD + "mark all2 p\nrule gen: X |- all2(X, Y) disjoint X Y\nrule base: |- p(X, Z)\n"

    def test_disjoint_shared_variable(self):
        self.bad(self.DV + "theorem t: |- all2(p(X, Z), Z) disjoint X Z\nproof\n  1: base {X := X; Z := Z}\n"
                 "  2: gen {X := p(X, Z); Y := Z} (1)\nqed\n", "both hold Z")

    def test_disjoint_must_be_declared(self):
        self.bad(self.DV + "theorem t: |- all2(p(X, Z), W)\nproof\n  1: base {X := X; Z := Z}\n"
                 "  2: gen {X := p(X, Z); Y := W} (1)\nqed\n", "declared disjoint")

    def test_disjoint_declared(self):
        w = world_with(self.DV + "theorem t: |- all2(p(X, Z), W) disjoint X Z W\nproof\n  1: base {X := X; Z := Z}\n"
                       "  2: gen {X := p(X, Z); Y := W} (1)\nqed\n")
        self.assertEqual(w.rules['t'].dv, frozenset({frozenset({'X', 'W'}), frozenset({'Z', 'W'}), frozenset({'X', 'Z'})}))

    DED = HEAD + "mark all2 wff\nrule ax5: wff(P) |- imp(P, all2(P, X)) disjoint P X\n"

    def test_discharge_carries_disjoint_pairs(self):          # found by the Swift kernel
        self.bad(self.DED + "theorem t: |- imp(wff(P), imp(P, all2(P, X)))\nproof\n"
                 "  1: ded {A := wff(P); B := imp(P, all2(P, X))} (ax5)\nqed\n", "declared disjoint")
        w = world_with(self.DED + "theorem t: |- imp(wff(P), imp(P, all2(P, X))) disjoint P X\nproof\n"
                       "  1: ded {A := wff(P); B := imp(P, all2(P, X))} (ax5)\nqed\n")
        self.assertIn('t', w.rules)

    def test_value_is_one_term(self):                          # found by the Swift kernel
        w = World(quiet=True)
        w.load('placement')
        for bad in (('U', P([])), ('S', 'Ys'), ('A', '#2')):
            with self.assertRaisesRegex(Rejected, 'must be one term'):
                check_theorem('t', [], app('not', [app('eq', [P([]), P([])])]),
                              [('1', 'petal.not.home', {'X': bad, 'Xs': []}, [])], w.rules)

    def test_role_mark_not_a_petal(self):
        w = World(quiet=True)
        w.load('placement')
        with self.assertRaisesRegex(Rejected, 'not a petal'):
            check_theorem('t', [], app('not', [app('eq', [P([('A', 'a')]), P([])])]),
                          [('1', 'petal.not.home', {'X': ('A', 'a'), 'Xs': [('A', '#1')]}, [])], w.rules)

    def test_two_kinds_in_one_pattern(self):
        with self.assertRaises(Rejected):
            Rule('r', [], P([('V', 'X'), ('S', 'X')]), 'logic')

    def test_context_arity_any_order(self):
        two = ('C', 'Q', ('T', (('A', 'a'), ('A', 'b'))))
        one = ('C', 'Q', ('A', 'a'))
        bare = ('B', 'Q')
        for hyps, concl in (([two], bare), ([bare], two)):          # refused in either order
            with self.assertRaisesRegex(Rejected, 'used bare and with 2'):
                Rule('r', hyps, concl, 'logic')
        self.assertEqual(Rule('r1', [one], bare, 'logic').arity, {'Q': 1})
        self.assertEqual(Rule('r2', [bare], one, 'logic').arity, {'Q': 1})

    def test_distinct_refuses_lists(self):
        with self.assertRaisesRegex(Rejected, 'not lists'):
            check_theorem('t', [], ('A', 'a'), [('1', 'distinct', {'A': [('A', 'a')], 'B': ('A', 'b')}, [])], {})

    DEMO0 = """$( Metamath's demo0.mm $)
$c 0 + = -> ( ) term wff |- $.
$v t r s P Q $.
tt $f term t $.  tr $f term r $.  ts $f term s $.  wp $f wff P $.  wq $f wff Q $.
tze $a term 0 $.
tpl $a term ( t + r ) $.
weq $a wff t = r $.
wim $a wff ( P -> Q ) $.
a1 $a |- ( t = r -> ( t = s -> r = s ) ) $.
a2 $a |- ( t + 0 ) = t $.
${ min $e |- P $.  maj $e |- ( P -> Q ) $.  mp $a |- Q $. $}
th1 $p |- t = t $=
   tt tze tpl tt weq tt tt weq tt a2 tt tze tpl
   tt weq tt tze tpl tt weq tt tt weq wim tt a2
   tt tze tpl tt tt a1 mp mp $.
"""

    def run_mm(self, text):
        import contextlib
        import io
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tactics'))
        import import_mm
        d = tempfile.mkdtemp()
        path = os.path.join(d, 'demo.mm')
        open(path, 'w').write(text)
        with contextlib.redirect_stdout(io.StringIO()):
            return import_mm.run(path)

    def test_metamath_import(self):
        db, rules, checked, failed = self.run_mm(self.DEMO0)
        self.assertEqual((checked, failed), (['th1'], []))
        self.assertIn('mm.a2', rules['mm.th1'].uses)

    def test_metamath_import_dummy_of_any_type(self):
        # th2 proves t = t through the dummy term r: from (r + 0) = r and t = t -> ((r + 0) = r -> t = t)
        text = self.DEMO0 + """a3 $a |- ( P -> ( Q -> P ) ) $.
th2 $p |- t = t $=
   tr tze tpl tr weq  tt tt weq  tr a2
   tt tt weq  tr tze tpl tr weq tt tt weq wim  tt th1  tt tt weq tr tze tpl tr weq a3  mp  mp $.
"""
        db, rules, checked, failed = self.run_mm(text)
        self.assertEqual((checked, failed), (['th1', 'th2'], []))
        self.assertIn('mm.dummy.term', rules['mm.th2'].uses)

    def test_metamath_import_rejects_a_bad_proof(self):
        db, rules, checked, failed = self.run_mm(self.DEMO0.replace('tt tt a1 mp mp', 'tt tt a2 mp mp'))
        self.assertEqual(checked, [])
        self.assertEqual([f[0] for f in failed], ['th1'])

    def test_edge_positivity(self):
        w = World(quiet=True)
        w.load('edge')
        self.assertIn('edge.three', w.rules)
        self.assertIn('edge.square', w.rules)
        self.assertIn('even.induct', w.rules['edge.square'].uses)
        self.assertIn('fac.induct', w.rules['edge.flower'].uses)              # every flower, any real turning
        self.assertIn('sqf.induct', w.rules['edge.square.flower'].uses)       # every square: the +1
        self.assertIn('mul.neg', w.rules['dom.mul'].uses)          # S3's composition, flipping
        self.assertIn('dom.induct', w.rules['dom.mul'].uses)

    def test_movie(self):
        w = World(quiet=True)
        w.load('movie')
        self.assertIn('movie.frame', w.rules)
        self.assertIn('merge.2.6', w.rules)                 # the flower of 12 is the merge of those of 2 and 6
        self.assertIn('frame.induct', w.rules['pull.home'].uses)        # a law of every frame, by the movie's induction

    def test_rolling(self):
        w = World(quiet=True)
        w.load('roll')
        self.assertIn('tpull.induct', w.rules['tpull.home'].uses)      # the rolled law, by the movie's induction
        self.assertIn('rh.movie', w.targets)
        self.assertIn('grh4.movie', w.targets)

    def test_energy(self):
        w = World(quiet=True)
        w.load('energy')
        self.assertIn('cls.induct', w.rules['energy.frame'].uses)      # the square law in every frame
        self.assertIn('fl.fl', w.rules)

    def test_squares(self):
        w = World(quiet=True)
        w.load('square')
        self.assertIn('sq.dom', w.rules)                                  # every energy is >= 0
        self.assertIn('cls.induct', w.rules['energy.bound.frame'].uses)   # the bounding law in every frame

    def test_three_directions(self):
        w = World(quiet=True)
        w.load('clock3')
        self.assertIn('circ3', w.rules['parseval3'].uses)             # three arrows a third apart cancel
        self.assertIn('cls3.induct', w.rules['parseval3.frame'].uses)

    def test_clocks(self):
        w = World(quiet=True)
        w.load('clocks')
        for q in range(2, 7):
            self.assertIn(f'clock{q}.parseval', w.rules)
            self.assertIn(f'clock{q}.parseval.null', w.rules)

    def test_turns(self):
        w = World(quiet=True)
        w.load('turns')
        self.assertIn('click.home', w.rules['walk.home'].uses)      # QD = 0 mod Q rests on the clock coming home
        self.assertIn('turn.cancel', w.rules['orth'].uses)          # orthogonality for every clock

    def test_parseval_every(self):
        w = World(quiet=True)
        w.load('parseval')
        uses = w.rules['parseval.every'].uses
        self.assertIn('turn.cancelw', uses)        # the one law of turning, for every clock
        self.assertIn('click.home', uses)          # S1: the clock comes home
        self.assertIn('hp.induct', uses)

    def test_signal_parseval(self):
        w = World(quiet=True)
        w.load('signal')
        uses = w.rules['signal.parseval'].uses
        self.assertIn('turn.cancelw', uses)        # the one law of turning
        self.assertIn('sig.induct', uses)          # from the raw signal, by its own induction
        self.assertIn('times.next', uses)          # distributivity of turns
        self.assertNotIn('dist', uses)             # uses records axioms only

    def test_signal_home(self):
        w = World(quiet=True)
        w.load('signal')
        home = w.rules['signal.parseval.home']
        self.assertEqual(len(home.hyps), 2)        # dsig(Q, X), tick(Q): nothing assumed about the pairs
        self.assertIn('far.induct', home.uses)
        self.assertNotIn('rem.ck', home.uses)      # telling states apart is needed only to build a signal
        three = w.rules['signal.parseval.three']
        self.assertEqual(three.hyps, [])           # a real 3-clock signal, no hypotheses
        self.assertIn('rem.ck', three.uses)

    def test_sieve(self):
        w = World(quiet=True)
        w.load('sieve')
        self.assertIn('click.down', w.rules['scale.walk'].uses)    # one coarse click is M fine clicks
        clocks = w.rules['lsieve.clocks'].uses
        self.assertIn('sq.ens', clocks)            # a rhythm's energy is a square
        self.assertIn('turn.cancelw', clocks)      # through Parseval on the common clock
        self.assertEqual(w.rules['lsieve.six'].hyps, [])

    def test_metamath_logic(self):
        w = World(quiet=True)
        w.load('mm_logic')
        self.assertIn('mm.4exdistrv', w.rules)
        self.assertIn('mm.ax_5', w.rules['mm.ax5d'].uses)
        self.assertEqual(w.rules['mm.ax5d'].dv, frozenset({frozenset({'Sx', 'Ps'})}))


if __name__ == '__main__':
    unittest.main()
