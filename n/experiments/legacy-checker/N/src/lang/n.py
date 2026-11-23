#!/usr/bin/env python3
"""n1: check N1 modules with N1's own kernel.

  python3 n1.py check MODULE [MODULE ...]     check modules (and what they use) from lib/
        [--downstream]                        the modules in N1_PATH's first folder may add only definitions
                                              (library rules), theorems and targets: no rules of space,
                                              logic, imports or axioms. For modules built on a core.
  python3 n1.py version                      library snapshot and external modules (N1_PATH directories)
  python3 n1.py sources [NAME]                source citations, status and dictionary (not proof verification)
  python3 n1.py show NAME                     print a rule or theorem, its layer and what it rests on
  python3 n1.py print PATTERN [--as brackets|numeral]
  python3 n1.py list                          every rule and theorem in lib/
  python3 n1.py search MODULE GOAL [--hyp H]  look for a proof (untrusted search; the kernel re-checks it)
  python3 n1.py run N                         run the birth rule to tick N as a kernel-checked derivation
  python3 n1.py play N [--roll]               press play: the movie (lib/play.n) for N ticks, checked; counting
                                              and multiplication read off the frames; writes lib/movie.n.
                                              --roll also carries the pulls (lib/roll.n) and prints them
  python3 n1.py export OUT.json               every rule and theorem (with proofs), for an independent kernel
  python3 n1.py prove MODULE NAME GOAL [--hyp H]   search, normalize, induct; prints checked .n theorems
  python3 n1.py metamath SET.MM [--upto LABEL]     check a Metamath database's proofs with N1's kernel
  python3 n1.py mm-prove SET.MM '|- ...' [--hyp '|- ...']   prove a statement from set.mm (search; kernel-checked)
  python3 n1.py mm-lines SET.MM LABEL                 the provable lines inside a set.mm proof
  python3 n1.py mm-extract SET.MM LABEL '|- ...' [NAME]   take one of those lines out as a checked theorem
"""
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kernel import BUILTIN, Rejected, Rule, check_theorem, show, variables   # noqa: E402
from serial import brackets, numeral, tick_of                             # noqa: E402
from syntax import parse_module, parse_pattern, resolve_value             # noqa: E402
from library import Library                                               # noqa: E402

LIB = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib')
LAYERS = {'placement', 'logic', 'time', 'space', 'force', 'mirror', 'library', 'import', 'metamath'}


class World:
    def __init__(self, lib=LIB, quiet=False, roots=None):
        self.lib, self.rules, self.loaded, self.marks, self.quiet = lib, {}, [], set(), quiet
        self.library = Library(lib, roots)
        self.functions = set()
        self.closed = set()          # inductive predicates: generated exactly by their listed rules
        self.targets = {}            # stated, well-formed, not proved
        self.downstream = set()      # modules that may add only library rules (definitions)
        self.report = []

    def load(self, name, stack=()):
        if name in self.loaded:
            return
        if name in stack:
            raise Rejected(f"modules use each other in a cycle: {' -> '.join(stack + (name,))}")
        path, text = self.library.read(name)
        import re as _re
        for line in _re.findall(r'^uses\s+(.*)$', text, _re.M):        # load what it uses first
            for u in line.split('--')[0].split():
                self.load(u, stack + (name,))
        mod = parse_module(text, numeral)
        if mod['name'] != name:
            raise Rejected(f"{path}: declares module {mod['name']!r}")
        for u in mod['uses']:
            self.load(u, stack + (name,))
        self.marks |= set(mod['marks'])
        self.functions |= set(mod.get('functions', []))
        for item in mod['items']:
            self.add(name, item)
        self.loaded.append(name)

    def add(self, module, item):
        name = item['name']
        if name in self.rules or name in self.targets or name in BUILTIN:
            raise Rejected(f"{module}: {name} is already defined")
        if module in self.downstream and item['kind'] == 'rule' and item.get('layer') != 'library':
            raise Rejected(f"{module}/{name}: a downstream module adds only definitions (library rules), "
                           f"theorems and targets; a rule of {item.get('layer') or 'no layer'} belongs in its core")
        if item['kind'] == 'inductive':
            self.add_inductive(module, item)
            return
        if item['kind'] == 'target':
            from kernel import loose_holes
            self.check_marks(module, item)
            if loose_holes(item['concl']):
                raise Rejected(f"{module}/{name}: the target has a loose hole")
            self.targets[name] = (module, item['concl'])
            if not self.quiet:
                print(f"  target {module}.{name} (stated, not proved)")
            return
        self.check_marks(module, item)
        if item['kind'] == 'rule':
            pred = concluded_pred(item['concl'])
            if pred in self.closed:
                raise Rejected(f"{module}/{name}: {pred} is inductive (closed); no new rule may conclude it")
            if pred == 'eq' and not item['hyps']:
                from kernel import unapp, walk
                l, r = unapp(item['concl'])[1]
                opaque = lambda x: any(n[0] in 'FU' for n in walk(x))
                if l != r and not opaque(l) and not opaque(r):
                    raise Rejected(f"{module}/{name}: an equation between two different constructor terms "
                                   f"would contradict distinct; define one side as a function")
        if item['kind'] == 'rule':
            layer = item['layer'] or 'library'
            if layer not in LAYERS:
                raise Rejected(f"{module}/{name}: unknown layer {layer!r} (one of {', '.join(sorted(LAYERS))})")
            self.rules[name] = Rule(name, item['hyps'], item['concl'], layer, item['fresh'], source=module,
                                    dv=item.get('dv', ()))
            return
        steps = []
        for label, rname, sub, refs in item['steps']:
            vals = {v: resolve_value(raw, item['ctx'], numeral) for v, raw in sub.items()}
            steps.append((label, rname, vals, refs))
        t0 = time.time()
        dv = item.get('dv', ())
        uses = check_theorem(name, item['hyps'], item['concl'], steps, self.rules, dv)
        stated = set()
        for x in item['hyps'] + [item['concl']]:
            stated |= set(variables(x))
        rule = Rule(name, item['hyps'], item['concl'], 'theorem', proof=steps, uses=uses, source=module,
                    dv=[p for p in dv if set(p) <= stated])
        rule.proof_dv = frozenset(frozenset(p) for p in dv)
        self.rules[name] = rule
        self.report.append((module, name, uses, len(steps), time.time() - t0))
        if not self.quiet:
            print(f"  ok  {module}.{name}  ({len(steps)} steps)  rests on: {self.describe(uses)}")

    def add_inductive(self, module, item):
        """Generate the induction rule of a predicate generated exactly by the listed rules."""
        from kernel import P as Pl, Rule, app, canon, unapp, walk
        pred, names = item['pred'], item['rules']
        listed = []
        for n in names:
            r = self.rules.get(n)
            if r is None or r.layer == 'theorem':
                raise Rejected(f"{module}/{pred}: {n} is not a rule")
            if concluded_pred(r.concl) != pred:
                raise Rejected(f"{module}/{pred}: {n} does not conclude {pred}")
            listed.append(r)
        others = [n for n, r in self.rules.items() if r.layer != 'theorem' and n not in names and concluded_pred(r.concl) == pred]
        if others:
            raise Rejected(f"{module}/{pred}: also concluded by {', '.join(others)}; list every generating rule")
        arity = len(unapp(listed[0].concl)[1])
        for r in listed:
            if len(unapp(r.concl)[1]) != arity:
                raise Rejected(f"{module}/{pred}: rules disagree on the arity")
            for h in r.hyps:
                if h[0] == 'R':
                    raise Rejected(f"{module}/{pred}: {r.name} has a theorem premise")
                top = concluded_pred(h) == pred
                inner = [n for n in walk(h) if n[0] == 'A' and n[1] == pred]
                if inner and not top:
                    raise Rejected(f"{module}/{pred}: {pred} occurs inside a premise of {r.name} (not positive)")
                if top and len([n for n in walk(h) if n[0] == 'A' and n[1] == pred]) > 1:
                    raise Rejected(f"{module}/{pred}: nested {pred} in a premise of {r.name}")
        # build: Ind[c...] for each case, with the case's variables renamed apart and fresh
        ctx = 'Ind'
        prems, fresh = [], []
        for i, r in enumerate(listed, 1):
            ren = {v: rename(v, kind, i) for v, kind in r.vars.items()}
            sub = {v: (ren[v] if kind != 'S' else [ren[v]]) for v, kind in r.vars.items()}
            from kernel import subst
            hs = [canon(subst(h, sub)) for h in r.hyps]
            ih = [('C', ctx, tup(unapp(h)[1])) for h in hs if concluded_pred(h) == pred]
            concl = ('C', ctx, tup([canon(subst(a, sub)) for a in unapp(r.concl)[1]]))
            prems.append(('R', hs + ih, concl))
            fresh += [x[1] if x[0] != 'P' else x for x in (ren[v] for v in r.vars)]
        zs = [('V', f"Z{j+1}") for j in range(arity)]
        hyps = [app(pred, zs)] + prems
        concl = ('C', ctx, tup(zs))
        rule = Rule(item['name'], hyps, concl, listed[0].layer, fresh=[f for f in fresh], source=module)
        self.rules[item['name']] = rule
        self.closed.add(pred)
        if not self.quiet:
            print(f"  inductive {module}.{pred}: generated {item['name']} ({len(listed)} cases)")

    def check_marks(self, module, item):
        from kernel import walk
        pats = []
        for h in item['hyps']:
            pats += (h[1] + [h[2]]) if h[0] == 'R' else [h]
        for x in pats + [item['concl']]:
            for n in walk(x):
                if n[0] == 'A' and not n[1].startswith('#') and n[1] not in self.marks:
                    raise Rejected(f"{module}/{item['name']}: mark {n[1]!r} is not declared (mark ...)")
                if n[0] == 'F' and n[1] not in self.functions:
                    raise Rejected(f"{module}/{item['name']}: function {n[1]!r} is not declared (function ...)")

    def describe(self, uses):
        by = {}
        for u in sorted(uses):
            layer = 'builtin' if u.startswith('builtin.') else self.rules[u].layer
            by.setdefault(layer, []).append(u)
        return '; '.join(f"{k}: {', '.join(v)}" for k, v in sorted(by.items()))


def enc(node):
    k = node[0]
    if k in 'AVSB':
        return [k, node[1]]
    if k == 'H':
        return ['H', node[1]]
    if k == 'P':
        return ['P', [enc(c) for c in node[1]]]
    if k == 'C':
        return ['C', node[1], enc(node[2])]
    if k == 'U':
        return ['U', enc(node[1])]
    if k == 'F':
        return ['F', node[1], [enc(a) for a in node[2]]]
    if k == 'T':
        return ['T', [enc(a) for a in node[1]]]
    raise ValueError(k)


def enc_hyp(h):
    if h[0] == 'R':
        return {'rule_premise': {'hyps': [enc(x) for x in h[1]], 'concl': enc(h[2])}}
    return enc(h)


def concluded_pred(node):
    from kernel import unapp
    u = unapp(node) if node[0] == 'P' else None
    return u[0] if u else None


def tup(args):
    args = list(args)
    return args[0] if len(args) == 1 else ('T', tuple(args))


def rename(v, kind, i):
    name = f"{v}c{i}"
    return ('S', name) if kind == 'S' else (('V', name) if kind == 'V' else ('V', name))


def main(argv):
    if not argv or argv[0] in ('-h', '--help'):
        print(__doc__)
        return 0
    cmd, args = argv[0], argv[1:]
    downstream = '--downstream' in args
    args = [a for a in args if a != '--downstream']
    try:
        w = World()
        if downstream:
            roots = [r for r in os.environ.get('N1_PATH', '').split(os.pathsep) if r]
            if not roots:
                raise Rejected('--downstream needs N1_PATH: its first folder holds the downstream modules')
            w.downstream = {f[:-2] for f in os.listdir(roots[0]) if f.endswith('.n')}
        if cmd == 'version':
            import json
            print(json.dumps(w.library.describe(), indent=2, sort_keys=True))
        elif cmd == 'sources':
            import json
            print(json.dumps(w.library.source_records(args[0] if args else None), indent=2, ensure_ascii=False))
        elif cmd == 'check':
            for m in args:
                print(f"module {m}")
                w.load(m)
            n = len(w.report)
            print(f"{n} theorem(s) checked by the N1 kernel; no other prover was called.")
        elif cmd == 'list':
            for name in w.library.names():
                w.quiet = True
                w.load(name)
            for name, r in w.rules.items():
                print(f"{r.layer:9s} {r.source}.{name}: {', '.join(show(h) for h in r.hyps)} |- {show(r.concl)}")
        elif cmd == 'show':
            w.quiet = True
            for name in w.library.names():
                w.load(name)
            if args[0] in w.targets:
                m, st = w.targets[args[0]]
                print(f"{m}.{args[0]} (target: stated, not proved)\n  |- {show(st)}")
                records = [record for record in w.library.source_records()
                           if any(item['module'] == m and item['name'] == args[0]
                                  for item in record['declarations'])]
                if records:
                    import json
                    print(json.dumps({'source_packages': records}, indent=2, ensure_ascii=False))
                return 0
            r = w.rules[args[0]]
            print(f"{r.source}.{r.name} ({r.layer})")
            print(f"  {', '.join(show(h) for h in r.hyps)} |- {show(r.concl)}")
            if r.fresh:
                print(f"  fresh: {', '.join(sorted(r.fresh))}")
            if r.layer == 'theorem':
                print(f"  rests on: {w.describe(r.uses)}")
        elif cmd == 'search':
            sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tactics'))
            import search as srch
            mod, goal = args[0], args[1]
            hyps = [args[i + 1] for i, a in enumerate(args) if a == '--hyp']
            w.quiet = True
            w.load(mod)
            steps, n = srch.prove_theorem(w, 'goal', [parse_pattern(h, numeral) for h in hyps], parse_pattern(goal, numeral))
            if steps is None:
                print(f"no proof found ({n} goals tried)")
                return 1
            print(f"proof found ({n} goals tried), checked by the kernel:")
            print(srch.fmt_steps(steps))
        elif cmd == 'run':
            sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tactics'))
            import ticks as tk
            from kernel import check_theorem, app
            N = int(args[0])
            w.quiet = True
            w.load('time')
            T, F, lines = tk.run(N)
            statement = app('drawn', [T, F])
            check_theorem(f"tick.{N}", [], statement, lines, w.rules)
            print(f"tick {N}: the birth rule draws {show(F)} (the numeral {N}: {F == numeral(N)}); "
                  f"{len(lines)} steps checked by the N1 kernel")
        elif cmd == 'prove':
            sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tactics'))
            import prove as pv
            mod, tname, goal = args[0], args[1], args[2]
            hyps = [args[i + 1] for i, a in enumerate(args) if a == '--hyp']
            w.quiet = True
            w.load(mod)
            pr = pv.Prover(w)
            got = pr.prove(tname, [parse_pattern(h, numeral) for h in hyps], parse_pattern(goal, numeral))
            if got is None:
                print("no proof found")
                return 1
            print(f"-- proved by n1 prove; {len(pr.texts)} theorem(s), each checked by the N1 kernel")
            print('\n\n'.join(pr.texts))
        elif cmd == 'export':
            w.quiet = True
            for name in w.library.names():
                w.load(name)
            out = {'format': 'n1-export-v1', 'rules': []}
            for name, r in w.rules.items():          # definition order
                ent = {'name': name, 'layer': r.layer, 'fresh': sorted(r.fresh),
                       'hyps': [enc_hyp(h) for h in r.hyps], 'concl': enc(r.concl)}
                if r.dv:
                    ent['dv'] = sorted(sorted(p) for p in r.dv)
                if getattr(r, 'proof_dv', None):
                    ent['proof_dv'] = sorted(sorted(p) for p in r.proof_dv)
                if r.layer == 'theorem':
                    ent['steps'] = [{'label': l, 'rule': rn,
                                     'subst': {k: ([enc(x) for x in v] if isinstance(v, list) else enc(v)) for k, v in sub.items()},
                                     'refs': [({'thm': x[0], 'extras': x[1]} if isinstance(x, tuple) else x) for x in refs]}
                                    for l, rn, sub, refs in r.proof]
                out['rules'].append(ent)
            import json
            json.dump(out, open(args[0], 'w'))
            n = sum(1 for r in out['rules'] if r['layer'] == 'theorem')
            print(f"exported {len(out['rules'])} rules, {n} theorems with proofs, to {args[0]}")
        elif cmd == 'metamath':
            sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tactics'))
            import import_mm
            upto = args[args.index('--upto') + 1] if '--upto' in args else None
            import_mm.run(args[0], upto)
        elif cmd in ('mm-lines', 'mm-extract'):
            sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tactics'))
            import import_mm
            if cmd == 'mm-lines':
                for lab, text in import_mm.lines_of(args[0], args[1]):
                    print(f"{lab:6s} {text}")
            else:
                import_mm.extract_text(args[0], args[1], args[2], args[3] if len(args) > 3 else 'mm.extracted')
        elif cmd == 'play':
            write = '--roll' not in args and '--no-write' not in args
            if w.library.archive and write:
                raise Rejected('the bundled library is read-only; use play N --no-write, '
                               'or run a writable checkout to save lib/movie.n')
            sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tactics'))
            import play
            nums = [a for a in args if not a.startswith('--')]
            frames_path = args[args.index('--frames') + 1] if '--frames' in args else None
            play.main(int(nums[0]) if nums else 30, write=write, roll='--roll' in args, frames_path=frames_path)
        elif cmd == 'mm-prove':
            sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tactics'))
            import mm_search
            hyps = [args[i + 1] for i, a in enumerate(args) if a == '--hyp']
            mm_search.prove_text(args[0], args[1], hyps, depth=4, seconds=30.0)
        elif cmd == 'print':
            pat = parse_pattern(args[0], numeral)
            fmt = args[2] if len(args) > 2 and args[1] == '--as' else 'labels'
            if fmt == 'brackets':
                print(brackets(pat))
            elif fmt == 'numeral':
                print(tick_of(pat))
            else:
                print(show(pat))
        else:
            print(__doc__)
            return 2
    except (Rejected, OSError, ValueError) as e:
        print(f"REJECTED: {e}")
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
