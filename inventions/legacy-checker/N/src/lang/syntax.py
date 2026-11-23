"""The N1 text language: patterns and modules. (Notation only; the kernel sees placements.)

Patterns
  ( a b c )        a placement: a center with a, b, c around it, unordered, multiplicity kept
  f(a, b)          a labelled application (no space before the bracket): (f (#1 a) (#2 b))
  name             lowercase first: a mark (label); Uppercase first: a variable
  Xs...            a spread variable (several children of the surrounding placement)
  P[t]             a context variable filled with t (P is then a context variable everywhere)
  _  _1  _2        holes (de Bruijn index; _ is _0)
  12               a numeral: the flower of 12 (its petals are the births that come home at it)
  all(body)        the binder: holes _0 in body are bound by it

Modules
  module NAME
  uses NAME ...
  mark NAME ...
  rule NAME (LAYER): H1, H2 |- C  [fresh X Y] [disjoint X Y Z, X W]
  theorem NAME: H1, H2 |- C  [disjoint ...]
  proof
    LABEL: RULE {X := pattern; Xs := {a b}; P := pattern-with-holes} (REF, REF)
  qed
  -- comments run to the end of the line
"""
import re
from kernel import P, Rejected, app, canon

TOKEN = re.compile(r"""
   (?P<ws>\s+)
 | (?P<comment>--[^\n]*)
 | (?P<turnstile>\|-)
 | (?P<assign>:=)
 | (?P<spread>[A-Z][A-Za-z0-9_']*\.\.\.)
 | (?P<hole>_[0-9]*)
 | (?P<num>[0-9]+)
 | (?P<call>[A-Za-z][A-Za-z0-9_.']*\()
 | (?P<ctx>[A-Z][A-Za-z0-9_']*\[)
 | (?P<name>[A-Za-z#][A-Za-z0-9_.'#]*)
 | (?P<punct>[()\[\]{},:;*])
""", re.X)


def tokens(text):
    pos, out = 0, []
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise Rejected(f"cannot read {text[pos:pos+20]!r}")
        kind = m.lastgroup
        if kind not in ('ws', 'comment'):
            out.append((kind, m.group()))
        pos = m.end()
    return out


class Reader:
    def __init__(self, toks, numeral):
        self.t, self.i, self.numeral = toks, 0, numeral
        self.functions = set()

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else (None, None)

    def take(self, kind=None, value=None):
        tok = self.peek()
        if tok[0] is None or (kind and tok[0] != kind) or (value and tok[1] != value):
            raise Rejected(f"expected {value or kind}, found {tok[1]!r}")
        self.i += 1
        return tok

    def expr(self, inside_placement=False):
        kind, val = self.peek()
        if kind == 'punct' and val == '(':
            self.take()
            ch = []
            while self.peek() != ('punct', ')'):
                x = self.expr(inside_placement=True)
                if self.peek() == ('punct', '*'):
                    self.take()
                    x = ('RAWU', x)
                ch.append(x)
            self.take('punct', ')')
            return ('RAWP', ch)
        if kind == 'call':
            self.take()
            name = val[:-1]
            args = []
            if self.peek() != ('punct', ')'):
                args.append(self.expr())
                while self.peek() == ('punct', ','):
                    self.take()
                    args.append(self.expr())
            self.take('punct', ')')
            return ('RAWAPP', name, args)
        if kind == 'ctx':
            self.take()
            args = [self.expr()]
            while self.peek() == ('punct', ','):
                self.take()
                args.append(self.expr())
            self.take('punct', ']')
            return ('RAWC', val[:-1], args[0] if len(args) == 1 else ('RAWT', args))
        if kind == 'spread':
            if not inside_placement:
                raise Rejected(f"{val} may only stand inside a placement")
            self.take()
            return ('S', val[:-3])
        if kind == 'hole':
            self.take()
            return ('H', int(val[1:] or 0))
        if kind == 'num':
            self.take()
            return ('RAWN', int(val))
        if kind == 'name':
            self.take()
            return ('RAWNAME', val)
        if kind == 'punct' and val == '{':
            raise Rejected("a list {...} is only a value of a spread variable")
        raise Rejected(f"unexpected {val!r}")


FUNCTIONS = set()        # names declared with `function` (defined symbols, opaque to the kernel)


def resolve(raw, ctx_names, numeral):
    k = raw[0]
    if k == 'RAWP':
        return P(resolve(c, ctx_names, numeral) for c in raw[1])
    if k == 'RAWAPP':
        args = [resolve(a, ctx_names, numeral) for a in raw[2]]
        if raw[1] in FUNCTIONS:
            return ('F', raw[1], tuple(args))
        return app(raw[1], args)
    if k == 'RAWC':
        return ('C', raw[1], resolve(raw[2], ctx_names, numeral))
    if k == 'RAWN':
        return numeral(raw[1])
    if k == 'RAWU':
        return ('U', resolve(raw[1], ctx_names, numeral))
    if k == 'RAWT':
        return ('T', tuple(resolve(a, ctx_names, numeral) for a in raw[1]))
    if k == 'RULEPREM':
        return ('R', [resolve(x, ctx_names, numeral) for x in raw[1]], resolve(raw[2], ctx_names, numeral))
    if k == 'RAWNAME':
        n = raw[1]
        if n[0].isupper():
            return ('B', n) if n in ctx_names else ('V', n)
        return ('A', n)
    return raw


def ctx_names_in(raw, acc):
    if raw[0] == 'RULEPREM':
        for x in raw[1] + [raw[2]]:
            ctx_names_in(x, acc)
        return acc
    if raw[0] == 'RAWU':
        return ctx_names_in(raw[1], acc)
    if raw[0] == 'RAWT':
        for a in raw[1]:
            ctx_names_in(a, acc)
        return acc
    if raw[0] == 'RAWC':
        acc.add(raw[1])
        ctx_names_in(raw[2], acc)
    elif raw[0] == 'RAWP':
        for c in raw[1]:
            ctx_names_in(c, acc)
    elif raw[0] == 'RAWAPP':
        for a in raw[2]:
            ctx_names_in(a, acc)
    return acc


def parse_pattern(text, numeral, ctx_names=None):
    r = Reader(tokens(text), numeral)
    raw = r.expr()
    if r.peek()[0] is not None:
        raise Rejected(f"trailing text after the pattern: {r.peek()[1]!r}")
    names = set(ctx_names or ()) | ctx_names_in(raw, set())
    return canon(resolve(raw, names, numeral))


def parse_module(text, numeral):
    """Returns dict(name, uses, marks, items) where items are rules and theorems in order."""
    toks = tokens(text)
    r = Reader(toks, numeral)
    mod = dict(name=None, uses=[], marks=[], items=[])
    while r.peek()[0] is not None:
        kind, val = r.take('name')
        if val == 'module':
            mod['name'] = r.take('name')[1]
        elif val == 'uses':
            while r.peek()[0] == 'name' and r.peek()[1] not in KEYWORDS:
                mod['uses'].append(r.take('name')[1])
        elif val == 'mark':
            while r.peek()[0] == 'name' and r.peek()[1] not in KEYWORDS:
                mod['marks'].append(r.take('name')[1])
        elif val == 'function':
            mod.setdefault('functions', [])
            while r.peek()[0] == 'name' and r.peek()[1] not in KEYWORDS:
                f = r.take('name')[1]
                mod['functions'].append(f)
                FUNCTIONS.add(f)
        elif val == 'inductive':
            pred = r.take('name')[1]
            r.take('name', 'by')
            names = [r.take('name')[1]]
            while r.peek() == ('punct', ','):
                r.take()
                names.append(r.take('name')[1])
            mod['items'].append(dict(kind='inductive', name=pred + '.induct', pred=pred, rules=names, hyps=[], concl=('A', pred)))
        elif val == 'target':
            name = r.take('name')[1]
            r.take('punct', ':')
            r.take('turnstile')
            raw = r.expr()
            names = ctx_names_in(raw, set())
            mod['items'].append(dict(kind='target', name=name, hyps=[], concl=canon(resolve(raw, names, numeral))))
        elif val in ('rule', 'theorem'):
            name = r.take('name')[1]
            layer = None
            if r.peek() == ('punct', '('):
                r.take()
                layer = r.take('name')[1]
                r.take('punct', ')')
            r.take('punct', ':')
            raws = []

            def hyp():
                if r.peek() == ('punct', '['):
                    r.take()
                    hs = []
                    if r.peek()[0] != 'turnstile':
                        hs.append(r.expr())
                        while r.peek() == ('punct', ','):
                            r.take()
                            hs.append(r.expr())
                    r.take('turnstile')
                    c = r.expr()
                    r.take('punct', ']')
                    return ('RULEPREM', hs, c)
                return r.expr()
            if r.peek()[0] != 'turnstile':
                raws.append(hyp())
                while r.peek() == ('punct', ','):
                    r.take()
                    raws.append(hyp())
            r.take('turnstile')
            concl_raw = r.expr()
            fresh = []
            if r.peek() == ('name', 'fresh'):
                r.take()
                while r.peek()[0] in ('name', 'spread') and r.peek()[1] not in KEYWORDS:
                    t = r.take()[1]
                    fresh.append(t[:-3] if t.endswith('...') else t)
            dv = []
            if r.peek() == ('name', 'disjoint'):          # disjoint X Y Z, X W: each group pairwise
                r.take()
                group = []
                while r.peek()[0] == 'name' and r.peek()[1] not in KEYWORDS or r.peek() == ('punct', ','):
                    if r.take()[1] == ',':
                        dv += [(a, b) for i, a in enumerate(group) for b in group[i + 1:]]
                        group = []
                    else:
                        group.append(r.t[r.i - 1][1])
                dv += [(a, b) for i, a in enumerate(group) for b in group[i + 1:]]
            names = set()
            for x in raws + [concl_raw]:
                ctx_names_in(x, names)
            hyps = [resolve(x, names, numeral) for x in raws]
            hyps = [h if h[0] == 'R' else canon(h) for h in hyps]
            concl = canon(resolve(concl_raw, names, numeral))
            item = dict(kind=val, name=name, layer=layer, hyps=hyps, concl=concl, fresh=fresh, ctx=names, dv=dv)
            if val == 'theorem':
                r.take('name', 'proof')
                steps = []
                while r.peek() != ('name', 'qed'):
                    label = r.take()[1]
                    r.take('punct', ':')
                    rule = r.take('name')[1]
                    sub = {}
                    if r.peek() == ('punct', '{'):
                        r.take()
                        while r.peek() != ('punct', '}'):
                            v = r.take()[1]
                            v = v[:-3] if v.endswith('...') else v
                            r.take('assign')
                            if r.peek() == ('punct', '{'):
                                r.take()
                                lst = []
                                while r.peek() != ('punct', '}'):
                                    x = r.expr(inside_placement=True)
                                    if r.peek() == ('punct', '*'):
                                        r.take()
                                        x = ('RAWU', x)
                                    lst.append(x)
                                r.take('punct', '}')
                                sub[v] = ('LIST', lst)
                            else:
                                sub[v] = r.expr()
                            if r.peek() == ('punct', ';'):
                                r.take()
                        r.take('punct', '}')
                    refs = []
                    if r.peek() == ('punct', '('):
                        r.take()
                        while r.peek() != ('punct', ')'):
                            kind_, ref = r.take()
                            if kind_ == 'ctx':          # an Uppercase theorem name followed by [
                                ref = ref[:-1]
                                extras = []
                                while r.peek() != ('punct', ']'):
                                    extras.append(r.take()[1])
                                    if r.peek() == ('punct', ','):
                                        r.take()
                                r.take('punct', ']')
                                refs.append((ref, extras))
                            elif r.peek() == ('punct', '['):
                                r.take()
                                extras = []
                                while r.peek() != ('punct', ']'):
                                    extras.append(r.take()[1])
                                    if r.peek() == ('punct', ','):
                                        r.take()
                                r.take('punct', ']')
                                refs.append((ref, extras))
                            else:
                                refs.append(ref)
                            if r.peek() == ('punct', ','):
                                r.take()
                        r.take('punct', ')')
                    steps.append((label, rule, sub, refs))
                r.take('name', 'qed')
                item['steps'] = steps
            mod['items'].append(item)
        else:
            raise Rejected(f"unknown keyword {val!r}")
    return mod


KEYWORDS = {'module', 'uses', 'mark', 'function', 'rule', 'theorem', 'proof', 'qed', 'fresh', 'disjoint', 'inductive', 'by', 'target'}


def resolve_value(raw, ctx_names, numeral):
    if raw[0] == 'LIST':
        return [canon(resolve(x, ctx_names, numeral)) for x in raw[1]]
    return canon(resolve(raw, ctx_names, numeral))
