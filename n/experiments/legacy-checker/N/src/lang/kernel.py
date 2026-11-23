"""The N1 kernel: placements, substitution, rule checking. Small and trusted; it never calls another prover.

Objects (N.md): everything is 𝒩 placed. A placement is a center with what sits around it, unordered,
with multiplicity: a finite rooted unordered tree. Marked leaves (labels such as `imp`) are 𝒩 with a mark;
they are notation, and the serializer prints them as placements.

Node forms (tuples, so canonical forms compare with ==):
  ('A', name)          a marked leaf (label)
  ('P', children)      a placement; children is a sorted tuple (unordered, multiplicity kept)
  ('V', name)          a term variable (stands for one placement)
  ('S', name)          a spread variable (stands for several children; only as a child of a placement)
  ('C', name, arg)     a context variable applied: P[arg] fills P's holes with arg; with several arguments
                       P[a, b] the arg is ('T', (a, b)) and the context binds _1 := a, _0 := b (curried)
  ('T', args)          an ordered tuple of arguments (only as the argument of a context)
  ('B', name)          a context variable used bare (its value, holes and all; binders capture them)
  ('H', k)             a hole, de Bruijn index k (bound by the k-th enclosing binder, or by the context)
  ('U', x)             the petals of x merged in here (only as a child of a placement): merging is N's own act
  ('F', name, args)    a defined function applied: its value is fixed only by its defining equations (eq rules);
                       it is opaque to the kernel, so `distinct` never applies to it

A labelled application f(a1, ..., an) is the placement (f (#1 a1) ... (#n an)): the role marks #1, #2, ...
are reserved marked leaves, so the encoding is injective (arguments are never role marks).
The binder is the placement marked `all`: all(body) binds the holes of index 0 in body.

The only inference is substitution (𝒩 isomorphs): a rule is (hypotheses, conclusion); a proof step names
a rule, gives every one of its variables a value, and cites earlier lines equal to the rule's hypotheses
under that substitution. Equality of lines is equality of canonical placements.
"""

BINDER = ('A', 'all')


def role(i):
    return ('A', f'#{i}')


def is_role(node):
    return node[0] == 'A' and node[1].startswith('#')


def app(label, args):
    for a in args:
        if is_role(a):
            raise Rejected("a role mark cannot be an argument")
    return P([('A', label)] + [P([role(i + 1), a]) for i, a in enumerate(args)])


class Rejected(Exception):
    pass


def P(children):
    out = []
    for c in children:
        if c[0] == 'U':
            x = c[1]
            if x[0] == 'P':
                out.extend(x[1])
                continue
            if x[0] in 'A':
                raise Rejected("a mark has no petals to merge")
        out.append(c)
    return ('P', tuple(sorted(out)))


def is_binder(node):
    return node[0] == 'P' and BINDER in node[1]


def canon(node):
    k = node[0]
    if k == 'P':
        return P(canon(c) for c in node[1])
    if k == 'C':
        return ('C', node[1], canon(node[2]))
    if k == 'T':
        return ('T', tuple(canon(a) for a in node[1]))
    if k == 'U':
        return ('U', canon(node[1]))
    if k == 'F':
        return ('F', node[1], tuple(canon(a) for a in node[2]))
    return node


def walk(node):
    yield node
    if node[0] == 'P':
        for c in node[1]:
            yield from walk(c)
    elif node[0] == 'C':
        yield from walk(node[2])
    elif node[0] == 'T':
        for a in node[1]:
            yield from walk(a)
    elif node[0] == 'U':
        yield from walk(node[1])
    elif node[0] == 'F':
        for a in node[2]:
            yield from walk(a)


def variables(node):
    """{name: kind} for every variable occurring in node. A name may not stand for two kinds."""
    out = {}
    for n in walk(node):
        if n[0] in 'VSCB':
            kind = 'C' if n[0] in 'CB' else n[0]
            if out.get(n[1], kind) != kind:
                raise Rejected(f"variable {n[1]} used as two kinds")
            out[n[1]] = kind
    return out


def loose_holes(node, depth=0):
    """Holes not bound by a binder inside node (indices relative to node's top)."""
    k = node[0]
    if k == 'H':
        return {node[1] - depth} if node[1] >= depth else set()
    if k == 'P':
        d = depth + 1 if is_binder(node) else depth
        s = set()
        for c in node[1]:
            s |= loose_holes(c, d if c != BINDER else depth)
        return s
    if k in 'CU':
        return loose_holes(node[-1], depth)
    if k == 'T':
        out = set()
        for a in node[1]:
            out |= loose_holes(a, depth)
        return out
    if k == 'F':
        out = set()
        for a in node[2]:
            out |= loose_holes(a, depth)
        return out
    return set()


def fill(ctx, t, depth=0):
    """Fill the holes of index `depth` (relative) in ctx with the closed term t; holes beyond move in by one."""
    k = ctx[0]
    if k == 'H':
        if ctx[1] == depth:
            return t
        if ctx[1] > depth:
            return ('H', ctx[1] - 1)
        return ctx
    if k == 'P':
        d = depth + 1 if is_binder(ctx) else depth
        return P(fill(c, t, d) if c != BINDER else c for c in ctx[1])
    if k == 'C':
        return ('C', ctx[1], fill(ctx[2], t, depth))
    if k == 'T':
        return ('T', tuple(fill(a, t, depth) for a in ctx[1]))
    if k == 'U':
        return ('U', fill(ctx[1], t, depth))
    if k == 'F':
        return ('F', ctx[1], tuple(fill(a, t, depth) for a in ctx[2]))
    return ctx


def subst(node, s):
    """Apply substitution s (values are canonical patterns in the outer proof's variables)."""
    k = node[0]
    if k in 'AH':
        return node
    if k == 'V':
        return s[node[1]] if node[1] in s else node
    if k == 'B':
        return s[node[1]] if node[1] in s else node
    if k == 'C':
        arg = subst(node[2], s)
        if node[1] in s:
            return apply_ctx(s[node[1]], arg)
        return ('C', node[1], arg)
    if k == 'T':
        return ('T', tuple(subst(a, s) for a in node[1]))
    if k == 'S':
        raise Rejected("a spread variable may only stand among the children of a placement")
    if k == 'U':
        return ('U', subst(node[1], s))
    if k == 'F':
        return ('F', node[1], tuple(subst(a, s) for a in node[2]))
    out = []
    for c in node[1]:
        if c[0] == 'S' and c[1] in s:
            out.extend(s[c[1]])
        else:
            out.append(subst(c, s))
    return P(out)


def apply_ctx(val, arg):
    """Fill a context value with its argument(s): P[a] or P[a1, ..., an] (curried: the last is _0)."""
    args = arg[1] if arg[0] == 'T' else (arg,)
    for a in args:
        if loose_holes(a):
            raise Rejected("a context may only be filled with closed terms")
    out = val
    for a in reversed(args):
        out = fill(out, a)
    return canon(out)


def ctx_arity(nodes):
    """{context variable: number of arguments} over the given patterns (a bare use counts as one)."""
    out, bare = {}, set()
    for x in nodes:
        for n in walk(x):
            if n[0] == 'C':
                k = len(n[2][1]) if n[2][0] == 'T' else 1
                if out.get(n[1], k) != k:
                    raise Rejected(f"context {n[1]} used with {out[n[1]]} and {k} arguments")
                out[n[1]] = k
            elif n[0] == 'B':
                bare.add(n[1])
    for b in bare:
        if out.setdefault(b, 1) != 1:
            raise Rejected(f"context {b} is used bare and with {out[b]} arguments")
    return out


def occurs(name, node):
    return any(n[0] in 'VSCB' and n[1] == name for n in walk(node))


def role_petals(node):
    """A merge whose petals include a role mark (it would plant the mark among another placement's)."""
    return node[0] == 'U' and node[1][0] == 'P' and any(is_role(c) for c in node[1][1])


def ground(node):
    """A ground placement: no variables, holes, merges of opaque terms, or defined functions."""
    return not any(n[0] in 'VSCBHUF' for n in walk(node))


class Rule:
    """A rule of space, a logic or library rule, or a checked theorem (usable as a rule).

    A hypothesis is a pattern (cite an earlier line), or a rule-premise ('R', [hyps], concl): cite a checked
    theorem (or a rule without fresh variables) whose statement is that derived rule, optionally followed by
    extra hypotheses that are lines of the current proof: T[l3, l5]."""

    def __init__(self, name, hyps, concl, layer, fresh=(), proof=None, uses=None, source=None, dv=()):
        self.name, self.layer = name, layer
        self.hyps = [canon_hyp(h) for h in hyps]
        self.concl = canon(concl)
        self.fresh = set(fresh)
        self.dv = frozenset(frozenset(p) for p in dv)       # disjoint pairs: their values share no variable
        self.proof, self.source = proof, source
        self.uses = uses if uses is not None else {name}        # axioms this rests on (theorems fill it)
        vs = {}
        for x in self.patterns():
            for v, kind in variables(x).items():
                if vs.get(v, kind) != kind:
                    raise Rejected(f"{name}: variable {v} used as two kinds")
                vs[v] = kind
        self.vars = vs
        self.arity = ctx_arity(self.patterns())
        for f in self.fresh:
            if f not in vs:
                raise Rejected(f"{name}: fresh variable {f} does not occur")
        for p in self.dv:
            if len(p) != 2 or any(v not in vs or vs[v] != 'V' for v in p):
                raise Rejected(f"{name}: a disjoint pair must be two term variables of the rule")
        for x in self.patterns():
            if loose_holes(x):
                raise Rejected(f"{name}: a statement has a loose hole")

    def patterns(self):
        out = []
        for h in self.hyps:
            if h[0] == 'R':
                out += h[1] + [h[2]]
            else:
                out.append(h)
        return out + [self.concl]


def canon_hyp(h):
    if h[0] == 'R':
        return ('R', [canon(x) for x in h[1]], canon(h[2]))
    return canon(h)


BUILTIN = {}


def chain(n):
    x = P([])
    for _ in range(n):
        x = P([x])
    return x


def unfold(node):
    """The pure placement a ground term stands for: a mark is 𝒩 placed (src/docs/N.md), here the placement
    (() (c1 (c2 (... )))) built from its name's character codes as chains: one-to-one on names."""
    k = node[0]
    if k == 'A':
        tail = P([])
        for ch in reversed(node[1]):
            tail = P([chain(ord(ch)), tail])
        return P([P([]), tail, P([P([P([])])])])       # a fixed third petal keeps marks apart from data
    if k == 'P':
        return P(unfold(c) for c in node[1])
    raise Rejected("only ground placements unfold")


def builtin_distinct(s):
    """Two ground placements whose unfoldings differ are not equal (finite placements: decidable)."""
    a, b = s.get('A'), s.get('B')
    if a is None or b is None or set(s) != {'A', 'B'}:
        raise Rejected("distinct takes exactly A and B")
    if not (isinstance(a, tuple) and isinstance(b, tuple)):
        raise Rejected("distinct takes two placements, not lists")
    if not (ground(a) and ground(b)):
        raise Rejected("distinct needs ground placements")
    if unfold(a) == unfold(b):
        raise Rejected("distinct: the placements are equal")
    return app('not', [app('eq', [a, b])])


BUILTIN['distinct'] = builtin_distinct


class Reads:
    """Canonical forms, holes and variables of the nodes met in one proof, each node read once.

    Nodes are immutable tuples, so a node's canonical form, whether it holds a hole, and its variables
    never change; they are remembered by identity (the node is kept alive with its entry) for the length
    of one proof. A canonical node is returned as itself, so lines that share it compare quickly."""

    def __init__(self):
        self.c, self.h, self.v = {}, {}, {}

    def canon(self, x):
        e = self.c.get(id(x))
        if e is not None and e[0] is x:
            return e[1]
        if x[0] == 'P':
            kids = [self.canon(c) for c in x[1]]
            y = P(kids)
            if y == x:
                y = x
        elif x[0] in 'CTUF':
            y = canon(x)
        else:
            y = x
        self.c[id(x)] = (x, y)
        return y

    def has_hole(self, x):
        e = self.h.get(id(x))
        if e is not None and e[0] is x:
            return e[1]
        k = x[0]
        if k == 'H':
            r = True
        elif k == 'P':
            r = any(self.has_hole(c) for c in x[1])
        elif k == 'C' or k == 'U':
            r = self.has_hole(x[-1])
        elif k == 'T':
            r = any(self.has_hole(a) for a in x[1])
        elif k == 'F':
            r = any(self.has_hole(a) for a in x[2])
        else:
            r = False
        self.h[id(x)] = (x, r)
        return r

    def loose(self, x):
        return loose_holes(x) if self.has_hole(x) else set()

    def names(self, x):
        """The names of the variables occurring in x."""
        e = self.v.get(id(x))
        if e is not None and e[0] is x:
            return e[1]
        k = x[0]
        if k in 'VSB':
            r = frozenset([x[1]])
        elif k == 'C':
            r = frozenset([x[1]]) | self.names(x[2])
        elif k == 'P' or k == 'T':
            r = frozenset().union(*(self.names(c) for c in x[1])) if x[1] else frozenset()
        elif k == 'U':
            r = self.names(x[1])
        elif k == 'F':
            r = frozenset().union(*(self.names(a) for a in x[2])) if x[2] else frozenset()
        else:
            r = frozenset()
        self.v[id(x)] = (x, r)
        return r


def check_theorem(thm_name, hyps, concl, steps, rules, dv=()):
    """steps: list of (label, rule_name, subst_dict, refs). Returns the set of axioms used.

    subst_dict values: patterns (for V, and for C with holes) or lists of patterns (for S).
    dv: the theorem's disjoint pairs, which may name variables of the proof that the statement does not
    use. A step by a rule with a disjoint pair (a, b) needs every variable of a's value and every variable
    of b's value to be different and declared disjoint here (Metamath's condition on substitution)."""
    rd = Reads()
    thm_dv = frozenset(frozenset(p) for p in dv)
    if any(h[0] == 'R' for h in hyps):
        raise Rejected(f"{thm_name}: a theorem's hypotheses are statements; [.. |- ..] premises belong to rules")
    hyps = [canon(h) for h in hyps]
    concl = canon(concl)
    lines = {f"h{i+1}": h for i, h in enumerate(hyps)}
    statement_vars = set()
    for x in hyps + [concl]:
        statement_vars |= set(variables(x))
    uses = set()
    last = None
    for label, rname, sraw, refs in steps:
        if label in lines:
            raise Rejected(f"{thm_name}: line {label} defined twice")
        if rname in BUILTIN:
            if refs:
                raise Rejected(f"{thm_name}/{label}: {rname} takes no lines")
            if any(not isinstance(v, tuple) for v in sraw.values()):
                raise Rejected(f"{thm_name}/{label}: {rname} takes placements, not lists")
            s = {k: canon(v) for k, v in sraw.items()}
            out = BUILTIN[rname](s)
            uses.add(f"builtin.{rname}")
            lines[label] = out
            last = out
            continue
        rule = rules.get(rname)
        if rule is None:
            raise Rejected(f"{thm_name}/{label}: unknown rule {rname}")
        if set(sraw) != set(rule.vars):
            missing, extra = set(rule.vars) - set(sraw), set(sraw) - set(rule.vars)
            raise Rejected(f"{thm_name}/{label}: {rname} needs exactly its variables"
                           f"{' (missing ' + ', '.join(sorted(missing)) + ')' if missing else ''}"
                           f"{' (extra ' + ', '.join(sorted(extra)) + ')' if extra else ''}")
        s = {}
        for v, kind in rule.vars.items():
            val = sraw[v]
            if kind == 'S':
                if not isinstance(val, list):
                    raise Rejected(f"{thm_name}/{label}: {v} is a spread variable; give a list {{...}}")
                s[v] = [rd.canon(x) for x in val]
                for x in s[v]:
                    if not isinstance(x, tuple) or x[0] == 'T' or is_role(x) or role_petals(x):
                        raise Rejected(f"{thm_name}/{label}: {v} holds something that is not a petal")
                    if rd.loose(x):
                        raise Rejected(f"{thm_name}/{label}: {v} has a loose hole")
            else:
                if isinstance(val, list):
                    raise Rejected(f"{thm_name}/{label}: {v} is not a spread variable")
                if not isinstance(val, tuple) or val[0] in 'SUT' or is_role(val):
                    raise Rejected(f"{thm_name}/{label}: the value of {v} must be one term "
                                   f"(not a spread, a merge, a tuple or a role mark)")
                s[v] = rd.canon(val)
                if kind == 'V' and rd.loose(s[v]):
                    raise Rejected(f"{thm_name}/{label}: {v} has a loose hole")
                if kind == 'C' and rd.loose(s[v]) - set(range(rule.arity.get(v, 1))):
                    raise Rejected(f"{thm_name}/{label}: context {v} may bind only its own holes")
        for f in rule.fresh:
            val = s[f]
            single = (rule.vars[f] == 'V' and val[0] == 'V') or (rule.vars[f] == 'S' and len(val) == 1 and val[0][0] == 'S')
            if not single:
                raise Rejected(f"{thm_name}/{label}: {f} must be a fresh variable of the proof")
            name = val[1] if rule.vars[f] == 'V' else val[0][1]
            if name in statement_vars:
                raise Rejected(f"{thm_name}/{label}: fresh {name} occurs in the theorem's statement")
            for other, oval in s.items():
                if other == f:
                    continue
                for x in (oval if isinstance(oval, list) else [oval]):
                    if name in rd.names(x):
                        raise Rejected(f"{thm_name}/{label}: fresh {name} occurs in the value of {other}")
        for pair in rule.dv:
            a, b = sorted(pair)
            for u in rd.names(s[a]):
                for w in rd.names(s[b]):
                    if u == w:
                        raise Rejected(f"{thm_name}/{label}: {rname} needs {a} and {b} disjoint; both hold {u}")
                    if frozenset((u, w)) not in thm_dv:
                        raise Rejected(f"{thm_name}/{label}: {rname} needs {u} and {w} declared disjoint")
        if len(refs) != len(rule.hyps):
            raise Rejected(f"{thm_name}/{label}: {rname} takes {len(rule.hyps)} premises, got {len(refs)}")
        extra_lines = []
        for i, (h, r) in enumerate(zip(rule.hyps, refs)):
            if h[0] == 'R':
                tname, extras = r if isinstance(r, tuple) else (r, [])
                t = rules.get(tname)
                if t is None:
                    raise Rejected(f"{thm_name}/{label}: premise {i+1} of {rname} needs a checked theorem; no {tname}")
                if t.fresh:
                    raise Rejected(f"{thm_name}/{label}: {tname} has fresh variables; it is not a derived rule")
                for e in extras:
                    if e not in lines:
                        raise Rejected(f"{thm_name}/{label}: no line {e}")
                    extra_lines.append(lines[e])
                for pair in t.dv:                        # the theorem is used as it stands: its pairs hold here
                    if frozenset(pair) not in thm_dv:
                        a, b = sorted(pair)
                        raise Rejected(f"{thm_name}/{label}: {tname} needs {a} and {b} declared disjoint")
                want_h = [subst(x, s) for x in h[1]] + [lines[e] for e in extras]
                want_c = subst(h[2], s)
                if t.hyps != want_h or t.concl != want_c:
                    raise Rejected(f"{thm_name}/{label}: {tname} is not premise {i+1} of {rname}\n"
                                   f"   needed {', '.join(show(x) for x in want_h)} |- {show(want_c)}\n"
                                   f"   {tname:6s} {', '.join(show(x) if x[0] != 'R' else '[..]' for x in t.hyps)} |- {show(t.concl)}")
                uses |= t.uses
                continue
            if isinstance(r, tuple):
                raise Rejected(f"{thm_name}/{label}: premise {i+1} of {rname} is a line, not a theorem")
            if r not in lines:
                raise Rejected(f"{thm_name}/{label}: no line {r}")
            want = subst(h, s)
            if want != lines[r]:
                raise Rejected(f"{thm_name}/{label}: line {r} is not hypothesis {i+1} of {rname}\n"
                               f"   needed {show(want)}\n   line   {show(lines[r])}")
        for f in rule.fresh:
            val = s[f]
            name = val[1] if rule.vars[f] == 'V' else val[0][1]
            for x in extra_lines:
                if occurs(name, x):
                    raise Rejected(f"{thm_name}/{label}: fresh {name} occurs in an extra hypothesis")
        out = subst(rule.concl, s)
        if rd.loose(out):
            raise Rejected(f"{thm_name}/{label}: the result has a loose hole")
        lines[label] = out
        last = out
        uses |= rule.uses
    if last != concl:
        raise Rejected(f"{thm_name}: the last line is not the statement\n   statement {show(concl)}\n   last line {show(last) if last else '—'}")
    return uses


# ---- a compact printer (the serializer has the full set) ----
def unapp(node):
    """(label, args) if node is a labelled application, else None."""
    if node[0] != 'P':
        return None
    labels = [c for c in node[1] if c[0] == 'A' and not is_role(c)]
    if len(labels) != 1:
        return None
    rest = [c for c in node[1] if c != labels[0]]
    args = {}
    for c in rest:
        if c[0] != 'P' or len(c[1]) != 2:
            return None
        roles = [x for x in c[1] if is_role(x)]
        if len(roles) != 1:
            return None
        i = int(roles[0][1][1:])
        other = [x for x in c[1] if x != roles[0]]
        if i in args or len(other) != 1:
            return None
        args[i] = other[0]
    if sorted(args) != list(range(1, len(args) + 1)):
        return None
    return labels[0][1], [args[i] for i in range(1, len(args) + 1)]


def show(node):
    k = node[0]
    if k in 'AVB':
        return node[1]
    if k == 'S':
        return node[1] + '...'
    if k == 'H':
        return f"_{node[1]}"
    if k == 'C':
        a = node[2]
        return f"{node[1]}[{', '.join(show(x) for x in a[1]) if a[0] == 'T' else show(a)}]"
    if k == 'U':
        return show(node[1]) + '*'
    if k == 'F':
        return node[1] + '(' + ', '.join(show(a) for a in node[2]) + ')'
    u = unapp(node)
    if u is not None:
        name, args = u
        return name + ('(' + ', '.join(show(a) for a in args) + ')' if args else '()')
    return '(' + ' '.join(show(c) for c in node[1]) + ')'
