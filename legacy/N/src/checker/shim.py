#!/usr/bin/env python3
"""Stage-1 shim: load .n modules with the existing Python loader and hand the kernel's inputs to Bend.

The shim is NOT trusted logic. It (1) parses .n text with src/lang/syntax.py and loads modules with
src/lang/n1.py's World (loader-level checks: declared marks, duplicate names, inductive rule generation),
(2) records every call World.add makes into the kernel's check_theorem, together with the Python
verdict and the time spent in the kernel, and (3) serializes those inputs as a flat stream of U32 words
that src/checker/check.bend decodes and checks on its own.

Nothing here edits kernel.py, n1.py or check.py: it wraps n1.check_theorem at import time only.
"""
import glob
import os
import struct
import sys
import time

SRC = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(SRC)
LANG = os.path.join(SRC, 'lang')
sys.path.insert(0, LANG)
import kernel                      # noqa: E402
import n as n1mod                 # noqa: E402
from kernel import Rejected, Rule, variables   # noqa: E402

ORIG_CHECK = kernel.check_theorem


def admit(name, hyps, concl, steps, rules, dv):
    """What World.add asks of the kernel for one theorem: check_theorem, then build it as a Rule."""
    ORIG_CHECK(name, hyps, concl, steps, rules, dv)
    stated = set()
    for x in hyps + [concl]:
        stated |= set(variables(x))
    Rule(name, hyps, concl, 'theorem', proof=steps, uses=set(), dv=[p for p in dv if set(p) <= stated])


class Recorder:
    """Wraps n1.check_theorem; records (rules-so-far, theorem inputs, python verdict, kernel seconds)."""

    def __init__(self):
        self.events = []          # ('rule', Rule) | ('thm', dict)
        self.seen = set()
        self.check_mode = lambda name: True

    def sync_rules(self, rules):
        for rname, r in rules.items():
            if rname not in self.seen:
                self.seen.add(rname)
                self.events.append(('rule', r))

    def __call__(self, name, hyps, concl, steps, rules, dv=()):
        self.sync_rules(rules)
        t0 = time.perf_counter()
        try:
            admit(name, hyps, concl, steps, rules, dv)
            ok = True
        except Rejected:
            ok = False
        dt = time.perf_counter() - t0
        thm = dict(module=getattr(self, 'module', None), name=name, hyps=list(hyps), concl=concl, steps=list(steps), dv=list(dv), ok=ok, secs=dt,
                   check=self.check_mode(name), nrules=len(rules), rules_ref=rules)
        self.seen.add(name)        # Bend builds the theorem's rule itself (if it accepts it)
        self.events.append(('thm', thm))
        if not ok:
            ORIG_CHECK(name, hyps, concl, steps, rules, dv)   # re-raise the kernel's rejection to the loader
        return set()


CURRENT = [None]
_ORIG_ADD = n1mod.World.add


def _add(self, module, item):
    if CURRENT[0] is not None:
        CURRENT[0].module = module
    return _ORIG_ADD(self, module, item)


n1mod.World.add = _add


def install(rec):
    CURRENT[0] = rec
    n1mod.check_theorem = rec


# ---------------- jobs ----------------

def lib_job():
    rec = Recorder()
    install(rec)
    w = n1mod.World(quiet=True)
    failed = []
    for name in w.library.names():
        try:
            w.load(name)
        except Exception as e:
            failed.append((name, str(e).splitlines()[0][:160]))
    jobs = [dict(kind='lib', name='lib (all modules, one world)', events=rec.events, failed=failed, world=w)]
    # a module that does not load beside the others (its theorem names clash) is loaded alone
    for name, why in failed:
        rec = Recorder()
        install(rec)
        w = n1mod.World(quiet=True)
        err = []
        try:
            w.load(name)
        except Exception as e:
            err.append((name, str(e).splitlines()[0][:160]))
        evs = []
        for k, x in rec.events:
            if k == 'thm' and x['module'] != name:
                if x['ok']:
                    evs.append(('rule', w.rules[x['name']]))
                continue
            evs.append((k, x))
        jobs.append(dict(kind='lib-alone', name=name, events=evs, failed=err, world=w))
    return jobs


def loop_rounds():
    """loop/ lives in the N repository: $N_LOOP, else ../N1/loop next to this checkout."""
    rounds = os.path.join(os.environ.get('N_LOOP') or os.path.join(os.path.dirname(ROOT), 'N1', 'loop'), 'rounds')
    if not os.path.isdir(rounds):
        raise SystemExit(f"{rounds} not found: set N_LOOP to the N repository's loop folder")
    return rounds


def n1_lib():
    """N1's own modules (lib/, e.g. the learner) sit next to its loop folder."""
    lib = os.path.join(os.path.dirname(os.path.dirname(loop_rounds())), 'lib')
    return [lib] if os.path.isdir(lib) else []


def bank_jobs():
    # round scratch banks: not part of the curated library; each reloads alone,
    # its theorems checked afresh (dependencies' theorems enter as rules, as in lib-alone)
    jobs = []
    for bpath in sorted(glob.glob(os.path.join(loop_rounds(), '*', 'banks', '*.n'))):
        name = os.path.basename(bpath)[:-2]
        rec = Recorder()
        install(rec)
        w = n1mod.World(quiet=True, roots=[os.path.dirname(bpath)] + n1_lib())
        err = []
        try:
            w.load(name)
        except Exception as e:
            err.append((name, str(e).splitlines()[0][:160]))
        evs = []
        for k, x in rec.events:
            if k == 'thm' and x['module'] != name:
                if x['ok']:
                    evs.append(('rule', w.rules[x['name']]))
                continue
            evs.append((k, x))
        jobs.append(dict(kind='bank', name=name, events=evs, failed=err, world=w))
    return jobs


def round_jobs():
    from syntax import parse_module
    from serial import numeral
    jobs = []
    for rd in sorted(glob.glob(os.path.join(loop_rounds(), '*'))):
        proved = sorted(glob.glob(os.path.join(rd, 'proved', '*.n')))
        if not proved:
            continue
        cands = os.path.join(rd, 'candidates')
        by_target = {os.path.basename(p)[:-2]: p for p in proved}
        done = set()
        for cpath in sorted(glob.glob(os.path.join(cands, '*.n'))):
            module = os.path.basename(cpath)[:-2]
            rec = Recorder()
            install(rec)
            try:
                banks = os.path.join(rd, 'banks')
                roots = [cands] + ([banks] if os.path.isdir(banks) else []) + n1_lib()
                w = n1mod.World(quiet=True, roots=roots)
                w.load(module)
            except Exception as e:
                continue
            mine = [n for n, (m, _) in w.targets.items() if m == module and n in by_target]
            if not mine:
                continue
            # theorems of lib and of the candidate module were checked already (lib job / loading);
            # in this job only the proved files' theorems are checked: earlier ones enter as rules.
            for ev in rec.events:
                pass
            prefix = len(rec.events)
            rec.check_mode = lambda name: True
            failed = []
            files = []
            for tname in mine:
                path = by_target[tname]
                text = open(path).read()
                try:
                    mod = parse_module(text, numeral)
                    own = {it['name'] for it in mod['items']}
                    if any(n in w.rules or n in w.targets for n in own):
                        # the candidate module already holds these theorems under the same names:
                        # check the proved file's copy under fresh names (names are not semantics)
                        mod['items'] = [rename_item(it, own) for it in mod['items']]
                    for item in mod['items']:
                        w.add(module, item)
                    files.append((tname, True))
                except Exception as e:
                    files.append((tname, False))
                    failed.append((tname, str(e).splitlines()[0][:160]))
                done.add(tname)
            evs = []
            for i, (k, x) in enumerate(rec.events):
                if i < prefix and k == 'thm':
                    if x['ok']:
                        evs.append(('rule', w.rules[x['name']]))
                    continue
                evs.append((k, x))
            jobs.append(dict(kind='round', name=os.path.basename(rd) + '/' + module, events=evs,
                             failed=failed, files=files, world=w))
        missing = sorted(set(by_target) - done)
        if missing:
            jobs.append(dict(kind='orphan', name=os.path.basename(rd), events=[], failed=[(m, 'no candidate module states this target') for m in missing], files=[]))
    return jobs


def rename_item(it, own, suffix='.golden'):
    it = dict(it)
    it['name'] = it['name'] + suffix
    if 'steps' in it:
        new = []
        for label, rname, sub, refs in it['steps']:
            rname = rname + suffix if rname in own else rname
            refs = [((r[0] + suffix if r[0] in own else r[0]), r[1]) if isinstance(r, tuple)
                    else (r + suffix if r in own else r) for r in refs]
            new.append((label, rname, sub, refs))
        it['steps'] = new
    return it


def rules_at(thm):
    import itertools
    return dict(itertools.islice(thm['rules_ref'].items(), thm['nrules']))


# ---------------- serialization: a stream of U32 words ----------------

ROLE_BASE = 0x40000000
FIXED = ['all', 'not', 'eq', 'A', 'B', 'distinct']


class Names:
    def __init__(self):
        self.ids = {n: i for i, n in enumerate(FIXED)}
        self.order = list(FIXED)
        self.roles = set()

    def __call__(self, name):
        if name.startswith('#') and name[1:].isdigit():
            self.roles.add(name)
            return ROLE_BASE + int(name[1:])
        if name not in self.ids:
            self.ids[name] = len(self.order)
            self.order.append(name)
        return self.ids[name]


class Enc:
    def __init__(self, names):
        self.w = []
        self.nm = names
        self.marks = set()

    def term(self, x):
        w, k = self.w, x[0]
        if k == 'A':
            self.marks.add(x[1])
            w += [0, self.nm(x[1])]
        elif k == 'P':
            w += [1, len(x[1])]
            for c in x[1]:
                self.term(c)
        elif k == 'V':
            w += [2, self.nm(x[1])]
        elif k == 'S':
            w += [3, self.nm(x[1])]
        elif k == 'C':
            w += [4, self.nm(x[1])]
            self.term(x[2])
        elif k == 'T':
            w += [5, len(x[1])]
            for a in x[1]:
                self.term(a)
        elif k == 'B':
            w += [6, self.nm(x[1])]
        elif k == 'H':
            w += [7, x[1]]
        elif k == 'U':
            w += [8]
            self.term(x[1])
        elif k == 'F':
            w += [9, self.nm(x[1]), len(x[2])]
            for a in x[2]:
                self.term(a)
        else:
            raise ValueError(k)

    def hyp(self, h):
        if h[0] == 'R':
            self.w += [1, len(h[1])]
            for x in h[1]:
                self.term(x)
            self.term(h[2])
        else:
            self.w += [0]
            self.term(h)

    def pairs(self, dv):
        ps = [tuple(sorted(p)) for p in dv]
        self.w.append(len(ps))
        for p in ps:
            if len(p) == 2:
                self.w += [self.nm(p[0]), self.nm(p[1])]
            else:                      # a one-element "pair" (x, x)
                self.w += [self.nm(p[0]), self.nm(p[0])]

    def rule(self, r):
        self.w += [1, self.nm(r.name), len(r.hyps)]
        for h in r.hyps:
            self.hyp(h)
        self.term(r.concl)
        self.w.append(len(r.fresh))
        self.w += [self.nm(f) for f in sorted(r.fresh)]
        self.pairs(r.dv)

    def thm(self, t, steps=None, concl=None, hyps=None):
        steps = t['steps'] if steps is None else steps
        concl = t['concl'] if concl is None else concl
        hyps = t['hyps'] if hyps is None else hyps
        self.w += [2, self.nm(t['name']), len(hyps)]
        for i, h in enumerate(hyps):
            self.w.append(self.nm(f"h{i+1}"))
            self.hyp(h)
        self.term(concl)
        self.pairs(t['dv'])
        self.w.append(len(steps))
        for label, rname, sub, refs in steps:
            self.w += [self.nm(label), self.nm(rname), len(sub)]
            for v, val in sub.items():
                self.w.append(self.nm(v))
                if isinstance(val, list):
                    self.w += [1, len(val)]
                    for x in val:
                        self.term(x)
                else:
                    self.w.append(0)
                    self.term(val)
            self.w.append(len(refs))
            for r in refs:
                if isinstance(r, tuple):
                    self.w += [1, self.nm(r[0]), len(r[1])] + [self.nm(e) for e in r[1]]
                else:
                    self.w += [0, self.nm(r)]

    def reset(self):
        self.w.append(3)               # forget every rule: the next job starts empty

    def names_table(self):
        """Character codes of every mark name (for `distinct`'s unfolding)."""
        ents = [(self.nm(n), n) for n in sorted(self.marks)]
        out = [len(ents)]
        for i, n in ents:
            out += [i, len(n)] + [ord(c) for c in n]
        return out


def write_stream(path, enc):
    words = enc.names_table() + enc.w + [0]
    with open(path, 'wb') as f:
        f.write(struct.pack(f'<{len(words)}I', *words))
    return len(words)
