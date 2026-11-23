"""Export set.mm's translation into N1 as an n1-export-v2 stream, for the independent Swift kernel.

  python3 -B tactics/export_mm.py SET.MM OUT [--upto LABEL] [--only LABEL ...]

What it writes is what `import_mm.run` hands to kernel.py, in the same order:
  - the rules mm.dummy.wff, mm.dummy.class, mm.dummy.setvar (fresh X) and mm.restate, and
    mm.dummy.<type> for any other typecode of a floating hypothesis (set.mm has none);
  - then set.mm's assertions in database order: each $a an axiom (layer metamath), each $p a theorem
    with its translated proof (Database.steps), its disjoint pairs (Database.statement) and the pairs
    its proof may use, dummies included (Database.dv_all).
It never calls kernel.py's checker, so the export is the importer's translation, not kernel.py's
verdict. A theorem the importer cannot translate is left out and listed.

n1-export-v1 (n1.py export) repeats whole trees in every substitution, which for set.mm would be many
gigabytes. n1-export-v2 is a line stream in which every node is written once and then cited by number:

  n1-export-v2                      the first line
  meta "key" "value"                provenance, no meaning for the kernel
  A "name" | V "name" | S "name" | B "name" | H k | U i | C "name" i | F "name" i... | T i... | P i...
                                    a node (the forms of n1-export-v1); it gets the next number
  axiom "name" "layer"  |  theorem "name"        a rule starts; its statement's nodes come before it
  hyp i  |  premise c h...          a hypothesis: a line, or a rule-premise [h... |- c]
  concl i
  fresh "X"...                      the fresh variables (at most one record)
  dv "a" "b"                        a disjoint pair of the statement
  pdv "a" "b"                       a disjoint pair the proof may use (theorems)
  step "label" "rule"               a proof step, followed by its values and then its references:
  val "X" i  |  vals "Xs" i...      the value of a variable: one node, or a spread's petals
  ref "label"  |  thm "name" "line"...   a cited line, or a theorem discharging a rule-premise
  end                               the rule ends; a theorem is checked here

Numbers are dense. A node outside a rule block is global: it can be cited until the end. A node
inside a theorem block belongs to that proof: it can cite global nodes and the proof's earlier nodes,
and after `end` its number is given again. Names are JSON strings; fields are separated by one space.
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import import_mm                                    # noqa: E402
from import_mm import Rejected                      # noqa: E402

FORMAT = 'n1-export-v2'


class Stream:
    """The records of an n1-export-v2 stream. Nodes are hash-consed: into the global table while a
    statement is written, into the current proof's table while its steps are written."""

    def __init__(self, f):
        self.f, self.out = f, []
        self.table = {}           # global: node key -> number
        self.local = None         # the current proof's: node key -> number
        self.count = 0            # numbers given: the global table's, then the current proof's
        self.nglobal = 0
        self.memo = {}            # id(object) -> (object, number), for the statement or proof being written
        self.quoted = {}
        self.local_total = 0
        self.local_max = 0
        self.records = 0

    def emit(self, rec):
        self.out.append(rec)
        if len(self.out) >= 100000:
            self.flush()

    def flush(self):
        if self.out:
            self.records += len(self.out)
            self.f.write('\n'.join(self.out))
            self.f.write('\n')
            self.out = []

    def q(self, name):
        s = self.quoted.get(name)
        if s is None:
            s = self.quoted[name] = json.dumps(name, ensure_ascii=False)
        return s

    def node(self, x):
        e = self.memo.get(id(x))
        if e is not None and e[0] is x:
            return e[1]
        k = x[0]
        if k == 'P':
            key = ('P', tuple(self.node(c) for c in x[1]))
        elif k in 'AVSB':
            key = (k, x[1])
        elif k == 'H':
            key = ('H', x[1])
        elif k == 'U':
            key = ('U', self.node(x[1]))
        elif k == 'C':
            key = ('C', x[1], self.node(x[2]))
        elif k == 'F':
            key = ('F', x[1], tuple(self.node(a) for a in x[2]))
        elif k == 'T':
            key = ('T', tuple(self.node(a) for a in x[1]))
        else:
            raise ValueError(f"not a node: {x!r}")
        i = self.table.get(key)
        if i is None and self.local is not None:
            i = self.local.get(key)
        if i is None:
            i = self.count
            self.count += 1
            if self.local is None:
                self.table[key] = i
                self.nglobal = self.count
            else:
                self.local[key] = i
            self.emit(self.record(key))
        self.memo[id(x)] = (x, i)
        return i

    def record(self, key):
        k = key[0]
        if k == 'P' or k == 'T':
            return ' '.join([k] + [str(c) for c in key[1]])
        if k in 'AVSB':
            return f"{k} {self.q(key[1])}"
        if k == 'H':
            if not isinstance(key[1], int) or key[1] < 0:
                raise ValueError(f"a hole's index is a natural number: {key[1]!r}")
            return f"H {key[1]}"
        if k == 'U':
            return f"U {key[1]}"
        if k == 'C':
            return f"C {self.q(key[1])} {key[2]}"
        return ' '.join(['F', self.q(key[1])] + [str(c) for c in key[2]])

    def rule(self, name, layer, hyps, concl, fresh=(), dv=(), proof_dv=None, steps=None):
        """An axiom (steps None) or a theorem: its statement's nodes, its records, its proof."""
        self.memo = {}
        hs = []
        for h in hyps:
            if h[0] == 'R':
                hs.append('premise ' + ' '.join(str(self.node(x)) for x in [h[2]] + list(h[1])))
            else:
                hs.append(f"hyp {self.node(h)}")
        c = self.node(concl)
        self.emit(f"theorem {self.q(name)}" if steps is not None else f"axiom {self.q(name)} {self.q(layer)}")
        for h in hs:
            self.emit(h)
        self.emit(f"concl {c}")
        if fresh:
            self.emit(' '.join(['fresh'] + [self.q(v) for v in sorted(fresh)]))
        for p in sorted(tuple(sorted(p)) for p in dv):
            self.emit('dv ' + ' '.join(self.q(v) for v in p))
        if proof_dv is not None:
            for p in sorted({tuple(sorted(p)) for p in proof_dv}):
                self.emit('pdv ' + ' '.join(self.q(v) for v in p))
        if steps is not None:
            self.local = {}
            for lab, rn, sub, refs in steps:
                vals = []
                for v in sorted(sub):
                    x = sub[v]
                    if isinstance(x, list):
                        vals.append(' '.join(['vals', self.q(v)] + [str(self.node(y)) for y in x]))
                    else:
                        vals.append(f"val {self.q(v)} {self.node(x)}")
                self.emit(f"step {self.q(lab)} {self.q(rn)}")
                for r in vals:
                    self.emit(r)
                for r in refs:
                    if isinstance(r, tuple):
                        self.emit(' '.join(['thm', self.q(r[0])] + [self.q(e) for e in r[1]]))
                    else:
                        self.emit(f"ref {self.q(r)}")
            n = len(self.local)
            self.local_total += n
            self.local_max = max(self.local_max, n)
            self.local = None
            self.count = self.nglobal
        self.memo = {}
        self.emit('end')


def export(path, out, upto=None, only=None):
    t0 = time.time()
    db = import_mm.Database()
    db.read(path, upto)
    db.index()
    keep = db.cone(only) if only else None
    axioms = theorems = nsteps = 0
    skipped = []
    with open(out, 'w', encoding='utf-8') as f:
        s = Stream(f)
        s.emit(FORMAT)
        s.emit(f'meta "source" {s.q(os.path.basename(path))}')
        s.emit(f'meta "sha256" {s.q(db.digest)}')
        s.emit(f'meta "upto" {s.q(upto or "")}')
        if only:
            s.emit(f'meta "only" {s.q(" ".join(only))}')
        s.emit('meta "translation" "tactics/import_mm.py (untrusted); exported by tactics/export_mm.py"')
        helpers = list(import_mm.DUMMY.values())
        for t in sorted({st['typ'] for st in db.labels.values() if st['kind'] == 'f'} - set(import_mm.TYPES)):
            helpers.append(import_mm.Rule(f"mm.dummy.{t}", [], import_mm.app(t, [('V', 'X')]), 'metamath',
                                          fresh=['X']))       # as import_mm.run: a dummy rule for every typecode
        for r in helpers:
            s.rule(r.name, r.layer, r.hyps, r.concl, fresh=r.fresh, dv=[tuple(p) for p in r.dv])
            axioms += 1
        for label in db.order:
            if keep is not None and label not in keep:
                continue
            st = db.labels[label]
            name = db.rule_name(label)
            try:
                if st['kind'] == 'a':
                    hyps, concl, dv = db.statement(label)
                    s.rule(name, 'metamath', hyps, concl, dv=dv)
                    axioms += 1
                    continue
                hyps, concl, steps = db.steps(label)
                _, _, dv = db.statement(label)
                pdv = db.dv_all(st)
            except (Rejected, KeyError, IndexError, ValueError) as e:
                skipped.append((label, str(e).split('\n')[0][:300]))
                print(f"  not translated: {label}: {skipped[-1][1]}")
                continue
            s.rule(name, None, hyps, concl, dv=dv, proof_dv=pdv, steps=steps)
            theorems += 1
            nsteps += len(steps)
            if theorems % 5000 == 0:
                print(f"  {theorems} theorems, {nsteps} steps, {time.time() - t0:.0f}s (at {label})", flush=True)
        s.flush()
    size = os.path.getsize(out)
    print(f"exported {axioms} axioms and {theorems} theorems ({nsteps} steps) to {out}: {s.records} records, "
          f"{size / 1e6:.1f} MB; nodes: {s.nglobal} global, {s.local_total} in proofs (at most {s.local_max} "
          f"in one); {len(skipped)} not translated; {time.time() - t0:.0f}s")
    return dict(axioms=axioms, theorems=theorems, steps=nsteps, skipped=skipped, digest=db.digest)


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('database')
    ap.add_argument('out')
    ap.add_argument('--upto')
    ap.add_argument('--only', nargs='*')
    a = ap.parse_args()
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    r = export(a.database, a.out, a.upto, a.only)
    sys.exit(1 if r['skipped'] else 0)
