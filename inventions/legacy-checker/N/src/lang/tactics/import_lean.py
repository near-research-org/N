"""Import Lean declarations into N1: named facts (layer `import`) when the full package passed Lean's check, else targets.

Reads an N1 package made by `n import lean` (terms.n or terms.n.gz, manifest.json, checks/receipt.json) and
writes lib/<module>.n with the original package and receipt references. The full package preserves
the Lean proof data. This renderer is lossy: it drops universe levels, string contents and distinctions
between names. A successful receipt for the full package does not certify this projection.

Schematic rendering of Lean's kernel terms into placements:
  const c        the mark lean:c                      (sanitized name)
  app f a        lean.app(f, a)
  forallE t b    lean.pi(t, all(b))                   (b's bound variable is the hole _0: Lean and N1 both
  lam t b        lean.lam(t, all(b))                   use de Bruijn indices, so bvar k is _k)
  letE t v b     lean.let(t, v, all(b))
  bvar k         _k
  sort u         lean.sort
  lit n / s      lean.nat(n-as-numeral) / lean.str
  mdata e        e  (metadata dropped)
  proj s i e     lean.proj(lean:s, i-as-numeral, e)
Usage: python3 -B tactics/import_lean.py PACKAGE_DIR MODULE_NAME
"""
import gzip
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
from kernel import P, app, show          # noqa: E402
from serial import numeral               # noqa: E402
from library import module_name          # noqa: E402

SAFE = re.compile(r"[^A-Za-z0-9_.']")


def load(pkg):
    path = os.path.join(pkg, 'terms.n')
    opener = open
    if not os.path.exists(path):
        path, opener = path + '.gz', gzip.open
    tables, cur, fields = {}, None, {}
    with opener(path, 'rt') as f:
        for line in f:
            j = json.loads(line)
            if j['kind'] == 'field':
                fields[j['name']] = j['value']
            elif j['kind'] == 'table':
                cur = j['name']
                tables[cur] = {}
            elif j['kind'] == 'node':
                tables[cur][j['index']] = j['value']
    return fields, tables


class Translator:
    def __init__(self, tables):
        self.t = tables
        self.names, self.marks, self.cache = {}, set(), {}

    def name(self, ref):
        idx = int(ref['ref'].split('/')[1]) if isinstance(ref, dict) else ref
        if idx in self.names:
            return self.names[idx]
        node = self.t['names'][idx]
        c = node['constructor']
        if c == 'Lean.Name.anonymous':
            out = ''
        else:
            parent = self.name(node['arguments']['parent'])
            seg = node['arguments'].get('segment')
            seg = str(seg) if seg is not None else str(node['arguments'].get('number', node['arguments'].get('index', '')))
            out = (parent + '.' if parent else '') + seg
        self.names[idx] = out
        return out

    def mark(self, lean_name):
        m = 'lean:' + SAFE.sub('_', lean_name)
        m = m.replace(':', '_c_', 1).replace('lean_c_', 'lean_')     # marks are plain names
        self.marks.add(m)
        return ('A', m)

    def fixed(self, label):
        self.marks.add(label)
        return label

    def expr(self, ref):
        idx = int(ref['ref'].split('/')[1])
        if idx in self.cache:
            return self.cache[idx]
        node = self.t['expressions'][idx]
        c, a = node['constructor'], node['arguments']
        if c == 'Lean.Expr.bvar':
            out = ('H', int(a.get('index', a.get('deBruijnIndex', a.get('idx', 0)))))
        elif c == 'Lean.Expr.const':
            out = self.mark(self.name(a.get('name', a.get('declName'))))
        elif c == 'Lean.Expr.app':
            out = app(self.fixed('lean.app'), [self.expr(a['fn']), self.expr(a['arg'])])
        elif c in ('Lean.Expr.forallE', 'Lean.Expr.lam'):
            lab = self.fixed('lean.pi' if c.endswith('forallE') else 'lean.lam')
            self.fixed('all')
            out = app(lab, [self.expr(a.get('type', a.get('binderType'))), app('all', [self.expr(a['body'])])])
        elif c == 'Lean.Expr.letE':
            self.fixed('all')
            out = app(self.fixed('lean.let'), [self.expr(a['type']), self.expr(a['value']), app('all', [self.expr(a['body'])])])
        elif c == 'Lean.Expr.sort':
            out = P([('A', self.fixed('lean.sort'))])
        elif c == 'Lean.Expr.lit':
            v = a.get('value')
            if isinstance(v, int) or (isinstance(v, str) and v.isdigit()):
                out = app(self.fixed('lean.nat'), [numeral(int(v) + 1)])      # n is the tick n+1
            else:
                out = P([('A', self.fixed('lean.str'))])
        elif c == 'Lean.Expr.mdata':
            out = self.expr(a.get('body', a.get('expr')))
        elif c == 'Lean.Expr.proj':
            out = app(self.fixed('lean.proj'), [self.mark(self.name(a['typeName'])), numeral(int(a.get('index', a.get('idx', 0))) + 1), self.expr(a.get('body', a.get('struct')))])
        else:
            raise ValueError(f"unknown Lean expression constructor {c}")
        self.cache[idx] = out
        return out


def main(pkg, module):
    module_name(module)
    fields, tables = load(pkg)
    with open(os.path.join(pkg, 'manifest.json')) as stream:
        man = json.load(stream)
    rec_path = os.path.join(pkg, 'checks', 'receipt.json')
    status = 'no receipt supplied; full-package checking is not reported'
    receipt_hash = None
    ok = False
    if os.path.exists(rec_path):
        with open(rec_path, 'rb') as stream:
            raw_receipt = stream.read()
        receipt_hash = hashlib.sha256(raw_receipt).hexdigest()
        rec = json.loads(raw_receipt)
        checks = rec.get('checks') if isinstance(rec, dict) else None
        ok = (isinstance(rec, dict) and rec.get('format') == 'n1.receipt.v1'
              and rec.get('complete') is True and rec.get('failures') == []
              and rec.get('verification') == 'source-audit-and-fresh-kernel'
              and isinstance(checks, dict) and bool(checks) and all(value is True for value in checks.values())
              and isinstance(rec.get('package'), dict)
              and rec['package'].get('package_sha256') == man.get('package_sha256'))
        status = ('supplied receipt reports successful full-package source audit and fresh-kernel replay'
                  if ok else 'supplied receipt does not report complete successful full-package checking')
    tr = Translator(tables)
    decls = tables['declarations']
    roots = set(fields.get('roots', []))
    lines, count, target_names = [], 0, set()

    def target(name, statement):
        if name in target_names:
            raise ValueError(f'projected target name collision: {name}')
        target_names.add(name)
        lines.append(f"rule {name} (import): |- {show(statement)}" if ok else f"target {name}: |- {show(statement)}")
    for idx, d in decls.items():
        a = d['arguments']
        info = a.get('info') or a
        # find the constant's name and type
        cv = None
        for key in ('val', 'value', 'info'):
            if isinstance(info.get(key), dict):
                cv = info[key]
        nm = typ = None
        stack = [d]
        while stack:
            x = stack.pop()
            if isinstance(x, dict):
                if 'name' in x and isinstance(x['name'], dict) and 'ref' in x['name'] and x['name']['ref'].startswith('names/'):
                    nm = nm or x['name']
                if 'type' in x and isinstance(x['type'], dict) and 'ref' in x['type'] and x['type']['ref'].startswith('expressions/'):
                    typ = typ or x['type']
                stack.extend(x.values())
        if nm is None or typ is None:
            continue
        name_idx = int(nm['ref'].split('/')[1])
        if roots and name_idx not in roots:
            continue
        lean_name = tr.name(nm)
        stmt = tr.expr(typ)
        target_name = 'import.' + SAFE.sub('_', lean_name)
        lines.append(f"-- Source declaration: {json.dumps(lean_name)} ({json.dumps(d['constructor'])})")
        target(target_name, stmt)
        count += 1
        if d['constructor'].endswith('defnInfo'):
            val = (d['arguments'].get('payload') or {}).get('value')
            if isinstance(val, dict) and 'ref' in val:
                body = tr.expr(val)
                target(target_name + '.def', app(tr.fixed('lean.defeq'), [tr.mark(lean_name), body]))
    head = [f"-- Uncertified projection of N1 package {json.dumps(man.get('name', man.get('package', os.path.basename(pkg))))}.",
            f"-- Original package: manifest.json; digest {json.dumps(man.get('package_sha256', man.get('digest', '?')))}; format {json.dumps(fields.get('format'))}.",
            f"-- Original receipt: checks/receipt.json; SHA256 {json.dumps(receipt_hash)}; {status}.",
            "-- Receipt status is reported only; this renderer does not validate the package, receipt or execution.",
            "-- Projection: universes, string contents and name distinctions may be lost in this rendering.",
            ("-- Named facts (layer import), trusted on the full package's Lean check; every proof that uses one records it."
             if ok else "-- Targets only: the full package has no successful receipt, so these are not usable as premises."),
            f"module {module}",
            "uses logic",
            "mark " + ' '.join(sorted(m for m in tr.marks if m != 'all')), ""]
    text = '\n'.join(head + lines) + '\n'
    out = os.path.join(HERE, 'lib', module + '.n')
    with open(out, 'w') as stream:
        stream.write(text)
    print(f"wrote lib/{module}.n: {count} declarations as {'import rules' if ok else 'targets'}, {len(tr.marks)} marks")


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
