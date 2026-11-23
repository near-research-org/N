"""Write Markdown documentation for N1's modules from their own text (untrusted reading; nothing is checked here).

Standard modules (lib/*.n) go to src/docs/modules/<module>.md; third-party modules (each directory in N1_PATH,
or given with --root) go to src/docs/third-party/<package>/<module>.md, the package named by its source.json
or its directory. A page gives the module's header comment as its purpose, its uses (as links), marks and
functions, then every rule (with its layer), inductive, theorem and target with its statement and the comments
directly above it, in the module's own order. A theorem also lists the rules of space it rests on, read from
the kernel (World, read-only); if a module does not load, that column is left out. Modules over 200 KB get a
summary page (counts and the first 30 names). The index is src/docs/modules/README.md.
Usage: python3 -B src/lang/tactics/docs.py [--root DIR ...] [--out DIR] [--no-kernel]
"""
import contextlib
import glob
import io
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))     # src/lang
REPO = os.path.dirname(os.path.dirname(HERE))
LIB = os.path.join(HERE, 'lib')
OUT = os.path.join(os.path.dirname(HERE), 'docs')                        # src/docs
BIG = 200_000
FIRST = 30
LONG = 2000                     # statements longer than this are cut, with a link to their line
SPACE = ('time', 'space', 'force', 'mirror')        # the rules of space, S1-S6
IMPORTED = ('import', 'metamath')                   # a prover's imported rules (they enter space too)
ITEM = re.compile(r'^(rule|theorem|target|inductive)\s+(\S+?)(?:\s+\((\w+)\))?\s*:\s*(.*)$')
DECL = re.compile(r'^(uses|mark|function)\s+(.*)$')
DIVIDER = re.compile(r'^-+\s*(.*?)\s*-+$')          # "-- ---- a title ----" opens a section


# ---- reading a module as text ----

def strip_comment(line):
    """The text of a comment line: '-- x' -> 'x' (indentation after the marker kept)."""
    body = line.strip()[2:]
    return body[1:] if body.startswith(' ') else body


def read_module(path):
    text = open(path, encoding='utf-8').read()
    lines = text.split('\n')
    mod = dict(name=os.path.basename(path)[:-2], path=path, size=os.path.getsize(path), header=[],
               uses=[], mark=[], function=[], blocks=[], items=[])
    i = 0
    while i < len(lines) and not lines[i].startswith('module'):
        if lines[i].strip().startswith('--'):
            mod['header'].append(strip_comment(lines[i]))
        elif mod['header'] and not lines[i].strip():
            mod['header'].append('')
        i += 1
    if i < len(lines):
        mod['name'] = lines[i].split()[1] if len(lines[i].split()) > 1 else mod['name']
    comment, last, inproof = [], None, False
    for n, raw in enumerate(lines[i + 1:], i + 2):
        s = raw.strip()
        if inproof:
            if s == 'qed':
                inproof = False
            elif s and not s.startswith('--'):
                last['steps'] += 1
            continue
        if s == 'proof':
            inproof = True
            continue
        if s.startswith('--'):
            comment.append(strip_comment(raw))
            last = None
            continue
        if not s:
            if comment:
                mod['blocks'].append(('prose', comment))
                comment = []
            last = None
            continue
        m = DECL.match(s)
        if m:
            mod[m.group(1)] += m.group(2).split('--')[0].split()
            if comment:
                mod['blocks'].append(('prose', comment))
            comment, last = [], None
            continue
        ind = re.match(r'^inductive\s+(\S+)\s+by\s+(.*)$', s)
        m = ITEM.match(s)
        if ind:                                   # the kernel generates <pred>.induct from the listed rules
            item = dict(kind='inductive', name=ind.group(1), anchor=ind.group(1) + '.induct',
                        statement=f"{ind.group(1)} by {ind.group(2).split(' -- ')[0].strip()}", layer=None)
        elif m:
            kind, name, layer, rest = m.groups()
            item = dict(kind=kind, name=name, anchor=name, statement=rest.split(' -- ')[0].strip(),
                        layer=(layer or 'library') if kind == 'rule' else layer)
        else:
            continue
        item.update(line=n, steps=0)
        if comment or last is None:
            mod['blocks'].append(('items', comment, [item]))
        else:
            mod['blocks'][-1][2].append(item)
        mod['items'].append(item)
        comment, last = [], item
    if comment:
        mod['blocks'].append(('prose', comment))
    while mod['header'] and not mod['header'][-1]:
        mod['header'].pop()
    return mod


def counts(mod):
    c = {k: 0 for k in ('rule', 'theorem', 'target', 'inductive')}
    layers = {}
    for item in mod['items']:
        c[item['kind']] += 1
        if item['kind'] == 'rule':
            layers[item['layer']] = layers.get(item['layer'], 0) + 1
    return c, layers


# ---- the kernel's record: which rules each theorem rests on ----

def kernel_uses(names, roots):
    """{module: {theorem: [(layer, rule, its module)]}} for the modules that load; the others are absent."""
    try:
        sys.path.insert(0, HERE)
        from n import World                                           # noqa: E402
        with contextlib.redirect_stdout(io.StringIO()):
            world = World(quiet=True, roots=roots)
    except Exception as e:                                             # noqa: BLE001
        print(f"  kernel unavailable ({type(e).__name__}: {e}); no rests-on column", file=sys.stderr)
        return {}
    found = {}
    for name in names:
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                world.load(name)
        except Exception as e:                                         # noqa: BLE001
            print(f"  {name}: does not load ({type(e).__name__}: {str(e)[:120]}); no rests-on column",
                  file=sys.stderr)
            continue
        table = {}
        for rname, rule in world.rules.items():
            if rule.source == name and rule.layer == 'theorem':
                table[rname] = sorted((world.rules[u].layer, u, world.rules[u].source) for u in rule.uses
                                      if u in world.rules and world.rules[u].layer in SPACE + IMPORTED)
        found[name] = table
    return found


# ---- Markdown ----

def esc(text):
    """Escape Markdown in comment prose, leaving `code` spans alone."""
    parts = text.split('`')
    for k in range(0, len(parts), 2):
        p = parts[k].replace('\\', '\\\\')
        for ch in '*_<>[]|':
            p = p.replace(ch, '\\' + ch)
        parts[k] = p
    out = '`'.join(parts) if len(parts) % 2 else '\\`'.join(parts)
    return re.sub(r'^(\s*)([#+-]|\d+\.)(\s)', r'\1\\\2\3', out)


def prose(lines, link=None):
    """Comment lines as Markdown: plain lines join into paragraphs; indented lines (tables, formulas) stay
    as written in a text block; a divider line is a section heading."""
    out, para, pre = [], [], []

    def flush():
        if para:
            out.append(link(esc(' '.join(para))) if link else esc(' '.join(para)))
            out.append('')
            para.clear()
        if pre:
            out.extend(['```text'] + pre + ['```', ''])
            pre.clear()
    for line in lines:
        d = DIVIDER.match(line.strip()) if line.strip().startswith('--') else None
        if d:
            flush()
            if d.group(1):
                out += [f"### {esc(d.group(1))}", '']
        elif not line.strip():
            flush()
        elif line.startswith('  '):
            if para:
                flush()
            pre.append(line)
        else:
            if pre:
                flush()
            para.append(line.strip())
    flush()
    return out


def code(text):
    if '`' not in text:
        return f"`{text}`"
    return f"`` {text} ``"


def purpose_line(mod):
    para = []
    for line in mod['header']:
        if not line.strip():
            if para:
                break
            continue
        para.append(line.strip())
    text = ' '.join(para)
    m = re.search(r'(?<!\.\.)\.(\s|$)', text)
    text = text[:m.start() + 1] if m else text
    return text if len(text) <= 220 else text[:217].rstrip() + '...'


def rel(target, start_dir):
    path = os.path.relpath(target, start_dir)
    return path.replace(os.sep, '/')


def uses_links(mod, here, pages):
    return ' '.join(f"[{u}]({rel(pages[u], here)})" if u in pages else code(u) for u in mod['uses']) or '(none)'


def statement(item, src):
    s = item['statement']
    if len(s) > LONG:
        return [f"  ```text", f"  {s[:LONG]} ...", "  ```",
                f"  *({len(s)} characters; the rest at [line {item['line']}]({src}#L{item['line']}))*"]
    if len(s) > 160:
        return ['  ```text', f"  {s}", '  ```']
    return [f"  {code(s)}"]


def rests(entries, here, pages):
    if entries is None:
        return None
    if not entries:
        return 'no rule of space'
    groups = {}
    for layer, rname, source in entries:
        link = f"[{code(rname)}]({rel(pages[source], here)}#{rname})" if source in pages else code(rname)
        groups.setdefault(layer, []).append(link)
    parts, shown = [], 0
    for layer in SPACE + IMPORTED:
        if layer in groups:
            names = groups[layer][:max(0, 12 - shown)]
            shown += len(names)
            more = len(groups[layer]) - len(names)
            parts.append(f"{layer}: " + ', '.join(names) + (f" and {more} more" if more else ''))
    return '; '.join(parts)


def page(mod, here, pages, uses=None, manifest=None):
    c, layers = counts(mod)
    src = rel(mod['path'], here) if mod['path'].startswith(REPO) else mod['path']
    summary = dict(module=mod['name'], purpose=purpose_line(mod), uses=mod['uses'], rules=c['rule'],
                   theorems=c['theorem'], targets=c['target'], big=mod['size'] > BIG)
    out = [f"<!-- n1-docs {json.dumps(summary, ensure_ascii=False)} -->", f"# {mod['name']}", '']
    def link(text):                               # "lib/nat.n" in a comment links to that module's page
        def one(m):
            name = m.group(1).replace('\\', '')
            return f"[{m.group(0)}]({rel(pages[name], here)})" if name in pages else m.group(0)
        return re.sub(r'lib/([\w\\]+)\.n', one, text)
    out += prose(mod['header'], link) if mod['header'] else ['*(The module has no header comment.)*', '']
    out.append(f"Source: [{rel(mod['path'], REPO) if mod['path'].startswith(REPO) else mod['path']}]({src}), "
               f"{mod['size'] // 1000 or 1} KB. Generated by `src/lang/tactics/docs.py`; do not edit.")
    out.append('')
    layer_text = ', '.join(f"{n} {k}" for k, n in sorted(layers.items()))
    out += [f"- **uses** {uses_links(mod, here, pages)}",
            f"- **rules** {c['rule']}" + (f" ({layer_text})" if layer_text else ''),
            f"- **inductives** {c['inductive']}, **theorems** {c['theorem']}, **targets** {c['target']}"]
    dictionary = (manifest or {}).get('dictionary', {})
    for kw in ('mark', 'function'):
        vals = mod[kw]
        if not vals:
            continue
        if mod['size'] > BIG or len(vals) > 60:
            out.append(f"- **{kw}s** {len(vals)}: " + ' '.join(code(v) for v in vals[:FIRST])
                       + (' ...' if len(vals) > FIRST else ''))
        else:
            out.append(f"- **{kw}s** " + ' '.join(code(v) for v in vals))
    out.append('')
    if manifest:
        out += [f"Package `{manifest.get('name')}`, status `{manifest.get('status')}`: source statements, "
                f"no N1 proof. Each target below gives the declaration status, meaning and citation recorded "
                f"in `source.json`.", '']
    if mod['size'] > BIG:
        out += [f"## The first {min(FIRST, len(mod['items']))} of {len(mod['items'])} names", '',
                f"This module is {mod['size'] // 1000} KB (generated), so only its first names are listed; "
                f"read the source for the rest.", '']
        for item in mod['items'][:FIRST]:
            kind = f"rule ({item['layer']})" if item['kind'] == 'rule' else item['kind']
            out.append(f"- {code(item['name'])} {kind}, [line {item['line']}]({src}#L{item['line']})")
        return out + [''], summary
    decls = {d['name']: d for d in (manifest or {}).get('declarations', []) if isinstance(d, dict)}
    provenance = (manifest or {}).get('provenance', [])
    for block in mod['blocks']:
        out += prose(block[1], link)
        if block[0] == 'prose':
            continue
        for item in block[2]:
            kind = f"rule, {item['layer']}" if item['kind'] == 'rule' else item['kind']
            if item['kind'] == 'inductive':
                kind += f" (generates {code(item['anchor'])})"
            head = f"- <a id=\"{item['anchor']}\"></a>**{code(item['name'])}** {kind}"
            if item['kind'] == 'theorem':
                head += f", {item['steps']} steps"
                r = rests((uses or {}).get(item['name']) if uses is not None else None, here, pages)
                if r is not None:
                    head += f"; rests on {r}"
            head += f" ([line {item['line']}]({src}#L{item['line']}))"
            out.append(head)
            out += statement(item, src)
            d = decls.get(item['name'])
            if d:
                out.append(f"  - status `{d.get('status')}`" + (f": {esc(d['meaning'])}" if d.get('meaning') else ''))
                cite = provenance[d['source']] if isinstance(d.get('source'), int) and d['source'] < len(provenance) else None
                if cite or d.get('locator'):
                    where = f"[{esc(cite.get('title', cite.get('url', '')))}]({cite['url']})" if cite and cite.get('url') else ''
                    out.append(f"  - source {where}" + (f", {code(d['locator'])}" if d.get('locator') else ''))
        out.append('')
    if dictionary:
        out += ['## Vocabulary', '', 'From `source.json`.', '', '| name | meaning |', '| --- | --- |']
        out += [f"| {code(k)} | {esc(v)} |" for k, v in sorted(dictionary.items())]
        out.append('')
    return out, summary


# ---- the index ----

GUIDE = """## Reading a page

Each page is written from its module's text. The header comment is the module's purpose. Then come
its `uses`, marks and functions, and every rule, inductive, theorem and target in the module's order,
under the comments written directly above them. A rule's layer is the one it is tagged with
(`library` when untagged). A theorem's *rests on* part lists the rules of space (layers `time`,
`space`, `force`, `mirror`) and imported rules (`import`, `metamath`) that the kernel found under
its proof, through every theorem it cites. Logic, placement and library rules are not listed. The
list comes from loading the module with N1's kernel. If a module does not load, its theorems have
no rests-on part. Modules over 200 KB, which are generated, get a summary page with counts and
their first 30 names.

## Regenerating

```
python3 -B src/lang/tactics/docs.py                    # the standard library, and every directory in N1_PATH
python3 -B src/lang/tactics/docs.py --root DIR         # also the third-party package in DIR (repeatable)
python3 -B src/lang/tactics/docs.py --no-kernel        # without loading modules (no rests-on parts)
```

The generator rewrites every standard page and this index, and removes pages of standard modules
that no longer exist. Third-party pages are rewritten when their package is given, and stay listed
here until their directory under `src/docs/third-party/` is removed.

## How a third-party package documents itself

A package is a directory of `.n` modules, loaded through `N1_PATH`. Its documentation comes from
three places:

- **The header comment.** The `--` lines before `module` say what the module is for. The first
  sentence is the module's line in this index. A blank `--` line starts a new paragraph. Indented
  lines (`--   name   meaning`) are kept as written. Write the purpose, the vocabulary, the
  classical reading, and what the module does *not* claim.
- **Comments above each item.** The `--` lines directly above a rule, inductive, theorem or target,
  with no blank line between, are that item's explanation. Items that follow without a blank line
  share it. A line `-- ---- title ----` starts a section.
- **`source.json` (optional).** A `n1.source.v1` manifest (see `src/lang/library.py`) names the
  package and gives its status. For each target it records the declaration status
  (`definition`, `source-theorem`, `conjecture`), a meaning, a locator and a citation from
  `provenance`. Its `dictionary` gives the meaning of each mark. The pages show all of these. The
  package directory is then named after the manifest's `name`. A `source-theorem` names a claim
  made by the source. N1 has not checked its proof.
"""


def index(out_dir):
    rows = {'standard': [], 'third-party': []}
    for path in sorted(glob.glob(os.path.join(out_dir, 'modules', '*.md'))
                       + glob.glob(os.path.join(out_dir, 'third-party', '*', '*.md'))):
        first = open(path, encoding='utf-8').readline()
        if not first.startswith('<!-- n1-docs '):
            continue
        s = json.loads(first[len('<!-- n1-docs '):-len(' -->\n')])
        package = None if os.path.basename(os.path.dirname(path)) == 'modules' else os.path.basename(os.path.dirname(path))
        rows['standard' if package is None else 'third-party'].append((package, s, path))
    here = os.path.join(out_dir, 'modules')
    pages = {s['module']: p for _, s, p in rows['standard']}
    lines = ['# N1 modules', '',
             'Documentation for every module of N1, generated from the modules themselves by '
             '`src/lang/tactics/docs.py`. Do not edit these pages by hand; edit the comments in the '
             'module and regenerate.', '',
             f"Standard library: {len(rows['standard'])} modules in `src/lang/lib/`.", '',
             '| module | purpose | uses | rules | theorems | targets |', '| --- | --- | --- | --- | --- | --- |']

    def row(package, s, path):
        local = {s2['module']: p2 for pk, s2, p2 in rows['third-party'] if pk == package} if package else {}
        links = ' '.join(f"[{u}]({rel(local.get(u) or pages[u], here)})" if (local.get(u) or pages.get(u)) else u
                         for u in s['uses']) or '-'
        name = f"[{s['module']}]({rel(path, here)})" + (' (summary)' if s['big'] else '')
        return (f"| {name} | {esc(s['purpose']) or '-'} | {links} | {s['rules']} | {s['theorems']} | "
                f"{s['targets']} |")
    lines += [row(*r) for r in rows['standard']]
    lines.append('')
    if rows['third-party']:
        lines += ['## Third-party packages', '',
                  '| package | module | purpose | uses | rules | theorems | targets |',
                  '| --- | --- | --- | --- | --- | --- | --- |']
        lines += ['| ' + r[0] + ' ' + row(*r) for r in rows['third-party']]
        lines.append('')
    lines += GUIDE.split('\n')
    with open(os.path.join(here, 'README.md'), 'w', encoding='utf-8') as f:
        f.write('\n'.join(lines).rstrip('\n') + '\n')
    return len(rows['standard']), len(rows['third-party'])


# ---- driving it ----

def manifest_of(root):
    path = os.path.join(root, 'source.json')
    try:
        record = json.load(open(path, encoding='utf-8'))
        return record if isinstance(record, dict) else None
    except (OSError, ValueError):
        return None


def write(path, lines):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write('\n'.join(lines).rstrip('\n') + '\n')


def gen(roots, out_dir, kernel=True):
    std = [read_module(p) for p in sorted(glob.glob(os.path.join(LIB, '*.n')))]
    mod_dir = os.path.join(out_dir, 'modules')
    pages = {m['name']: os.path.join(mod_dir, m['name'] + '.md') for m in std}
    uses = kernel_uses([m['name'] for m in std], []) if kernel else {}
    for m in std:
        lines, _ = page(m, mod_dir, pages, uses.get(m['name']) if kernel else None)
        write(pages[m['name']], lines)
    for path in glob.glob(os.path.join(mod_dir, '*.md')):
        if os.path.basename(path) != 'README.md' and path not in pages.values():
            os.remove(path)
    third = 0
    for root in roots:
        root = os.path.abspath(root)
        manifest = manifest_of(root)
        name = manifest.get('name') if manifest and re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]*',
                                                                 str(manifest.get('name', ''))) else os.path.basename(root)
        mods = [read_module(p) for p in sorted(glob.glob(os.path.join(root, '*.n')))]
        pkg_dir = os.path.join(out_dir, 'third-party', name)
        local = {**pages, **{m['name']: os.path.join(pkg_dir, m['name'] + '.md') for m in mods}}
        tp_uses = kernel_uses([m['name'] for m in mods], [root]) if kernel else {}
        for m in mods:
            lines, _ = page(m, pkg_dir, local, tp_uses.get(m['name']) if kernel else None, manifest)
            write(local[m['name']], lines)
            third += 1
        print(f"  {name}: {len(mods)} modules from {root}")
    n_std, n_third = index(out_dir)
    print(f"{len(std)} standard pages, {third} third-party pages written; index lists {n_std} standard and "
          f"{n_third} third-party modules: {os.path.join(mod_dir, 'README.md')}")


def main(argv):
    roots = [p for p in os.environ.get('N1_PATH', '').split(os.pathsep) if p]
    out_dir, kernel = OUT, True
    args = list(argv)
    while args:
        a = args.pop(0)
        if a == '--root' and args:
            roots.append(args.pop(0))
        elif a == '--out' and args:
            out_dir = os.path.abspath(args.pop(0))
        elif a == '--no-kernel':
            kernel = False
        else:
            sys.exit(__doc__)
    gen(roots, out_dir, kernel)


if __name__ == '__main__':
    main(sys.argv[1:])
