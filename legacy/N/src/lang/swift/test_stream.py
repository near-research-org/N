#!/usr/bin/env python3
"""Negative tests for the Swift kernel's n1-export-v2 reader: tamper with a set.mm stream, confirm
n1check rejects it.

  python3 -I test_stream.py EXPORT.n1x

EXPORT.n1x is a stream from tactics/export_mm.py; the cone of mm.musum (5,293 theorems) is enough:
  python3 -B ../tactics/export_mm.py set.mm /tmp/musum.n1x --upto musum --only musum
It uses only json, subprocess and tempfile, and never imports the Python kernel. Each case edits a copy
of the stream:
  - a proof: a wrong value, swapped references, a wrong rule, the last step dropped, a dummy variable
    taken from the statement, disjoint pairs removed from the proof or from the statement;
  - a later theorem that cites a rejected one;
  - the format: an undefined node, a statement citing a node outside the global table, a trailing
    space, a leading zero, an unknown record, a value outside a step, a stream cut inside a rule.
A positive control writes every placement's petals in reverse order. Exit code 0 iff every case
behaves as expected.
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, 'n1check')
SOURCES = [os.path.join(HERE, f) for f in ('N1Kernel.swift', 'main.swift', 'Stream.swift')]
NODE_TAGS = set('AVSBHUCFTP')


def build():
    if not os.path.exists(BIN) or any(os.path.getmtime(s) > os.path.getmtime(BIN) for s in SOURCES):
        print(f"building {BIN}")
        subprocess.run(['swiftc', '-O', '-o', BIN] + SOURCES, check=True)


class Stream:
    """The lines of a stream, with its theorem blocks and the numbers of its global variable nodes."""

    def __init__(self, lines):
        self.lines = lines
        self.blocks = {}          # theorem name -> (index of its `theorem` line, index of its `end`)
        self.order = []
        self.var = {}             # variable name -> number of its global V node
        self.nglobal_at = {}      # theorem name -> size of the global table when it starts
        count = nglobal = 0
        inside, name, start = False, None, None
        for i, line in enumerate(lines):
            tag = line.split(' ', 1)[0]
            if tag in NODE_TAGS:
                if tag == 'V' and not inside:
                    self.var.setdefault(json.loads(line[2:]), count)
                count += 1
                if not inside:
                    nglobal = count
            elif tag in ('axiom', 'theorem'):
                inside, start = True, i
                name = json.loads(line.split(' ')[1]) if tag == 'theorem' else None
                if name:
                    self.nglobal_at[name] = nglobal
            elif tag == 'end':
                if name:
                    self.blocks[name] = (start, i)
                    self.order.append(name)
                inside, name, count = False, None, nglobal

    def steps(self, name):
        """[(index of the step line, [indices of its val lines], [indices of its ref lines])]."""
        a, b = self.blocks[name]
        out = []
        for i in range(a, b):
            tag = self.lines[i].split(' ', 1)[0]
            if tag == 'step':
                out.append((i, [], []))
            elif tag in ('val', 'vals') and out:
                out[-1][1].append(i)
            elif tag in ('ref', 'thm') and out:
                out[-1][2].append(i)
        return out

    def records(self, name, tag):
        a, b = self.blocks[name]
        return [i for i in range(a, b) if self.lines[i].split(' ', 1)[0] == tag]


def rule_of(line):
    return json.loads(line.split(' ')[2])


# ---- the cases: each returns (lines, target theorem, 'REJECTED' | 'ok' | 'malformed', reason), and
# optionally the theorems before the target that may be rejected too ----
def wrong_value(s, target='mm.musum'):
    for i, vals, refs in s.steps(target):
        ids = [s.lines[v].rsplit(' ', 1) for v in vals if s.lines[v].startswith('val ')]
        if refs and len(ids) >= 2 and ids[0][1] != ids[1][1]:
            lines = list(s.lines)
            lines[vals[0]] = f"{ids[0][0]} {ids[1][1]}"
            lines[vals[1]] = f"{ids[1][0]} {ids[0][1]}"
            return lines, target, 'REJECTED', 'is not hypothesis'


def last_with_rule(s, rule):
    """The last theorem with a step by `rule`, and that step."""
    for name in reversed(s.order):
        for i, vals, refs in s.steps(name):
            if rule_of(s.lines[i]) == rule:
                return name, i, vals, refs
    return None


def swapped_refs(s):
    found = last_with_rule(s, 'mm.ax_mp')
    if found is None:
        return None
    target, i, vals, refs = found
    lines = list(s.lines)
    lines[refs[2]], lines[refs[3]] = lines[refs[3]], lines[refs[2]]
    return lines, target, 'REJECTED', 'is not hypothesis 3 of mm.ax_mp'


def wrong_rule(s):
    found = last_with_rule(s, 'mm.ax_mp')
    if found is None:
        return None
    target, i, vals, refs = found
    lines = list(s.lines)
    lines[i] = lines[i].replace('"mm.ax_mp"', '"mm.ax_1"')
    return lines, target, 'REJECTED', 'mm.ax_1 takes 2 premises, got 4'


def last_step_dropped(s, target='mm.musum'):
    i, vals, refs = s.steps(target)[-1]
    drop = {i, *vals, *refs}
    return [x for j, x in enumerate(s.lines) if j not in drop], target, 'REJECTED', 'the last line is not the statement'


def dummy_from_statement(s):
    for name in s.order:
        pairs = [json.loads('[' + s.lines[i][3:].replace(' ', ',') + ']') for i in s.records(name, 'dv')]
        if not pairs:
            continue
        for i, vals, refs in s.steps(name):
            if rule_of(s.lines[i]).startswith('mm.dummy.'):
                v = pairs[0][0]
                lines = list(s.lines)
                lines[vals[0]] = f'val "X" {s.var[v]}'
                return lines, name, 'REJECTED', f'fresh {v} occurs in the theorem\'s statement'


def proof_pairs_removed(s, target='mm.alrimiv'):
    if target not in s.blocks:
        return None
    drop = set(s.records(target, 'pdv')) | set(s.records(target, 'dv'))
    return [x for j, x in enumerate(s.lines) if j not in drop], target, 'REJECTED', 'needs Ph and Sx declared disjoint'


def statement_pairs_removed(s, target='mm.alrimiv'):
    if target not in s.blocks:
        return None
    drop = set(s.records(target, 'dv'))
    return ([x for j, x in enumerate(s.lines) if j not in drop], target, 'REJECTED',
            "the theorem's disjoint pairs must be those of its proof")


def cites_rejected(s, source='mm.alrimiv'):
    """A theorem citing a rejected theorem fails: only a checked theorem becomes a rule."""
    if source not in s.blocks:
        return None
    later = next((n for n in s.order[s.order.index(source) + 1:]
                  if any(rule_of(s.lines[i]) == source for i, _, _ in s.steps(n))), None)
    if later is None:
        return None
    lines, _, _, _ = proof_pairs_removed(s, source)
    return lines, later, 'REJECTED', f'unknown rule {source}', {source}


def undefined_node(s, target='mm.musum'):
    i, vals, refs = next(x for x in s.steps(target) if x[1])
    lines = list(s.lines)
    lines[vals[0]] = lines[vals[0]].rsplit(' ', 1)[0] + ' 999999999'
    return lines, target, 'malformed', 'node 999999999 is not defined'


def statement_not_global(s, target='mm.musum'):
    lines = list(s.lines)
    i = s.records(target, 'concl')[0]
    lines[i] = f"concl {s.nglobal_at[target]}"
    return lines, target, 'malformed', 'not in the global table'


def trailing_space(s, target='mm.musum'):
    lines = list(s.lines)
    i = s.records(target, 'ref')[0]
    lines[i] += ' '
    return lines, target, 'malformed', 'unexpected fields at the end of the record'


def leading_zero(s, target='mm.musum'):
    i, vals, refs = next(x for x in s.steps(target) if x[1])
    lines = list(s.lines)
    head, num = lines[vals[0]].rsplit(' ', 1)
    lines[vals[0]] = f"{head} 0{num}"
    return lines, target, 'malformed', 'leading zero'


def unknown_record(s, target='mm.musum'):
    lines = list(s.lines)
    lines.insert(s.records(target, 'step')[0], 'proof_dv "Ph" "Ps"')
    return lines, target, 'malformed', 'unknown record proof_dv'


def value_outside_step(s, target='mm.musum'):
    lines = list(s.lines)
    lines.insert(s.records(target, 'concl')[0] + 1, 'val "Ph" 0')
    return lines, target, 'malformed', 'val outside a step'


def cut_inside_rule(s, target='mm.musum'):
    a, b = s.blocks[target]
    return s.lines[:(a + b) // 2], target, 'malformed', 'the export ends inside mm.musum'


def petals_reversed(s):
    lines = [(' '.join(['P'] + x.split(' ')[1:][::-1]) if x.startswith('P ') else x) for x in s.lines]
    return lines, s.order[-1], 'ok', ''


CASES = [
    ("a wrong value (two values of a step swapped)", wrong_value),
    ("swapped references (the minor and major premise of ax-mp)", swapped_refs),
    ("a wrong rule (ax-mp replaced by ax-1)", wrong_rule),
    ("the last step dropped", last_step_dropped),
    ("a dummy variable taken from the statement", dummy_from_statement),
    ("disjoint pairs removed from a proof that needs them", proof_pairs_removed),
    ("a theorem claiming fewer disjoint pairs than its proof", statement_pairs_removed),
    ("a later theorem citing the rejected one", cites_rejected),
    ("format: an undefined node", undefined_node),
    ("format: a statement citing a node outside the global table", statement_not_global),
    ("format: a trailing space", trailing_space),
    ("format: a number with a leading zero", leading_zero),
    ("format: an unknown record", unknown_record),
    ("format: a value outside a step", value_outside_step),
    ("format: the stream cut inside a rule", cut_inside_rule),
    ("control: every placement's petals in reverse order", petals_reversed),
]


def run(lines, tmp):
    path = os.path.join(tmp, 'case.n1x')
    with open(path, 'w', encoding='utf-8') as f:
        f.write('\n'.join(lines) + '\n')
    p = subprocess.run([BIN, path], capture_output=True, text=True)
    return p.returncode, p.stdout


def verdicts(out):
    """{theorem: ('ok' | 'REJECTED', message)} from n1check's output."""
    got = {}
    for line in out.splitlines():
        if line.startswith('  ok        '):
            got[line[12:].split('  (')[0]] = ('ok', '')
        elif line.startswith('  REJECTED  '):
            name, msg = line[12:].split(': ', 1)
            got[name] = ('REJECTED', msg)
    return got


def main(argv):
    if len(argv) != 1:
        print(__doc__)
        return 2
    build()
    with open(argv[0], encoding='utf-8') as f:
        base = Stream(f.read().split('\n')[:-1])
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        code, out = run(base.lines, tmp)
        got = verdicts(out)
        good = code == 0 and all(got.get(n, ('',))[0] == 'ok' for n in base.order) and len(got) == len(base.order)
        failures += not good
        print(f"{'PASS' if good else 'FAIL'}  the untampered stream: exit {code}, {len(base.order)} theorems")
        for title, case in CASES:
            c = case(base)
            if c is None:
                failures += 1
                print(f"FAIL  {title}: the stream lacks what the case needs")
                continue
            lines, target, want, reason = c[:4]
            also = c[4] if len(c) > 4 else set()
            code, out = run(lines, tmp)
            got = verdicts(out)
            before = [n for n in base.order[:base.order.index(target)] if n not in also]
            if want == 'malformed':
                ok = code == 2 and reason in out
                shown = out.strip().splitlines()[-1] if out.strip() else ''
            elif want == 'ok':
                ok = code == 0 and all(got.get(n, ('',))[0] == 'ok' for n in base.order)
                shown = f"{target} ok" if ok else f"exit {code}"
            else:
                v, msg = got.get(target, ('missing', ''))
                ok = (code == 1 and v == 'REJECTED' and reason in msg
                      and all(got.get(n, ('',))[0] == 'ok' for n in before))
                shown = f"{target} {v}" + (f"  [{msg[:160]}]" if msg else '')
            failures += not ok
            print(f"{'PASS' if ok else 'FAIL'}  {title}: {shown}")
            if not ok:
                print(f"      expected {want}" + (f" with '{reason}'" if reason else '') + f", exit {code}")
    n = len(CASES) + 1
    print(f"{n - failures} of {n} cases as expected")
    return 0 if failures == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
