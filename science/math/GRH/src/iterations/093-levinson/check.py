"""Check 093's set.mm theorems with N1's kernel.

levinson.mm is appended to set.mm (read-only; commit bb40d1b, the database of N/src/lang/mm/receipt.json) in a
temporary file, and N/src/lang/tactics/import_mm.py checks the new theorems and everything they rest on,
step by step, with N1's kernel (kernel.check_theorem). No other prover is called; nothing is added as a rule
except set.mm's own $a statements.

Usage: python3 -B check.py SET.MM
"""
import hashlib
import json
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'n1', 'lang', 'tactics'))
sys.setrecursionlimit(100000)
import import_mm as im      # noqa: E402


def main(setmm):
    base = open(setmm, encoding='utf-8').read()
    digest = hashlib.sha256(base.encode()).hexdigest()
    receipt = json.load(open(os.path.join(ROOT, 'n1', 'lang', 'mm', 'receipt.json')))
    print(f"set.mm sha256 {digest[:16]}... (receipt: {receipt['sha256'][:16]}...): "
          f"{'same database' if digest == receipt['sha256'] else 'DIFFERENT database'}")
    new = open(os.path.join(HERE, 'levinson.mm'), encoding='utf-8').read()
    labels = re.findall(r'^\s*(\S+) \$p', re.sub(r'\$\(.*?\$\)', ' ', new, flags=re.S), flags=re.M)
    if re.search(r'\$a', re.sub(r'\$\(.*?\$\)', ' ', new, flags=re.S)):
        raise SystemExit("levinson.mm must not contain $a statements")
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, 'set-levinson.mm')
        open(path, 'w', encoding='utf-8').write(base + '\n' + new)
        db, rules, checked, failed = im.run(path, only=labels)
    for lab in labels:
        name = db.rule_name(lab)
        if lab in checked:
            _, steps = None, db.steps(lab)[2]
            print(f"{name}: ok ({len(steps)} steps, N1 kernel)   |- {' '.join(db.labels[lab]['expr'])}")
        else:
            print(f"{name}: FAILED")
    return 0 if all(lab in checked for lab in labels) and not failed else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
