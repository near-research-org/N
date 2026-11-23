"""Check 095's Metamath theorems with N1's kernel.

  python3 -B check.py SET.MM [--write]

1. mmp.py turns mean_values.mmp (proofs written step by step) into mean_values.mm (untrusted).
2. set.mm and mean_values.mm are joined into one database (in N/src/.build/mv095/, not committed).
3. N/src/lang/tactics/import_mm.py reads it and N1's kernel checks every theorem of mean_values.mm
   together with every set.mm theorem they rest on (their dependency cone), from set.mm's axioms.
   The receipt (receipt.json) records the verdicts.
With --write, the cone is also written as an N1 module (N/src/.build/mv095/mv095.n1) and checked with
`n1.py check mv095`, the kernel reading it as N1 text.
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..', '..'))
LANG = os.path.join(ROOT, 'n1', 'lang')
BUILD = os.path.join(ROOT, 'n1', '.build', 'mv095')
sys.path.insert(0, LANG)
sys.path.insert(0, os.path.join(LANG, 'tactics'))


def main():
    setmm = sys.argv[1]
    write = '--write' in sys.argv
    os.makedirs(BUILD, exist_ok=True)
    mmp = os.path.join(HERE, 'mean_values.mmp')
    mm = os.path.join(HERE, 'mean_values.mm')
    r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'mmp.py'), setmm, mmp, mm])
    if r.returncode:
        sys.exit(r.returncode)
    joined = os.path.join(BUILD, 'set_mv095.mm')
    with open(joined, 'w', encoding='utf-8') as out:
        out.write(open(setmm, encoding='utf-8').read())
        out.write('\n')
        out.write(open(mm, encoding='utf-8').read())
    import re
    import import_mm
    text = re.sub(r'\$\(.*?\$\)', ' ', open(mm, encoding='utf-8').read(), flags=re.S).split()
    labels = [text[i - 1] for i, t in enumerate(text) if t == '$p']
    receipt = os.path.join(BUILD, 'receipt.json')
    db, rules, checked, failed = import_mm.run(joined, None, labels, None, receipt)
    mine = [lab for lab in labels if lab in checked]
    print(f"095: {len(mine)} of {len(labels)} theorems of mean_values.mm checked by N1's kernel; "
          f"{len(failed)} failed")
    for lab in mine:
        print(f"  ok  {lab}  ({len(db.steps(lab)[2])} steps)")
    rec = json.load(open(receipt))
    small = dict(database='set.mm + mean_values.mm', setmm_sha256=import_mm.Database().digest
                 if False else rec['sha256'], theorems_checked=rec['theorems_checked'],
                 steps=rec['steps'], failed=rec['failed'], mine=mine,
                 statements={lab: ' '.join(db.labels[lab]['expr']) for lab in mine})
    json.dump(small, open(os.path.join(HERE, 'receipt.json'), 'w'), indent=1)
    if failed:
        sys.exit(1)
    if write:
        import_mm.OUT = BUILD
        n = len(checked)
        import_mm.run(joined, None, labels, ('mv095', n), None)
        env = dict(os.environ, N1_PATH=BUILD)
        r = subprocess.run([sys.executable, '-B', os.path.join(LANG, 'n1.py'), 'check', 'mv095'],
                           env=env, capture_output=True, text=True)
        lines = r.stdout.strip().split('\n')
        for line in lines:
            if any(f".{lab}  " in line or line.endswith(f".{lab}") for lab in ['mm.' + x for x in mine]):
                print(line[:200])
        print(lines[-1])


if __name__ == '__main__':
    main()
