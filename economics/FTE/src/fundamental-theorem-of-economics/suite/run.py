"""Run every postdiction check and print the scoreboard.

    python3 -I suite/run.py          # scoreboard only
    python3 -I suite/run.py -v       # also each check's full output and reasoning

Stdlib only; runs on a laptop in a few seconds from the frozen data/ extracts. No network access.
"""
import os
import subprocess
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
verbose = "-v" in sys.argv[1:]

entries = sorted(d for d in os.listdir(HERE)
                 if os.path.isfile(os.path.join(HERE, d, "check.py")))
rows, failures = [], []
for e in entries:
    p = subprocess.run([sys.executable, "-I", os.path.join(HERE, e, "check.py")],
                       capture_output=True, text=True, cwd=HERE)
    if verbose:
        print(f"\n===== {e} =====\n{p.stdout}{p.stderr}")
    got = [ln[4:].split(" | ") for ln in p.stdout.splitlines() if ln.startswith("ROW ")]
    if p.returncode != 0 or not got:
        failures.append(e)
        rows.append([e, "NO-DATA", f"check failed (exit {p.returncode}): {p.stderr.strip()[-160:]}"])
    rows.extend(got)

w = max(len(r[0]) for r in rows)
print(f"\nFTE / EMH postdiction suite - {len(entries)} entries, {len(rows)} rows\n")
print(f"{'row':{w}s}  {'verdict':8s}  signature")
print(f"{'-'*w}  {'-'*8}  {'-'*60}")
for r in rows:
    print(f"{r[0]:{w}s}  {r[1]:8s}  {r[2]}")
c = Counter(r[1] for r in rows)
print("\n" + "  ".join(f"{k}: {c.get(k, 0)}" for k in ("MATCH", "PARTIAL", "MISMATCH", "NO-DATA")))
print("Scoring: qualitative agreement = PARTIAL; MATCH needs a magnitude the model pinned in advance.")
print("The mapping firm = learner, law = lemma, price = bid is the assumption under test, not a receipt.")
sys.exit(1 if failures else 0)
