#!/usr/bin/env python3
"""Compile only these local finite Gram/carry certificates with pinned Lean."""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, sys
D = Path(__file__).resolve().parent
sys.path.insert(0, str(D.parents[2]))
from build_support import compiler_environment
e = compiler_environment()
(D / 'build').mkdir(exist_ok=True)
env = {**os.environ, 'LEAN_PATH': str(D / 'build') + ':' + e['LEAN_PATH'],
       'PATH': str(Path(e['lean']).parent) + ':' + os.environ['PATH']}
records = []
for module in ['ArithmeticGramSchur', 'FractionalPartCarry', 'FractionalPartCarryBounds']:
    source = D / (module + '.lean')
    cmd = [e['lean'], '-o', 'build/' + module + '.olean', '-i',
           'build/' + module + '.ilean', source.name]
    run = subprocess.run(cmd, cwd=D, env=env, capture_output=True, text=True)
    (D / 'build' / (module + '.log')).write_text(run.stdout + run.stderr)
    print(module, run.returncode, flush=True)
    if run.returncode:
        raise SystemExit(run.stdout + run.stderr)
    files = [source, D / 'build' / (module + '.olean'), D / 'build' / (module + '.ilean')]
    records.append({'module': module, 'build_exit_code': 0,
        'guarded_roots': re.findall(r'#print axioms (\S+)', source.read_text()),
        'sha256': {str(p.relative_to(D)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}})
(D / 'build/all-verification.json').write_text(json.dumps({
    'at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'fresh_kernel_replay': 'not performed by this script', 'modules': records,
    'scope': 'Exact finite residual and genuine two-ring NB integral bound. No RH or Gaussian positivity assertion.'
}, indent=2) + '\n')
